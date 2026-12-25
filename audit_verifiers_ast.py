"""
Strict OP-16 AST static audit for zero-float, zero-assert, zero-true-division,
stdlib-only exact verifiers.
Fails if ANY verifier contains:
  - Any `assert` statement (`ast.Assert`)
  - Any `float` or `complex` literal (`ast.Constant`)
  - Any true-division operator (`ast.Div`, `/`) or augmented `/=`
  - Any call to `float`, `complex`, `eval`, `exec`, `__import__`
  - Any non-integer `math` attribute (only `gcd`, `isqrt`, `factorial`, `comb`, `lcm`, `prod`)
  - Any non-stdlib module import (strict whitelist)
  - Any `json.loads` / `json.load` call without `parse_float` and `parse_constant` guards
"""
import ast
import hashlib
import pathlib
import sys

ALLOWED_IMPORTS = {
    "sys",
    "json",
    "hashlib",
    "time",
    "fractions",
    "math",
    "os",
    "pathlib",
    "argparse",
    "collections",
    "re",
}
ALLOWED_MATH_ATTRS = {"gcd", "isqrt", "factorial", "comb", "lcm", "prod"}
FORBIDDEN_CALLS = {"float", "complex", "eval", "exec", "__import__"}


def audit_file(path: pathlib.Path) -> tuple[bool, list[str], str]:
    raw = path.read_bytes()
    sha256 = hashlib.sha256(raw).hexdigest()
    src = raw.decode("utf-8")
    tree = ast.parse(src, filename=str(path))
    violations: list[str] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            violations.append(f"L{node.lineno}: forbidden ast.Assert statement")
        elif isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            violations.append(f"L{node.lineno}: forbidden float/complex literal {node.value!r}")
        elif isinstance(node, ast.Div):
            violations.append(f"L{node.lineno}: forbidden true-division '/' operator (ast.Div)")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root not in ALLOWED_IMPORTS:
                    violations.append(f"L{node.lineno}: non-whitelisted import '{alias.name}'")
        elif isinstance(node, ast.ImportFrom):
            root = (node.module or "").split(".")[0]
            if root not in ALLOWED_IMPORTS:
                violations.append(f"L{node.lineno}: non-whitelisted from-import '{node.module}'")
            if root == "math":
                for alias in node.names:
                    if alias.name not in ALLOWED_MATH_ATTRS:
                        violations.append(f"L{node.lineno}: forbidden math import '{alias.name}'")
        elif isinstance(node, ast.Attribute):
            if isinstance(node.value, ast.Name) and node.value.id == "math":
                if node.attr not in ALLOWED_MATH_ATTRS:
                    violations.append(f"L{node.lineno}: forbidden math attribute 'math.{node.attr}'")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                violations.append(f"L{node.lineno}: forbidden builtin call '{node.func.id}()'")
            if isinstance(node.func, ast.Attribute) and node.func.attr in ("load", "loads"):
                if isinstance(node.func.value, ast.Name) and node.func.value.id == "json":
                    kw_names = {kw.arg for kw in node.keywords}
                    if "parse_float" not in kw_names or "parse_constant" not in kw_names:
                        violations.append(
                            f"L{node.lineno}: json.{node.func.attr} missing parse_float/parse_constant guard"
                        )

    return (len(violations) == 0), violations, sha256


def main() -> int:
    if len(sys.argv) < 2:
        print("Usage: python audit_verifiers_ast.py <verifier1.py> [verifier2.py ...]")
        return 2
    all_ok = True
    for arg in sys.argv[1:]:
        p = pathlib.Path(arg)
        ok, violations, digest = audit_file(p)
        status = "PASS (0 violations)" if ok else f"FAIL ({len(violations)} violations)"
        print(f"[AST-AUDIT] {p.name}: {status} | SHA-256={digest}")
        for v in violations:
            print(f"   - {v}")
        if not ok:
            all_ok = False
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
