"""The automatic changes to C and Python verifiers that faults.py and wider.py count (Chapter 14).

Each generator yields (name, changed code); the name gives the line as changed. explain() lists the
changes that pass under the reasons covering them and fails on any other.
"""

import ast
import copy
import re

RELATIONS = ["<", "<=", ">", ">=", "==", "!="]
# Each constant +-1, each comparison replaced, each integer narrowed or signed, each check deleted.
SMALL = [
    (r"\b\d+\b", lambda t: [str(int(t) + d) for d in (-1, 1)]),
    (r"(?<= )([<>]=?|[=!]=)(?= )", lambda t: [r for r in RELATIONS if r != t]),
    (r"&&", lambda t: ["||"]),
    (r"if \(.*return 0;", lambda t: [""]),
    (r"uint64_t", lambda t: ["uint32_t", "int64_t"]),
    (r"uint32_t", lambda t: ["uint8_t", "int8_t"]),
]
EXCHANGES = {"+": "-", "-": "+", "*": "+", "<<": ">>", ">>": "<<", "&": "| ^", "|": "& ^", "%": "/", "/": "* %"}
OPERATORS = (r"(?<= )([-+*&|%/]|<<|>>)(?= )", lambda t: EXCHANGES[t].split())


def c_changes(text, rules=SMALL, first="// BEGIN VERIFIER", last="// END VERIFIER", skip=None):
    """Applies each rule (pattern, replacements) at each match between two marker lines."""
    lines = text.split("\n")
    for n in range(lines.index(first), lines.index(last)):
        if skip and re.search(skip, lines[n]):
            continue
        for pattern, replacements in rules:
            for m in re.finditer(pattern, lines[n]):
                for new in replacements(m[0]):
                    line = lines[n][: m.start()] + new + lines[n][m.end() :]
                    yield f"line {n + 1}: {line.strip() or 'deleted'}", "\n".join(lines[:n] + [line] + lines[n + 1 :])


def python_changes(text, roots, constants, quote=True):
    """For every function reachable from the roots: constants +-1, comparisons replaced, conditions fixed.

    constants    the module's variables, so that named integers are changed too
    quote        name a change by its line of code, or else by its place and new value
    Yields (name, (function name, its new code)).
    """
    functions = {f.name: f for f in ast.parse(text).body if isinstance(f, ast.FunctionDef)}
    reached = list(roots)
    for name in reached:
        reached += sorted(
            {n.id for n in ast.walk(functions[name]) if isinstance(n, ast.Name)} & set(functions) - set(reached)
        )
    nodes = lambda f: [n for s in f.body if not isinstance(s, ast.Assert) for n in ast.walk(s)]
    for name in reached:
        for i, n in enumerate(nodes(functions[name])):
            changes = []
            if isinstance(n, ast.Constant) and isinstance(n.value, int):
                values = [not n.value] if isinstance(n.value, bool) else [n.value - 1, n.value + 1]
                changes = [("value", v) for v in values]
            elif isinstance(n, ast.Name) and n.id.isupper() and isinstance(constants.get(n.id), int):
                changes = [("id", f"({n.id} {sign} 1)") for sign in "-+"]
            elif isinstance(n, ast.Compare) and not isinstance(n.ops[0], ast.Is):
                changes = [
                    ("ops", n.ops[:j] + [op()] + n.ops[j + 1 :])
                    for j in range(len(n.ops))
                    for op in (ast.Lt, ast.LtE, ast.Gt, ast.GtE, ast.Eq, ast.NotEq)
                    if not isinstance(n.ops[j], op)
                ]
            elif isinstance(n, ast.If):
                changes = [("test", ast.Constant(v)) for v in (True, False)]
            for field, value in changes:
                f = copy.deepcopy(functions[name])
                setattr(nodes(f)[i], field, value)
                code = ast.unparse(f)
                if quote:
                    old = ast.unparse(functions[name]).split("\n")
                    line = next(b for a, b in zip(old, code.split("\n")) if a != b)
                else:
                    new = {"ops": lambda: " ".join(type(o).__name__ for o in value), "test": lambda: value.value}
                    line = f"column {n.col_offset + 1}, {field} becomes {new.get(field, lambda: value)()}"
                yield f"line {n.lineno}: {line.strip()}", (name, code)


def explain(names, why, indent="  ", caught=()):
    """Prints the names under the first reason whose pattern each matches. Both a name left over and a
    pattern wide enough to match a change that was caught are errors."""
    wide = [name for name in caught if any(re.search(pattern, name) for pattern in why.values())]
    assert not wide, "a reason is given for:\n" + "\n".join(wide)
    for reason, pattern in why.items():
        if covered := [name for name in names if re.search(pattern, name)]:
            print(f"{indent}{reason}: {len(covered)}", *covered, sep=f"\n{indent}  ", flush=True)
            names = [name for name in names if name not in covered]
    assert not names, "no reason is given for:\n" + "\n".join(names)
