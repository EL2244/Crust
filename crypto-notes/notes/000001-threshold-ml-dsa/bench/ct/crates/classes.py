"""Classes by the name of an input (src/lib.rs), plus all secrets of a call together at one end of their ranges."""
import re
import inputs

drawn = {}


def classes(set, op, name, size, r):
    c = inputs.octets(size, r)
    if m := re.search(r"_(below|pm)(2e)?(\d+)$", name):
        n = 2 ** int(m[3]) if m[2] else int(m[3])
        width = 4 if n < 2 ** 31 else 8 if n < 2 ** 63 else 16
        c = inputs.vectors(*((0, n - 1) if m[1] == "below" else (-n, n)), size // width, width, r)
    elif name.endswith("_word"):
        c = inputs.vectors(0, 2 ** 64 - 1, size // 8, 8, r)
    elif name.endswith("_seed"):
        c = {k: c[k] for k in ("random", "fixed", "0", "-1")}
    if "low" in c and c["low"]() == c["0"]():
        del c["low"]
    drawn.setdefault((set, op), {})[name] = c
    return c


def relations(set, op, plain, r):
    all = drawn.get((set, op), {})
    if sum(name[0].isupper() for name in all) < 2:
        return {}
    pick = lambda c, names: next(c[k] for k in names + ("random",) if k in c)
    together = lambda *names: lambda: [pick(c, names if name[0].isupper() else ())() for name, c in all.items()]
    kinds = ("0",), ("high", "-1"), ("low", "0"), ("sparse",)
    return {k[0]: together(*k) for k in kinds if k[0] == "high" or any(k[0] in c for name, c in all.items() if name[0].isupper())}
