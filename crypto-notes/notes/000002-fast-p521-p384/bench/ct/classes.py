"""The classes for adapter.c and inverse.c, in the form that the shared tools read (--inputs; ../../../../tools/ct/inputs.py).
LAYOUT has the output of build/layout for the backend under test."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import comb, kinds, routines, solved

read = lambda text: {w[0]: w[1:] for w in map(str.split, text.replace(";", "\n").strip().splitlines())}
LAYOUT = read(os.environ.get("LAYOUT", ""))
ONCE = ("ecdh", "ecdh_fixed", "ecdh_key", "ecdh_fixed_key", "multiply")


def routine(curve, op, layout=LAYOUT):
    base, times = layout[curve][4:6]
    return base if op in ("mul_base", "ecdsa_sign") else times if op.startswith("ecdh") and op in ONCE else "-"


def classes(curve, op, name, size, r):
    cv = kinds.CURVES[curve]
    if name == "point":
        return {"random": kinds.classes("P", cv, r)["random"]}
    if name in ("digest", "Digest", "seed", "Seed"):
        return None
    if name in ("Element", "Scalar"):  # inverse.c
        return kinds.classes("F" if name == "Element" else "S", cv, r)
    if op[-1] == "8":
        return eight(classes(curve, "ecdsa_sign" if name == "Signers" else "ecdh_with", "Key", cv.size, r), cv, r)
    multiplies = (op, name) != ("ecdsa_sign", "Key")
    c = kinds.classes("N", cv, r, multiplies)
    if multiplies and curve in LAYOUT:
        by = routine(curve, op)
        more = routines.scalars(by, cv.n, r) if by != "-" else \
            comb.scalars(comb.Comb(cv, *comb.ONCE[curve]) if op in ONCE else comb.Comb(cv, *map(int, LAYOUT[curve][:4])), r)
        c |= {("comb-" if by == "-" else "routine-") + k: lambda f=f: f().to_bytes(cv.size, "big") for k, f in more.items()}
    return c


def eight(c, cv, r):
    """Eight scalars: all of one class, all equal, in opposite pairs, or one special among random ones."""
    draw, minus = c["random"], lambda k: (cv.n - int.from_bytes(k, "big")).to_bytes(cv.size, "big")
    out = {k: lambda f=f: b"".join(f() for _ in range(8)) for k, f in c.items()}
    out["equal"] = lambda: draw() * 8
    out["opposite-pairs"] = lambda: b"".join(k + minus(k) for k in (draw() for _ in range(4)))
    for k in (k for k in ("fixed", "1", "-1", "sparse") if k in c):
        out["one-" + k] = lambda f=c[k]: (lambda i: b"".join(f() if j == i else draw() for j in range(8)))(r.randrange(8))
    return out


def relations(curve, op, plain, r):
    cv = kinds.CURVES[curve]
    num = lambda v: v.to_bytes(cv.size, "big")
    if op == "ecdsa_sign":
        return {k: lambda f=f: (lambda d, nonce, e: [d, nonce, e[:64]])(*f()) for k, f in kinds.relations("NNe", cv, r).items()}
    if op in ("ecdh", "ecdh_key") and curve in LAYOUT:
        by = routine(curve, op)
        drawn = solved.relations(cv, by, r) if by != "-" else comb.points(comb.Comb(cv, *comb.ONCE[curve]), r)
        return {k: lambda f=f: (lambda d, q: [num(d), num(q[0]) + num(q[1])])(*f()) for k, f in drawn.items()}
    return {}
