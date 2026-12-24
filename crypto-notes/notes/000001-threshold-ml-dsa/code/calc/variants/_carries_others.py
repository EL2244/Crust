"""Rows for the engine on modules and Glaze's coins on modules (proofs/engine-carries.md)."""
import io
import sys
from contextlib import contextmanager, redirect_stdout
from importlib import import_module
from math import log2
from pathlib import Path

import _carries_count as K

HERE = Path(__file__).resolve().parent
sys.path.append(str(HERE.parent / "moulin"))
costs, modules, EF = import_module("costs"), import_module("engine_modules"), import_module("engine_figures")
N = K.N
add = lambda *xs: tuple(map(sum, zip(*xs)))


# ---- modules ----
def carried(f):
    def g(t, layout, opened, *rest):
        out, less = list(f(t, layout, opened, *rest)), K.saved(t, costs.EXPECTED[layout][1], opened)
        out[2] = (out[2][0] - less[0], out[2][1] - less[1])
        return tuple(out)
    return g


@contextmanager
def engines(new, ring=None):
    keep = costs.engine, modules.engine
    modules.engine = carried(keep[1]) if new else keep[1]
    costs.engine = ring(keep, new)
    try:
        yield
    finally:
        costs.engine, modules.engine = keep


on_modules = lambda keep, new: modules.engine
on_ring = lambda keep, new: carried(keep[0]) if new else keep[0]


def moulin_modules(t, n, new, name=None, c=None, ring=on_modules):
    with engines(new, ring):
        return costs.cell(t, n, name or ("small" if t <= 40 else "large"), c or costs.HASHED)


G = {}


def glaze_parts():
    if not G:
        G.update(__file__=str(HERE / "glaze_modules.py"), __name__="glaze_modules")
        with redirect_stdout(io.StringIO()):
            exec((HERE / "glaze_modules.py").read_text().split("\nnear = lambda")[0], G)
    return G


def glaze(new, f):
    g = glaze_parts()
    g["coin"].cache_clear()
    with engines(new, on_ring):
        return f(g)


def sign(form, ct, new, t=17):
    """Bytes for a sign in a session of squares only, as reject_term_mixed.py counts them."""
    with engines(new, on_ring):
        costs.EXPECTED["pool"], c = (ct, ct), costs.HASHED
        up, key, products, first, response = (costs.engine if form == "ring" else modules.engine)(t, "pool", ct * N)
        x = add(costs.listed(t, 2 * costs.NONCE + 3 * c["toss"]), up, costs.echo(t, c["opening"]), key, costs.final_check(t, c, first, response), products)
    return tuple(v / (ct * N) / ((1 - max(costs.own_checks(t), 2e-4 * t)) * (1 - ct * N / costs.P)) for v in x)


THEOREM = ((8, 8, 2.41, 13, .97, 132e3), (7, 10, 2.79, 14, .95, 171e3), (16, 16, 4.39, 19, .83, 726e3), (14, 20, 5.52, 22, .67, 2690e3))
CAPPED = ((17, 25, 24, 0, 874e3, 2.0e6), (17, 25, 24, 1, 443e3, None), (17, 25, "A", 0, 1680e3, None))
KEPT = []


def rows():
    if KEPT:
        return KEPT
    out = KEPT
    shape = lambda k: (*costs.EXPECTED[k][:2], costs.OPENED[k] if isinstance(k, str) else costs.SIGNS * k)
    printed = {3: (6.45, 71.6, 65.8, 62.5), 17: (6.65, 72.2, 66.9, 63.5), 67: (7.61, 75.0, 70.9, 67.0), 128: (11.0, 86.5, 72.5, 68.9)}
    for t, n in ((3, 5), (17, 25), (67, 100), (128, 128)):
        a, b = moulin_modules(t, n, False), moulin_modules(t, n, True)
        for (key, figure, layout), x in zip((("one", "later", 32), ("first", "first, batch of 4", 4), ("key", "key generation", "key"), ("old", "resharing, old party", "reshare")), printed[t]):
            out.append(("unaided Moulin on modules", "%d of %d" % (t, n), figure, (x * 1e6, None), tuple(a[key][:2]), tuple(b[key][:2]), shape(layout)))
    for t, n, level, chain, pf, x in THEOREM:
        f = lambda g: (g["priced"](t, n, "long", pf, 1.92, level, 1, chain), g["coin"]("long", t, chain, g["priced"](t, n, "long", pf, 1.92, level, 1, chain)[4])[3])
        (a, size), (b, _) = glaze(False, f), glaze(True, f)
        out.append(("Glaze on modules", "%d of %d" % (t, n), "later, row of the theorem", (x, None), (a[0] * 1e3, a[3] * 1e3), (b[0] * 1e3, b[3] * 1e3), (*G["layout"](size, chain), (chain + 7) * size)))
    for t, n, cap, centred, x, y in CAPPED:
        f = lambda g: (lambda r: (r, g["coin"]("long", t, r[7], r[4])[3]))(g["glaze"](t, n, cap, centred, "long"))
        (a, size), (b, _) = glaze(False, f), glaze(True, f)
        figure = "later, %s, %s" % ("2^24 signatures" if cap == 24 else "2^44 attempts", "centred" if centred else "plain")
        out.append(("Glaze on modules", "%d of %d" % (t, n), figure, (x, y), (a[0] * 1e3, a[3] * 1e3), (b[0] * 1e3, b[3] * 1e3), (*G["layout"](size, a[7]), (a[7] + 7) * size)))
    for form, ct, x in (("ring", 648, 20.5), ("modules", 648, 26.0)):
        out.append(("a sign on the %s" % form if form == "ring" else "a sign on modules", "17 signers", "long session", (x, None), sign(form, ct, False), sign(form, ct, True), (ct, ct, ct * N)))
    return out


top = lambda ws: 155 * sum(ws)


def checks():
    out = []
    for design, setting, figure, printed, old, new, _ in rows():
        for x, y in zip(printed, old):
            if x:
                digits = 2 if x == 2.0e6 else 3
                out.append(("%s, %s, %s: the count without carries gives %.4g for %.4g" % (design, setting, figure, y, x), "%.*g" % (digits, y) == "%.*g" % (digits, x)))
    e, c, t = EF.constants(), modules.module_constants(), 128
    p, d = e["p"], 256
    phase = top(EF.weights(16) + [3 * EF.weights(16)[-1]]) + p[0] // 2
    x = t * (t * top(EF.weights(45)) + (t * t + t) * d * phase**2) / (p[0] * p[1] * p[2] * p[3]) + t * t * 2.0**-60
    out.append(("modules, 128 parties, hard sizes: T sp/Q1 within 2^%.2f, under 2^-20" % log2(x), x < 2.0**-20))
    rest = t * (top(modules.chain(c["kd2"])) + 2**42) + t * t * 129 * d * 48**2
    out.append(("modules: JointKey rounds on honest sums, rest 2^%.1f under half the gap 2^%.1f" % (log2(rest), log2(c["Ups"] / 2)), rest < c["Ups"] / 2))
    whole = c["Ups"] * t * (top(modules.chain(c["kd"])) + t * d * 48**2) + rest
    out.append(("modules: the opened key lies within 2^%.1f, under Q2/2" % log2(whole), whole < p[0] * p[1] * p[2] / 2))
    return out


if __name__ == "__main__":
    for r in rows():
        print(r[0], "|", r[1], "|", r[2], "|", r[3], "|", *("%.4g" % v if v else "-" for v in r[4] + r[5]), "| %.1f%%" % (100 * (1 - r[5][0] / r[4][0])), r[6])
    for name, ok in checks():
        print("ok  " if ok else "FAIL", name)
