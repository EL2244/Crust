"""Circulant codes for cores and for the secret rounding (proofs/cores-circulant.md): chains, matrices, counts, and a switch for the cost scripts.

A code has t vectors of M numbers, and dealer i holds entry i of each. A step (i, j, e, s, h) gives the vector v_i + s 2^h X^e v_j modulo X^M - 1.
The k outputs are the steps named in outs, and output a adds vector a last. So a group has k M lines on t M numbers. A step that is read once
gets no adder of its own: its operands join the adder of the step that reads it.
"""
import json
from math import ceil
from pathlib import Path

import _cores as CO
import _rounding_costs as RC

CODES = [json.loads(x) for x in (Path(__file__).resolve().parent / "_circulant_codes.txt").read_text().splitlines()]
STATE = dict(only=None, stages=1, wide=False, new=24, code=None, late=True, lanes=1)


def adders(c):
    """The adders in order: the vector that each gives, and its operands (vector, turn, sign, shift)."""
    t, reads, ops = c["t"], [x for st in c["steps"] for x in st[:2]], {}
    for n, (i, j, e, s, h) in enumerate(c["steps"]):
        open_ = lambda v: ops.pop(v) if v >= t and reads.count(v) == 1 else [(v, 0, 1, 0)]
        ops[n + t] = open_(i) + [(v, (x + e) % c["M"], y * s, z + h) for v, x, y, z in open_(j)]
    return ops


def expand(c):
    """For each output: its polynomials on the t vectors, and n_c, minus the output of the chain on words of zeros."""
    M, t = c["M"], c["t"]
    v, z = {i: [[int(i == b and j == 0) for j in range(M)] for b in range(t)] for i in range(t)}, {i: 0 for i in range(t)}
    for n, ops in adders(c).items():
        v[n] = [[sum(s * (v[j][b][(l - e) % M] << h) for j, e, s, h in ops) for l in range(M)] for b in range(t)]
        z[n] = sum(s * (z[j] << h) - ((s < 0) << h) for j, e, s, h in ops)      # a subtraction complements, then shifts
    return [v[o] for o in c["outs"]], [-z[o] for o in c["outs"]]


def shape(c):
    rows, nc = expand(c)
    pos, neg = ([sum(max(s * x, 0) for p in r for x in p) for r in rows] for s in (1, -1))
    return dict(P=pos, N=neg, nc=nc, weight=[a + b for a, b in zip(pos, neg)], dealers=[sum(any(p[l] for p in r) for l in range(c["M"])) for r in rows])


def ranges(c, b, nc=None):
    """kappa+ and kappa- of Lemma 3 on cores for each output, without the 16 of the cells. Another nc serves a control."""
    s, k = shape(c), 2 ** (23 - b)
    return [(ceil(P * k + N + (n - 1) * CO.Q / 2 ** b), ceil(P + N * k - n * CO.Q / 2 ** b)) for P, N, n in zip(s["P"], s["N"], nc or s["nc"])]


def matrix(c):
    """The code in the form that the cost scripts read. k counts the lines for each M numbers, and the one column gives the senders of an exact sum."""
    s, k = shape(c), c["M"] * c["k"] / c["t"]
    return dict(f=c["f"], k=k, dealers=c["M"], weight=sum(s["weight"]) / c["k"], cols=[[[1], k * sum(s["dealers"]) / c["k"]]], lines=c["k"] * c["M"], outs=c["k"],
                inner=[[x[3] for x in ops] for n, ops in adders(c).items() if n not in c["outs"]], last=[[x[3] for x in adders(c)[n]] for n in c["outs"]], name=c["name"])


def columns(m, places, extra=()):
    col = lambda ops, x=(): [sum(i >= h for h in ops) + ([0] * (places - len(x)) + list(x))[i] for i in range(places)]
    return [col(x) for x in m["inner"]] + [col(x, extra) for x in m["last"]]


old_shows, old_matrices = CO.shows, CO.Engine.matrices
CO.shows = lambda m, places, extra=(), exact=True: sum(map(CO.column_shows, columns(m, places, extra))) / m["outs"] if "lines" in m else old_shows(m, places, extra, exact)
CO.Engine.matrices = lambda s: [STATE["only"]] if STATE["only"] else old_matrices(s)
MATRIX, memo = {c["name"]: matrix(c) for c in CODES}, {}
usable = lambda e, binary=False: [MATRIX[c["name"]] for c in CODES if c["f"] == e.f and c["M"] <= e.M and (c["binary"] or not binary)]
KEYS = ("show", "masks", "deal", "every", "down", "stream", "rows", "leaves")


def filled(cls, lanes):
    """Groups that are not full are paid whole. wide: groups run over all new blocks of a batch. Else they keep to an item, and a second code or matrix may take the rest."""
    for name, n in (("core", 1536), ("nonce", 1280)):
        def item(s, b, m, *a, _old=getattr(cls, name), _n=n):
            if "lines" not in m or m.get("bare"):
                return _old(s, b, m, *a)
            one, w = lambda x: _old(s, b, dict(x, bare=True) if "lines" in x else x, *a), lanes(s)
            x, u = one(m), w * m["lines"]
            if STATE["wide"]:
                fill, s.attfill = ceil(STATE["new"] * ceil(_n / w) / m["lines"]) * u / (STATE["new"] * _n), ceil(1536 / w) * w / 1536
                return dict(x, **{k: x[k] * fill for k in KEYS})
            if _n == 1536 and u * STATE["stages"] > _n:
                return dict(x, show=1e6)
            whole, key = _n // u * u, (type(s), s.M, s.f, s.T, s.g, s.show, getattr(s, "xi", None), m["name"], b, a, _n)
            best = memo.get(key)
            for y in [] if best else [m] + usable(s) + old_matrices(s):
                v = w * y.get("lines", y["k"])
                z, paid = one(y), ceil((_n - whole) / v) * v
                mix = dict(x, **{k: (x[k] * whole + z[k] * paid) / _n for k in KEYS}, cut=(x["cut"] * whole + z["cut"] * (_n - whole)) / _n)
                mix["dealers"] = mix["deal"] * _n / (x["deal"] * whole / x["dealers"] + z["deal"] * paid / z["dealers"])
                cost = s.total([(mix, 1, _n)])[0]
                if best is None or cost < best[0]:
                    best = cost, mix, (whole + paid) / _n
            memo[key] = best
            s.attfill = best[2] if _n == 1536 else getattr(s, "attfill", 1)
            return dict(best[1])
        setattr(cls, name, item)


def net(s, places, public, count=CO.column_shows):
    """The secret rounding: Shows and numbers for one output, summands, dealers over numbers. late: the vectors that enter last take the public number as inputs.
    Else it is one more operand of the last adder. Places that fill no set of groups take the cheapest of this code and the printed ones."""
    m, w = STATE["code"], STATE["lanes"]
    sh = sum(map(count, columns(m, places, [int(not STATE["late"] and i in public) for i in range(places)]))) / m["outs"]
    D, u = m["dealers"] / m["k"], w * m["lines"]
    whole = 1536 // u * u
    keep, RC.node = RC.node, count
    rest = [(sh, D, m["weight"], m["lines"])] + old_nets(s, places, public)
    RC.node = keep
    paid = lambda x: ceil((1536 - whole) / (w * x[3])) * w * x[3]
    x = min(rest, key=lambda x: paid(x) * x[0])
    D = (D * whole + x[1] * paid(x)) / 1536
    return (sh * whole + x[0] * paid(x)) / 1536, D, (m["weight"] * whole + x[2] * (1536 - whole)) / 1536, m["dealers"] / D


old_nets, old_ahead = RC.Eng.nets, RC.Eng.ahead
RC.Eng.nets = lambda s, places, public: [net(s, places, public)] if STATE["code"] else old_nets(s, places, public)


def ahead(s, form, b, r, K):
    STATE["engine"] = s
    out = old_ahead(s, form, b, r, K)
    if not (STATE["code"] and STATE["late"]):
        return out
    x = 192 * (b + 4 if form != "window" else 4 if s.mode == "seeds" else 27)      # bits that a late input lists beside those of a drawn number
    return [(a[0], a[1] + x, (a[1] + x) / STATE["code"]["dealers"], *a[3:6], a[6] + (8 * x * s.keys * (s.M - s.f) / s.M / RC.AES if s.mode == "seeds" else 0), *a[7:9], a[9] + x) for a in out]


RC.Eng.ahead = ahead


def patch(space, seen=None):
    """Lays the switch into the functions of a cost script and of those that it has read."""
    seen = seen if seen is not None else set()
    if id(space) in seen:
        return
    seen.add(id(space))
    if "more" in space and "products" in space and not space.get("_circ"):
        old, products, space["_circ"] = space["more"], space["products"], True
        space["more"] = lambda text, places, extra: (lambda m: sum(products(c) - CO.column_shows(c) for c in columns(m, places, extra)) / m["outs"])(json.loads(text)) if '"lines"' in text else old(text, places, extra)
        filled(space["Cores"], lambda s: round(1 / s.show))
        nets = space["net_products"]
        space["net_products"] = lambda *a: net(STATE["engine"], *a[-2:], products)[0] if STATE["code"] else nets(*a)
    if "Dealt" in space and "senders" in space and not space.get("_circ"):
        space["_circ"] = True
        filled(space["Dealt"], lambda s: 3 * s.k)
    if "Packed" in space and "floored" in space and not space.get("_circ"):
        P, space["_circ"] = space["Packed"], True
        fill, item = P._fill, P._item
        P._fill = lambda s, m, n: 1 if "lines" in m else fill(s, m, n)
        P._item = lambda s, x, m, *a: item(s, x, dict(m, k=23 * m["dealers"] / x["leaves"]) if "lines" in m else m, *a)
    for v in list(space.values()):
        if isinstance(v, dict) and "__file__" in v:
            patch(v, seen)


def under(m, work, **state):
    keep = dict(STATE)
    STATE.update(only=m, **state)
    try:
        return work()
    finally:
        STATE.update(keep)
