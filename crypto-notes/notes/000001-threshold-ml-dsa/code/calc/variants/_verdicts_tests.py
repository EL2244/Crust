"""The form, tie, fit, column and correlation tests of a dispute, for public_verdicts_inputs.py. They read a case: public data, one statement, three messages and the ciphertexts of the kind."""
from _verdicts_world import *


class Case:
    def __init__(c, w, group, table, re, dg, entries, lists, i, st, msgs, cts, dn):
        c.w, c.group, c.table, c.re, c.dg, c.entries, c.lists, c.i, c.st, c.msgs, c.cts, c.dn = w, group, table, re, dg, entries, lists, i, st, msgs, cts, dn
        c.S, c.kind, c.j, c.T = st["task"]["S"], st["kind"], st["j"], group["T"]
        c.classes, c.padded = KIND[c.kind], KIND[c.kind][-2:]

    def answer(c, n):
        if len(c.st["answers"]) < n:
            raise Form
        return c.st["answers"][n - 1]

    def coin(c, k):
        if len(c.st["coins"]) < k:
            raise Form
        return c.st["coins"][k - 1]

    def index(c): return whole(c.answer(1), 1, DIFFERS + 1)[0]
    def rho(c, name, n): return bits(c.coin(1), c.dn, name, n)
    def n(c, name): return count(name, c.T)

    def second(c):
        r = Cursor(c.answer(2))
        out = dict(rem={x: r.ints(c.n(x), 2**BITS) for x in c.classes}, off=[] if c.kind else r.ints(NW, 512), roots=r.labels(2))
        out |= dict(zip(("sb", "rt", "gh"), r.labels(3)), path=r.labels(2 * PER * c.st["task"]["blocks"] - 1), g=r.ints(2 * WT, Q) if c.st["flag"] else [])
        r.end()
        return out

    def third(c):
        r = Cursor(c.answer(3))
        out = dict(dV={x: r.ints(VEC, Q) for x in c.classes}, dY={x: [0] * VEC if c.kind else [y - 2 * RY for y in r.ints(VEC, 4 * RY)] for x in c.classes})
        out |= dict(du={p: {x: r.ints(VEC, CLASS[x][0]) for x in c.padded} for p in others(c.S, c.i)}, dT=[y - 2 * RT for y in r.ints(VEC, 4 * RT)], dE=[y - 2**31 for y in r.ints(VEC, 2**32)])
        r.end()
        return out

    def sixth(c):
        r = Cursor(c.answer(6))
        out = dict(sa=r.ints(2 * DIM, Q), token=r.raw(L))
        r.end()
        return out

    def sent(c):
        a, b = Cursor(c.msgs[0]), Cursor(c.msgs[2])
        out = dict(cm=a.raw(L), body=a.ints(NW, 2**14), v=whole(c.msgs[1], 1, CLASS["v"][0]), lock=b.ints(c.n("lock"), 2**11), z=b.ints(NY, 256 * q))
        a.end(), b.end()
        return out

    def digits(c): return [(x - h) % 2**14 for x, h in zip(c.sent()["body"], hide(c.st["bid"], c.j, c.i, c.st["opener"]))]
    def strings(c): return candidates(*c.st["cands"])

    def dW(c, x):
        m = c.sent()
        if x == "z":
            if c.index() == DIFFERS:
                raise Form
            return [a - b for a, b in zip(m["z"], zmask(c.st["bid"], c.j, c.i, c.strings()[c.index()]))]
        return [0] * NY if x == "y" else [start(d) + o for d, o in zip(c.digits(), c.second()["off"])] if x == "yp" else m[x]

    def map(c, x, rho): return [-r for r in rho] if x == "y" else rho if x == "z" else [cent(dot(col, rho), q) for col in zip(*matrix(c.group["seed"]))]

    def misfit(c, x, rests, scale, limit):
        """True if a sum of class x misses its place by more than the limit, for remainders over 2^scale."""
        M, a, dW = CLASS[x][0], c.third(), c.dW(x)
        for s, rho in enumerate(c.rho(x, c.n(x))):
            dU = sum((1 if c.i < p else -1) * u[x][s] for p, u in a["du"].items()) if x in c.padded else 0
            inside = (M // q * a["dY"][x][s] + dU - dot(rho, dW) << scale) + dot(rho, rests)
            if abs(cent((M * a["dV"][x][s] << scale) + Q * inside, Q * M << scale)) > limit:
                return True
        return False

    def ranges(c, dy=0, dt=0, de=0):
        a = c.third()
        return all(abs(y) <= RY - dy for v in a["dY"].values() for y in v) and all(abs(y) <= RT - dt for y in a["dT"]) and all(abs(y) <= c.re - de for y in a["dE"])

    def form(c, step):
        c.sent(), c.index(), c.second()
        if step > 2:
            c.third()
        if step > 3:
            whole(c.answer(4), L, 256), whole(c.answer(5), L, 256), c.sixth()

    def tie(c, step):
        a = c.second()
        return (all(o < binsize(d) for d, o in zip(c.digits(), a["off"])) and climb(a["roots"][0], 2 * c.j + c.kind, a["path"]) == c.st["jr"]
                and bond(c.dg, c.i, a["rt"], a["gh"], a["sb"]) == c.entries[c.i - 1][0] and (not c.st["flag"] or H("ia-values", a["g"]) == a["gh"]) and (step < 3 or c.ranges()))

    def fit(c):
        rem = c.second()["rem"]
        return not any(c.misfit(x, [2**BITS - 2 * r - 1 for r in rem[x]], BITS + 1, Q * (SPAN + math.isqrt(96 * c.n(x)) + 3)) for x in c.classes)

    def cells(c, pool, two): return [x for n in c.classes for x in pool[n]] + (symbols(pool["uk"]) if c.kind else two["y"])

    def inner(c, x, pool, sh):
        """The vector under the bits in dV."""
        nu, sy = shuffle(pool[x], c.st["fb"], tid_of(c.st["task"]), c.j, c.i, x), [0] * c.n(x)
        if x == "lock":
            at = NC * c.S.index(c.i)
            sy[at:at + NC] = symbols(pool["uk"])
        return [p + near(Q, CLASS[x][0] << K) * n + near(Q, 2**NB) * s for p, n, s in zip(share(c.cts[x], sh, c.S, c.i), nu, sy, strict=True)]

    def errors(c, sa, sh):
        a = c.second()
        out = [s - dot(r, sh) for s, r in zip(sa, halves(c.dg, c.i, a["sb"]))]
        if not c.st["flag"]:
            return out + [0] * (2 * WT)
        bl = [l - z for l, z in zip(c.lists[c.i - 1], zero_sums(weights(c.dg, c.entries), c.table, sh))]
        return out + [g - dot(v, sh) - (bl[n // 2] << HIGH * (n % 2)) for n, (g, v) in enumerate(zip(a["g"], vectors(c.dg, c.i, a["sb"])))]

    def claims(c, pool, two):
        a, sa, ix = c.third(), c.sixth()["sa"], c.index()
        for x in c.classes:
            inner = c.inner(x, pool, two["sh"])
            for s, rho in enumerate(c.rho(x, c.n(x))):
                if (dot(rho, inner) + two["mk"][x][s] - a["dV"][x][s]) % Q or not c.kind and dot(c.map(x, rho), two["y"]) + two["mY"][x][s] != a["dY"][x][s]:
                    return False
            if any(abs(n) > CLASS[x][1] << K for n in pool[x]):
                return False
        cells, errors = c.cells(pool, two), c.errors(sa, two["sh"])
        return (all(dot(r, cells) + m == d for r, m, d in zip(c.rho("cells", len(cells)), two["mT"], a["dT"]))
                and all((dot(r, errors) + m - d) % Q == 0 for r, m, d in zip(c.rho("errors", len(errors)), two["mE"], a["dE"]))
                and (not c.kind or (pool["uk"] not in c.strings() if ix == DIFFERS else pool["uk"] == c.strings()[ix])))

    def opening(c): return c.second()["roots"] + [c.answer(4)], (c.dn, c.coin(2), c.coin(3), c.coin(4), c.answer(5))

    def column(c):
        a, (roots, coins) = c.sixth(), c.opening()
        return H("public", c.dg, c.i, a["sa"]) == c.second()["rt"] and c.w.holds(a["token"], roots, coins, c.claims)

    def fails(c, step):
        """The name of the first test of this step that fails, or None."""
        try:
            c.form(step)
            return "tie" if not c.tie(step) else "fit" if step > 2 and not c.fit() else "column" if step > 3 and not c.column() else None
        except Form:
            return "form"

    def centred(c): return [2 * o + 1 - binsize(d) for d, o in zip(c.digits(), c.second()["off"])]


def leans(own, rest):
    """The correlation test, on offsets counted in halves."""
    total = [sum(col) for col in zip(*rest)]
    p = dot(own, total)
    return p > 0 and p * p > (2 * LEAN) ** 2 * dot(total, total)


def ciphertexts(w, table, st, block, ctv, T):
    """The ciphertexts of the kind, from those of the block that the kind reads (by place), the table, the pick and v'."""
    j, at = st["j"], needs(st["j"], st["kind"])
    if st["kind"] == 0:
        return dict(y=rows(block[at[0]], 0, NY), yp=rows(block[at[0]], NY, NY + NW), z=ct_z(table, challenge(st["pick"]))), None
    sw = w.switched(table, ctv, ct_b([block[n] for n in at], st["v"]), st["v"])
    return dict(v=ctv, lock=w.lock(sw, st["bid"], j, st["pick"], st["v"], T)), sw
