"""The coin on squares as forms, round by round (proofs/glaze-small-pool.md with no cross), and the claims of the late check."""
import os
import re

from _lasting_late import LANES, LINK, P, lane, root, spare_weights, squares, up, words

HERE = os.path.dirname(os.path.abspath(__file__))
LN2, HALF = 3 << 37, (P + 1) // 2
LEAN = open(os.path.join(HERE, "../../../proofs/glaze-lean.md")).read()
COMB = {128: [int(x) for x in open(os.path.join(HERE, "comb-128.txt")).read().split()], 64: [int(x) for x in re.search(r"\x60{3}text\n(.*?)\x60{3}", LEAN, re.S).group(1).split()]}
FAR = P // 2 + 5 * LN2
inv = lambda x: pow(x, P - 2, P)
value = lambda n, points, c, j: ((FAR if c == n else c * LN2) + COMB[points][j]) % P


def moebius(v):
    v = list(v)
    for i in range(len(v).bit_length() - 1):
        v = [(x - v[k ^ 1 << i]) % P if k >> i & 1 else x for k, x in enumerate(v)]
    return v


TABLE = {m: [moebius(COMB[m][8 * b:8 * b + 8]) for b in range(m // 8)] for m in COMB}
FORMS = {m: [[moebius([pow(t[i], e, P) for t in TABLE[m]]) for i in range(8)] for e in (1, 2)] for m in COMB}


def mix(*parts):
    """A form is a dict: None holds the constant, a slot x its factor, and ("sq", x) the factor of its square. None stands for a form that waits."""
    if any(f is None for _, f in parts):
        return None
    out = {}
    for c, f in parts:
        for v, x in f.items():
            out[v] = (out.get(v, 0) + c * x) % P
    return out


def coin(k, n, points, tree, opened, known, now=None):
    """opened: the opened squares of the sources; known: the values opened so far, by number. It gives the forms that can be built, by number.
    The last number is E less the plain slot. With now(j, form), each value opens as soon as its form stands."""
    forms, count = {}, [0]
    bit = lambda i: {("s", k, i): HALF * inv(root(opened[i])) % P, None: HALF}

    def times(x, y, xx, yy):
        j, count[0] = count[0], count[0] + 1
        f = mix((1, x), (1, y), (-1, {("m", k, j): 1}))
        if f is None:
            return None
        forms[j] = f
        if now:
            now(j, f)
        if j not in known:
            return None
        t = known[j]
        return mix((HALF, {("m", k, j): 2 * t, ("sq", ("m", k, j)): 1, None: t * t}), (-HALF, xx), (-HALF, yy))

    both = lambda x, y: times(x, y, x, y)

    def prefixes(bits):
        out = list(bits)
        if tree:
            for d in range((len(out) - 1).bit_length()):
                out = [both(out[(i >> d << d) - 1], x) if i >> d & 1 else x for i, x in enumerate(out)]
            return out
        for i in range(1, len(out)):
            out[i] = both(out[i - 1], out[i])
        return out

    def monomials(at, size):
        m = {0: {None: 1}, **{1 << i: bit(at + i) for i in range(size)}}
        for j in range(size):
            for i in range(j):
                m[1 << i | 1 << j] = both(m[1 << i], m[1 << j])
        for s, (a, b) in {7: (3, 4), 11: (3, 8), 13: (5, 8), 14: (6, 8), 15: (5, 10)}.items():
            if s < 1 << size:
                m[s] = both(m[a], m[b])
        return m

    lo, hi = prefixes([bit(i) for i in range(up(n, 2))]), prefixes([bit(i) for i in range(up(n, 2), n)])
    g = [i * LN2 for i in range(len(hi))] + [FAR - len(lo) * LN2]
    upper = lambda e: mix(*[(pow(g[i + 1], e, P) - pow(g[i], e, P), x) for i, x in enumerate(hi)])
    chain = mix(*[(LN2, p) for p in lo], (1, times(lo[-1], upper(1), lo[-1], upper(2))))
    low, top = monomials(n, 3), monomials(n + 3, 4 if points == 128 else 3)
    f = lambda e, i: mix(*[(c, top[s]) for s, c in enumerate(FORMS[points][e - 1][i])])
    total = mix((1, chain), (1, f(1, 0)), *[(1, times(low[i], f(1, i), low[i], f(2, i))) for i in range(1, 8)], (-1, {("u", k): 1}))
    if total is not None:
        forms[count[0]] = total
        if now:
            now(count[0], total)
    return forms


def spare(group, l, s, q):
    """The form that opens for a lane of a group while the pool is made."""
    return {**{("sq", ("r", group, l, i)): w for i, w in enumerate(spare_weights(s, q))}, ("v", group, l): P - 1}


def lanes(k, group, n, points, tree, opened, known, seed, count=LANES, zero=False):
    """For each lane: the forms eps that open at the call, their spare slots, and the linear form Lambda that equals the weighted sum of squares if all openings are true."""
    s, q = squares(n, points, tree)
    forms, out = coin(k, n, points, tree, opened, known), []
    gamma = lambda psi: [sum(psi[j] * forms[j].get(("sq", ("m", k, i)), 0) for j in range(q + 1)) % P for i in range(q)]
    for l in range(count):
        psi, omega = ([0] * (q + 1), [0] * s) if zero else (words(seed, "psi %d" % l, q + 1), words(seed, "omega %d" % l, s, True))
        psi, on_squares, h, place = lane(psi, omega, gamma, s, q)
        slots = [("s", k, i) for i in range(s)] + [("m", k, i) for i in range(q)]
        eps = [{x: c, ("r", group, l, i): P - 1} for x, c, i in zip(slots, h, place)]
        plain = [{v: c for v, c in forms[j].items() if v is None or v[0] != "sq"} for j in range(q + 1)]
        lam = mix(*[(-psi[j], plain[j]) for j in range(q + 1)], (1, {None: sum(psi[j] * known[j] for j in range(q + 1)) + sum(w * opened[i] for i, w in enumerate(on_squares))}))
        out.append(dict(eps=eps, place=place, lam=lam, psi=psi, on_squares=on_squares, h=h, g=on_squares + gamma(psi)))
    return out


def claims(k, block, group, n, points, tree, made, eps, spares, link, weights, drop=()):
    """All claims of a call as pairs (form linear in slots, value): the openings eps, the link, and one claim for each lane."""
    s, q = squares(n, points, tree)
    w, out = spare_weights(s, q), []
    if "eps" not in drop:
        out += [(f, t) for x, ts in zip(made, eps) for f, t in zip(x["eps"], ts)]
    if "link" not in drop:
        out += [({("mu", block, j): 1, ("u", k): weights[j]}, link[j]) for j in range(LINK)]
    if "lane" not in drop:
        for l, (x, ts) in enumerate(zip(made, eps)):
            f = mix((1, x["lam"]), (1, {("r", group, l, i): -2 * w[i] * t for i, t in zip(x["place"], ts)}), (-1, {("v", group, l): 1}))
            out.append((f, (sum(w[i] * t * t for i, t in zip(x["place"], ts)) + spares[l]) % P))
    return out
