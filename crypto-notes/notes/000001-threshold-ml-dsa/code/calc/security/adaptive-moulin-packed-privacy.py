#!/usr/bin/env python3
"""Packed Moulin: a second run with other signs and the same view, on small shapes of the packed batch.

Run:  python3 adaptive-moulin-packed-privacy.py      (about two minutes on four cores; needs numpy)

The model follows specs/moulin-packed.md over a 20-bit prime: the deals by corrections, zero, mixing and unpacking masks
with their offsets, each kind of opening but the bit, returned shares, a last fold of products under pads, and both lists
for the test of degrees. Streams are ideal, a unit has 4 values in place of 256, and the coins are fixed. It leaves out the
first fold, the relations on roots, the linear and unmixing pairs of the check, u', rounding, the audit and all lies.
For a set C it flips signs, keeps all streams that touch C, solves for other streams between parties outside C, runs
again from the start, and compares all that the coordinator sees. The controls take f + 1 parties, let one zero mask serve
two squares, or draw one output too many from each dealing. There the search must find no second run.
"""
import itertools
import random
import sys
from multiprocessing import Pool

import numpy as np

p = 1000003  # 3 mod 4
H = [[1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1], [1, -1, -1, 1]]
R0, SIGMA, R2 = 5, 7, 100  # the coins for relations, slots and the last fold


def inv(a): return pow(int(a) % p, -1, p)


def lag(xs, at):
    out = []
    for a in xs:
        n = d = 1
        for b in xs:
            if b != a:
                n, d = n * (at - b) % p, d * (a - b) % p
        out.append(n * inv(d) % p)
    return out


def ev(points, at): return sum(w * y for w, y in zip(lag(list(points), at), points.values())) % p
def mixed(u): return [sum(H[a][b] * u[b] for b in range(4)) % p for a in range(4)] + u[4:]


def solve(A, b):
    A, r, pivots = np.concatenate([A % p, (b % p)[:, None]], 1), 0, []
    for c in range(A.shape[1] - 1):
        rows = np.nonzero(A[r:, c])[0]
        if len(rows) == 0:
            continue
        A[[r, rows[0] + r]] = A[[rows[0] + r, r]]
        A[r] = A[r] * inv(A[r, c]) % p
        rows = np.nonzero(A[:, c])[0]
        rows = rows[rows != r]
        A[rows] = (A[rows] - A[rows, c][:, None] * A[r][None, :]) % p
        pivots.append(c)
        r += 1
        if r == A.shape[0]:
            break
    if np.any(A[r:, -1]):
        return None
    x = np.zeros(A.shape[1] - 1, dtype=np.int64)
    x[pivots] = A[:len(pivots), -1]
    return x


def comb(terms):
    """A linear form in the stream values is a dictionary from their numbers to factors."""
    out = {}
    for w, form in terms:
        for a, b in form.items():
            out[a] = (out.get(a, 0) + w * b) % p
    return out


def poly(points): return lambda at: comb(zip(lag(list(points), at), points.values()))


class Model:
    def __init__(s, f, k, m, w, fault):
        s.f, s.k, s.fault, s.c = f, k, fault, -(-4 // k)
        s.S = list(range(1, m + 1))
        s.W, s.D, s.slots = s.S[:w], s.S[:2 * f + 1], [0] + list(range(129, 128 + k))
        s.wd, s.var, s.told, c = m - f + (fault == "wide"), {}, [], s.c
        s.tied = -(-(c + 1) // s.wd)
        working, outputs = c - (-(6 * c + 3) // s.wd), k * s.tied - (-(12 * c + 5) // s.wd)
        masks = c + s.tied - (-(6 * c + 1) // s.wd)
        plain, kept, Z, offset = s.deal("plain", s.S, f + k - 1, working), s.deal("kept", s.W, f, outputs), {}, {}
        for i in s.S:
            unit = [plain[a, i](t) for t in s.slots for a in range(c)]
            back = [comb((inv(4) * H[a][b], unit[b]) for b in range(4)) for a in range(4)] + unit[4:]
            for g in range(masks):
                target = [back[c * t + g] if g < c else kept[k * (g - c) + t, i](0) if g < c + s.tied else {} for t in range(k)]
                Z[g, i] = poly({j: s.stream("mask", g, i, j) for j in s.S if j != i} | {0: target[0]})
                for t in range(1, k):
                    offset[g, i, t] = comb([(1, Z[g, i](s.slots[t])), (-1, target[t])])
                    s.told.append(offset[g, i, t])
        s.P = {x: s.drawn(working, lambda g, i: plain[g, i](x)) for x in s.S + s.slots}
        s.K = {x: s.drawn(outputs, lambda g, i: kept[g, i](x)) for x in s.W + [0]}
        s.Z = {x: s.drawn(masks, lambda g, i: Z[g, i](x)) for x in s.S}
        s.off = {t: s.drawn(masks, lambda g, i: offset[g, i, t]) for t in range(1, k)}
        for e, (i, j) in itertools.product(range(12 * c), itertools.combinations(s.S, 2)):
            s.stream("pad", e, i, j)

    def stream(s, *name): return {s.var.setdefault(name, len(s.var)): 1}
    def drawn(s, n, of): return [comb((pow(i, r, p), of(g, i)) for i in s.S) for g in range(n) for r in range(s.wd)]
    def pad(s, e, j): return {s.var["pad", e, min(i, j), max(i, j)]: 1 if j < i else p - 1 for i in s.S if i != j}
    def hidden(s, n, t): return s.wd * (s.k * (n // s.wd) + t) + n % s.wd

    def deal(s, name, G, degree, n):
        polys = {}
        for g, i in itertools.product(range(n), s.S):
            B = [G[(g + j) % len(G)] for j in range(len(G) - degree - 1)]
            U = B if i not in G else [x for x in B if x != i] if i in B else B[1:]
            v = {j: s.stream(name, g, i, j) for j in G if j != i}
            polys[g, i] = poly({j: v[j] for j in v if j not in U})
            s.told += [comb([(1, polys[g, i](j)), (-1, v[j])]) for j in U]
        return polys

    def run(s, x):
        """One run on the stream values x. view is all that the coordinator sees."""
        c, k, S, W, wd, A = s.c, s.k, s.S, s.W, s.wd, s.S + s.slots
        val = lambda form: sum(b * int(x[a]) for a, b in form.items()) % p
        P, K, Z, off = ({j: [val(t) for t in part[j]] for j in part} for part in (s.P, s.K, s.Z, s.off))
        view, shown = [val(t) for t in s.told], []
        plain, to_S, to_W = itertools.count(wd * c), itertools.count(), itertools.count()
        first = wd * (c + s.tied)
        zero = itertools.chain([first] * (s.fault == "twice"), itertools.count(first))
        take = lambda n: [{j: P[j][e] for j in A} for e in itertools.islice(plain, n)]

        def reveal(z, mask):
            sent = {j: (z[j] - Z[j][mask]) % p for j in S}
            view.extend(sent.values())
            shown.append((z, mask))
            return [(ev(sent, s.slots[t]) + (off[t][mask] if t else 0)) % p for t in range(k)]

        def back(values, G, g, at):
            points = values | {G[(g + j) % len(G)]: 0 for j in range(s.f)}
            return {j: ev(points, j) for j in at}
        give = lambda o: back(dict(zip(s.slots, o)), S, next(to_S), A)

        signs, products, out = [], [], []
        for a in take(3 * c):
            roots = [pow(y, (p + 1) // 4, p) for y in reveal({j: a[j] * a[j] % p for j in S}, next(zero))]
            roots = [min(y, p - y) for y in roots]
            give(roots)
            signs.append((a, give([inv(y) for y in roots])))
        for (a, over), r in zip(signs, take(3 * c)):
            G = give(reveal({j: (a[j] * over[j] - r[j]) % p for j in S}, next(zero)))
            out.append({j: (r[j] + G[j]) % p for j in A})
            products.append((a, over))
        left, right, last = out[:c], out[c:2 * c], out[2 * c:]
        o = [reveal({j: (left[a][j] * right[a][j] + signs[a][0][j] * signs[a][1][j]) % p for j in S}, wd * a) for a in range(c)]
        u = mixed([o[a][t] for t in range(k) for a in range(c)])
        products += list(zip(left, right))
        for a in range(c):
            G = give([u[c * t + a] for t in range(k)])
            products.append((last[a], {j: (P[j][wd * a] + G[j]) % p for j in A}))
        for a in range(c):
            for y in reveal({j: last[a][j] * products[4 * c + a][1][j] % p for j in S}, wd * c + a):
                back({0: y}, W, next(to_W), W)
        reveal({j: left[0][j] for j in S}, wd * c + c)
        # The last fold. A kept mask plus a public value stands for the target on W.
        x0, y0, _ = take(3)
        products += [(a, a) for a, _ in signs[:c]]
        n, blind, masks = 6 * c, wd * c + 6 * c + 2, wd * k * s.tied
        xs = [x0] + [{j: pow(R0, g + 1, p) * a[j] % p for j in A} for g, (a, _) in enumerate(products)]
        ys = [y0] + [b for _, b in products]
        at, over_slots = list(range(2 * n + 1)), lambda h: sum(pow(SIGMA, t + 1, p) * h[s.slots[t]] for t in range(k)) % p
        mu = {j: over_slots({t: lag(S, t)[j - 1] for t in s.slots}) for j in S}
        L, h_W, h, terms = dict(zip(s.D, lag(s.D, 0))), {}, {}, []
        for q, e in enumerate(e for e in at if e != 1):
            w = lag(at[:n + 1], e)
            both = {j: sum(a * b[j] for a, b in zip(w, xs)) * sum(a * b[j] for a, b in zip(w, ys)) % p for j in A}
            terms.append({j: (mu[j] * both[j] - (L[j] * K[j][masks + q] if j in L else 0)) % p for j in S})
            sent = [(terms[q][j] + val(s.pad(q, j))) % p for j in S]
            view += sent
            h_W[e], h[e] = {j: (sum(sent) + K[j][masks + q]) % p for j in W}, over_slots(both)
        z, target = sum(h[e] for e in range(2, n + 1)) + over_slots({t: xs[1][t] * ys[1][t] for t in s.slots}), masks + 2 * n
        view.append((z - K[0][target]) % p)
        h_W[1] = {j: (K[j][target] + view[-1] - sum(h_W[e][j] for e in range(2, n + 1))) % p for j in W}
        l1, l2 = lag(at[:n + 1], R2), lag(at, R2)
        view += [sum(a * b[j] for a, b in zip(l1, part)) % p for part in (xs, ys) for j in S]
        view += [sum(a * h_W[e][j] for a, e in zip(l2, at)) % p for j in W]
        for V, G, b in ((P, S, blind), (K, W, target + 1)):
            view += [(V[j][b] + sum(pow(R0, g + 1, p) * y for g, y in enumerate(V[j]) if g != b)) % p for j in G]
        return dict(view=view, P=P, shown=shown, terms=terms, xs=xs, ys=ys, l1=l1, h=h, z=z, masks=masks, target=target, blind=blind,
                    signs=[[a[t] * over[t] % p for t in s.slots] for a, over in signs])


def second_run(f, k, m, w, fault, C, seed):
    """True if a run with other signs has the same view and the same streams at C."""
    rng, s = random.Random(seed), Model(f, k, m, w, fault)
    c, wd, x = s.c, s.wd, np.array([rng.randrange(p) for _ in s.var], dtype=np.int64)
    one, a0 = s.run(x), s.wd * s.c
    free = {v: n for n, v in enumerate(v for name, v in s.var.items() if name[2] not in C and name[3] not in C)}
    # The moves of working values by slot (dP) and of output values (dK). Masks follow the values that they hide.
    flips = [[rng.randrange(2) or (n, t) == (0, 0) for t in range(k)] for n in range(3 * c)]
    dP = {a0 + n: [-2 * one["P"][t][a0 + n] * flip % p for t, flip in zip(s.slots, row)] for n, row in enumerate(flips)}
    old = one["signs"]
    new = [[-y % p if flip else y for y, flip in zip(*pair)] for pair in zip(old, flips)]
    dP |= {a0 + 3 * c + n: [(a - b) % p for a, b in zip(new[n], old[n])] for n in range(3 * c)}
    units = [mixed([(sn[a][t] * sn[c + a][t] + sn[a][t]) % p for t in range(k) for a in range(c)]) for sn in (old, new)]
    dP |= {wd * a: [(units[1][c * t + a] - units[0][c * t + a]) % p for t in range(k)] for a in range(c)}
    dK = {s.hidden(a, t): (new[2 * c + a][t] * units[1][c * t + a] - old[2 * c + a][t] * units[0][c * t + a]) % p for a in range(c) for t in range(k)}
    dK |= {s.hidden(c, t): (new[0][t] - old[0][t]) % p for t in range(k)}
    still = lambda G: dict.fromkeys(sorted(G, key=lambda j: j not in C)[:max(f, len(C & set(G)))], 0)
    masks, pads = [], []
    # Each pass fixes one more layer: masks of openings round by round, then the values of the check, then pads.
    for step in range(12):
        rows = [(t, 0) for t in s.told] + [(s.Z[j][g], y) for g, j, y in masks] + [(s.pad(q, j), y) for q, j, y in pads]
        rows += [(s.P[j][n], ev(dict(zip(s.slots, dP.get(n, [0] * k))) | still(s.S), j)) for n in range(len(s.P[1])) for j in s.S]
        rows += [(s.K[j][n], ev({0: dK.get(n, 0)} | still(s.W), j)) for n in range(len(s.K[1])) for j in s.W]
        A = np.zeros((len(rows), len(free)), dtype=np.int64)
        for r, (form, _) in enumerate(rows):
            for v, y in form.items():
                if v in free:
                    A[r, free[v]] = y
        move = solve(A, np.array([y for _, y in rows], dtype=np.int64))
        if move is None:
            return False
        y = x.copy()
        y[list(free)] = (y[list(free)] + move) % p
        two = s.run(y)
        if two["view"] == one["view"]:
            return two["signs"] != old
        upto = [3 * c, 6 * c, 7 * c, 8 * c + 1][min(step, 3)]
        masks = [(g, j, (b[j] - a[j]) % p) for (a, g), (b, _) in list(zip(one["shown"], two["shown"]))[:upto] for j in s.S]
        if step >= 4:
            b = one["blind"]
            for n, part in ((b - 2, "xs"), (b - 1, "ys")):
                dP[n] = [-inv(one["l1"][0]) * sum(a * (v[t] - u[t]) for a, u, v in list(zip(one["l1"], one[part], two[part]))[1:]) % p for t in s.slots]
            dP[b] = [-sum(pow(R0, g + 1, p) * d[t] for g, d in dP.items() if g != b) % p for t in range(k)]
        if step >= 5:
            dK |= {one["masks"] + q: (two["h"][e] - one["h"][e]) % p for q, e in enumerate(one["h"])}
            b = one["target"] + 1
            dK[b - 1] = (two["z"] - one["z"]) % p
            dK[b] = -sum(pow(R0, g + 1, p) * d for g, d in dK.items() if g != b) % p
        if step >= 6:
            pads = [(q, j, (a[j] - b[j]) % p) for q, (a, b) in enumerate(zip(one["terms"], two["terms"])) for j in s.S]
    return False


CASES = (  # f, slots, parties, holders; size of C, sets to try, fault
    ((2, 2, 7, 5), 1, 7, None), ((2, 2, 7, 5), 2, 21, None), ((2, 3, 9, 5), 2, 36, None), ((3, 2, 9, 7), 3, 84, None), ((3, 2, 10, 8), 3, 40, None),
    ((2, 2, 7, 5), 3, 35, None), ((2, 3, 9, 5), 3, 20, None), ((3, 2, 9, 7), 4, 20, None), ((2, 2, 7, 5), 2, 21, "twice"), ((2, 2, 7, 5), 2, 21, "wide"),
)
WORDS = {None: "", "twice": ", one mask used twice", "wide": ", one output too many"}

if __name__ == "__main__":
    good = True
    with Pool(4) as pool:
        for shape, size, most, fault in CASES:
            sets = list(itertools.combinations(range(1, shape[2] + 1), size))
            random.Random(0).shuffle(sets)
            found = sum(pool.starmap(second_run, [(*shape, fault, set(C), n) for n, C in enumerate(sets[:most])]))
            control = size > shape[0] or fault is not None
            good &= found == (0 if control else most)
            print("f = %d, %d slots, %d parties, %d holders; " % shape + f"{'control, ' * control}sets of {size}{WORDS[fault]}: a second run for {found} of {most} sets tried, of {len(sets)}", flush=True)
    sys.exit(not good)
