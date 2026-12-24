#!/usr/bin/env python3
"""Exact check, on toy sizes, of Lemmas 1 (pads) and 2 (pool) of proofs/adaptive-moulin-unaided.md.

Use: python3 adaptive-moulin-unaided-pool.py   (expected output: adaptive-moulin-unaided-pool.out)

Three parties hold shares xt[i] mod P. Party i pads its share with a zero-share, applies a local map to it and to local noise,
and sends the result mod M under a second zero-share, on a label of the adversary's choice. The sum of the maps is no function of
the sum of the shares. Real(h) puts a secret offset o into the share of party h. Sim never learns h. For each
order of messages and corruptions, and for the party h that the order never corrupts, the distributions of
(o, view) must be equal. An adaptive adversary's view fixes its order, so equality for each order is enough.
The controls must differ: no pad on the share, and no rule for a label that a corruption closes.
The form "offset in the sum" is Lemma 1 alone. Shares have no pad, Real(h) adds o to each value that h sends, and Sim adds o to the sum
when a label closes. With the rounds a and z each party sends twice, by two maps on one share and noise, and a part of the orders runs.
At P = 1 there is no share, and the pool holds the noise alone.
Real: the order of events, and a corruption shows noise and edges. Ideal: the edges of zero-shares are uniform values.
"""
import itertools
from collections import defaultdict
from fractions import Fraction

N = 3
NOISE = [(0, 2), (1, 1)]  # value and weight out of 3


def phi(x, xi, P, label):
    if label == "z":
        return ((2 * x + xi) % P) // 2 if P > 2 else x | xi
    return ((x + xi) % P) % 2 if P > 2 else x & xi if P == 2 else xi


def sgn(i, j):
    return 1 if i < j else -1


def pair(i, j):
    return (i, j) if i < j else (j, i)


def schedules(rounds):
    """All orders that cannot be extended. Shorter orders are marginals of these. rounds lists the labels of each round."""
    out = []

    def rec(seq, sent, bad):
        moves = []
        for i in range(N):
            if i in bad:
                continue
            if sent.count(i) < len(rounds):
                moves += [(("s", i, l), sent + [i], bad) for l in rounds[sent.count(i)]]
            if len(bad) < N - 1:
                moves.append((("c", i), sent, bad | {i}))
        if not moves:
            out.append(tuple(seq))
        for e, s, b in moves:
            rec(seq + [e], s, b)

    rec([], [], frozenset())
    return out


def normalise(law):
    total = sum(law.values())
    return {k: Fraction(v, total) for k, v in law.items()}


def real(P, M, xt, sch, h, padx, late=False):
    pairs = list(itertools.combinations(range(N), 2))
    used = sorted({e[2] for e in sch if e[0] == "s"})
    edges = []  # for each choice of message edges: the pad of each sender, and what each corruption shows
    for em in itertools.product(range(M), repeat=len(pairs) * len(used)):
        E = {(l, p): em[a * len(pairs) + b] for a, l in enumerate(used) for b, p in enumerate(pairs)}
        row, bad = [], set()
        for e in sch:
            i = e[1]
            if e[0] == "s":
                row.append(sum(sgn(i, j) * E[(e[2], pair(i, j))] for j in range(N) if j != i))
            else:
                row.append(tuple(E[(l, pair(i, j))] for l in used for j in range(N) if j != i and j not in bad))
                bad.add(i)
        edges.append(row)
    law = defaultdict(int)
    for o in range(M if late else P):
        for ex in itertools.product(range(P), repeat=len(pairs) if padx else 0):
            X = dict(zip(pairs, ex))
            xp = [(xt[i] + (o if i == h and not late else 0) + (sum(sgn(i, j) * X[pair(i, j)] for j in range(N) if j != i) if padx else 0)) % P for i in range(N)]
            for xis in itertools.product(NOISE, repeat=N):
                w = xis[0][1] * xis[1][1] * xis[2][1]
                fixed, bad = [], set()
                for e in sch:
                    i = e[1]
                    if e[0] == "s":
                        fixed.append(phi(xp[i], xis[i][0], P, e[2]) + (o if i == h and late else 0))
                    else:
                        shown = tuple(X[pair(i, j)] for j in range(N) if j != i and j not in bad) if padx else ()
                        fixed.append((xis[i][0], shown))
                        bad.add(i)
                for row in edges:
                    law[(o, tuple((f + r) % M if isinstance(f, int) else (f, r) for f, r in zip(fixed, row)))] += w
    return normalise(law)


def solutions(mod, coef, target):
    every = itertools.product(range(mod), repeat=len(coef))
    return [v for v in every if target is None or (sum(c * x for c, x in zip(coef, v)) - target) % mod == 0]


def sim(P, M, xt, sch, mode):
    used = sorted({e[2] for e in sch if e[0] == "s"})
    law = defaultdict(int)
    big = (M * P) ** 16  # weights stay integers: each uniform choice divides this number
    late = mode.startswith("offset in the sum")

    def run(t, w, o, elems, hon, res, known, resx, view):
        # elems: elements that are still hidden, the virtual one last. res: for each party and label, the message less the edges shown so far.
        if t == len(sch):
            law[(o, view)] += w
            return
        e = sch[t]
        i = e[1]
        rest = [j for j in hon if j != i]
        if e[0] == "s":
            l = e[2]
            k = known.get((i, l), 0)
            if all((j, l) in res for j in rest):  # rule 2
                ms = [(sum(phi(x, xi, P, l) for x, xi in elems) + late * o - sum(res[j, l] for j in rest) + k) % M]
            else:  # rule 1
                ms = range(M)
            for m in ms:
                run(t + 1, w // len(ms), o, elems, hon, {**res, (i, l): m - k}, known, resx, view + (m,))
            return
        if mode == "no pad on the share" or late:  # the element of i is its own share, and an offset on shares moves to the last honest party
            a = (xt[i], elems[hon.index(i)][1])
            left = [(xt[j], elems[hon.index(j)][1]) for j in rest]
            left[-1] = ((left[-1][0] + (not late) * o) % P, left[-1][1])
            exs = [()]
        else:
            a, left = elems[0], elems[1:]
            exs = solutions(P, [sgn(i, j) for j in rest], a[0] - resx[i])
        opts = []
        for l in used:  # rule 3
            if (i, l) in res:
                opts.append(solutions(M, [sgn(i, j) for j in rest], res[i, l] - phi(*a, P, l)))
            elif all((j, l) in res for j in rest) and not mode.endswith("no closing by corruption"):
                opts.append(solutions(M, [sgn(j, i) for j in rest], sum(res[j, l] for j in rest) - sum(phi(x, xi, P, l) for x, xi in left) - late * o))
            else:
                opts.append(solutions(M, [0] * len(rest), None))
        ways = len(exs)
        for op in opts:
            ways *= len(op)
        for ex in exs:
            rx = dict(resx)
            for j, v in zip(rest, ex):
                rx[j] += sgn(j, i) * v
            for combo in itertools.product(*opts):
                r2, k2 = dict(res), dict(known)
                for l, vs in zip(used, combo):
                    for j, v in zip(rest, vs):
                        if (j, l) in res:
                            r2[j, l] -= sgn(j, i) * v
                        else:
                            k2[(j, l)] = k2.get((j, l), 0) + sgn(j, i) * v
                shown = ((a[1], tuple(ex)), tuple(v for vs in combo for v in vs))
                run(t + 1, w // ways, o, left, rest, r2, k2, rx, view + (shown,))

    for o in range(M if late else P):
        for xis in itertools.product(NOISE, repeat=N):
            w = big * xis[0][1] * xis[1][1] * xis[2][1]
            if late:
                pools = [xt]
            elif mode == "no pad on the share":
                pools = [[xt[0], xt[1], (xt[2] + o) % P]]
            else:
                pools = [[a, b, (sum(xt) + o - a - b) % P] for a in range(P) for b in range(P)]
            for xs in pools:
                run(0, w, o, [(x, xi[0]) for x, xi in zip(xs, xis)], list(range(N)), {}, {}, dict(enumerate(xt)), ())
    return normalise(law)


def distance(a, b):
    return sum(abs(a.get(k, 0) - b.get(k, 0)) for k in set(a) | set(b)) / 2


def main():
    ok = True
    for P, M, rounds, xt, step in [(3, 2, ["a"], [0, 1, 2], 1), (2, 3, ["a"], [1, 0, 1], 1), (2, 2, ["ab"], [1, 0, 1], 1), (1, 3, ["a"], [0, 0, 0], 1),
                                   (2, 2, ["a", "z"], [1, 0, 1], 23), (3, 2, ["a", "z"], [0, 1, 2], 97)]:
        S = schedules(rounds)[::step]
        if rounds == ["ab"]:  # split views alone, and by symmetry the first message takes label a
            S = [s for s in S if [e[2] for e in s if e[0] == "s"][0] == "a" and any(e[0] == "s" and e[2] == "b" for e in s)]
        dist = defaultdict(list)
        for s in S:
            h = next(i for i in range(N) if ("c", i) not in s)
            padded, bare, late = real(P, M, xt, s, h, True), real(P, M, xt, s, h, False), real(P, M, xt, s, h, False, True)
            for mode, true in (("simulator", padded), ("no pad on the share", bare), ("no closing by corruption", padded),
                               ("offset in the sum", late), ("offset in the sum, no closing by corruption", late)):
                if P > 1 or true is not bare:
                    dist[mode].append(distance(sim(P, M, xt, s, mode), true))
        for mode, d in dist.items():
            differ = sum(1 for x in d if x)
            want = (differ == 0) if mode in ("simulator", "offset in the sum") else (differ > 0)
            ok &= want
            print(f"P={P} M={M} rounds {'+'.join(rounds)}, {mode}: {len(S)} orders, {differ} differ, worst distance {max(d)}: {'as due' if want else 'FAIL'}")
    print("pass" if ok else "FAIL")


main()
