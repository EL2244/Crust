"""Small cases for proofs/tables-large-keys-adaptive.md: marked dealers in key generation with no link.

Run:  python3 large_keys_adaptive.py        (under a minute)
"""
import random
import sys
from fractions import Fraction as Fr
from itertools import combinations, product
from math import log2

import numpy as np

from large_adaptive_exact import NEVER, NV, P, Engine, check, bad, echelon, solve_kernel


def chosen(s, values, equal):
    """A row of chosen columns, one step each: the word has the chosen slots and meets the streams of f other parties."""
    draft, corr = np.zeros((s.M, NV), np.int64), np.zeros((s.M, NV), np.int64)
    for p, v in values.items():
        others = [j for j in range(s.M) if j != p]
        st = {j: s.var(p, j) for j in others}
        word = s.through(2, others[:s.f]).T @ np.r_[[v[0], v[0 if equal else 1]], [st[j] for j in others[:s.f]]] % P
        for j in others:
            draft[j] += st[j]
            corr[j] += st[j] - word[j]
            s.view.append((st[j] - word[j]) % P)
        draft[p] += word[p]
    return draft % P, corr % P


def run(M, f, seed, fall, mark, move_m=True, shown=None, inert=False):
    """s on equal slots, masks r and m in two copies, lists e, v, v' and t. mark: the dealer whose second copies are free, or None.
    shown: a fallen dealer whose second copies join the view. inert: the mark shifts nothing."""
    rnd = random.Random(seed)
    s = Engine(M, f, seed, fall, None, {"off " + n: [rnd.randrange(1, P) for _ in range(M)] for n in ("r", "r2", "m", "m2", "k0", "k1") if max(fall.values()) < 8})
    dealers, J = range(f + 1), s.honest(NEVER - 1)
    r, m = {p: [s.var(p), s.var(p)] for p in dealers}, {p: [s.var(p)] for p in dealers}
    r2, m2 = dict(r), dict(m)
    free = [s.var() for _ in range(2)]
    if mark is not None and not inert:
        r2[mark], m2[mark] = [r[mark][0], (r[mark][1] + free[0]) % P], [(m[mark][0] + free[1] * move_m) % P]
    if shown is not None:
        s.view += r2[shown] + m2[shown]
    eq, eq2, pk = s.draw("equal"), s.draw("equal"), s.draw("packed")
    a, b = (s.hand(n, eq[i][0][0], eq[i][1][0]) for i, n in enumerate("ab"))
    R, R2, Mk, M2 = (s.hand(n, *chosen(s, v, e)) for n, v, e in (("r", r, 0), ("r2", r2, 0), ("m", m, 1), ("m2", m2, 1)))
    sel = [s.through(2, [])[i][:, None] for i in (0, 1)]      # selectors: 1 in one slot and 0 in the other, of degree one
    y1 = s.hand("y1", pk[0][0][0], pk[0][1][0], tested=False)
    s.elements((y1 + sum(rnd.randrange(P) * x for x in s.tested)) % P, 2)
    s.tested = []
    val = lambda x, t: s.slots(x, J, s.d)[t]
    e = [(val(x, 0) + val(R, t)) % P for t, x in enumerate((a, b))]
    s.view += e      # list 1, by its values; its points follow
    kept = []
    for t in (0, 1):      # the second batch keeps e - r2 by values
        d, c = eq2[t]
        x = s.padded((s.L[t][:, None] * (e[t] - R2) - s.L[0][:, None] * d[0]) % P, 4)
        kept.append(s.hand("k%d" % t, d[0], c[0], [(x + s.L[0] @ c[0]) % P] * 2))
    y2 = s.hand("y2", pk[1][0][0], pk[1][1][0], tested=False)
    s.elements((y2 + sum(rnd.randrange(P) * x for x in s.tested)) % P, 5)
    c1, c2 = rnd.randrange(1, P), rnd.randrange(1, P)
    v, v2, t = (c1 * a + c2 * b + Mk) % P, (c1 * kept[0] + c2 * kept[1] + M2) % P, (3 * kept[0] + kept[1]) % P
    for x, rd in ((v, 6), (v2, 6), (t, 7)):
        s.elements(x, rd)
    key = [s.var(), s.var()]
    if mark is None:
        key, ties = [val(a, 0), val(b, 0)], []
    else:
        ties = [(val(t, 0) - 3 * key[0] - key[1]) % P] + [(val(v, 0) - val(v2, 0)) % P] * move_m
    A = np.array(s.view + key)[:, :s.n]
    if ties:      # the moves fix the free values
        T, piv = echelon(np.roll(np.array(ties)[:, :s.n], -1, 1), P)
        x0 = np.zeros(s.n - 1, np.int64)
        x0[piv] = -T[:, -1] % P
        A = np.c_[(A[:, 0] + A[:, 1:] @ x0) % P, A[:, 1:] @ np.array(solve_kernel(T[:, :-1], P)).T % P]
    B, piv = echelon(A[:, 1:].T, P)
    return B.tobytes(), ((A[:, 0] - A[:, 0][piv] @ B) % P).tobytes()


print("1. A planted t, with the shifts in the second copies of one dealer")
cases = [(M, f, i, dict(zip(v, (r,) * f))) for M, f in ((5, 1), (7, 2)) for i, v in enumerate(combinations(range(M), f)) for r in (1, 3, 8)]
stand = lambda c: next(p for p in range(c[1] + 1) if p not in c[3])
clean = lambda c, *a, **k: run(*c, *a, **k)
n = sum(clean(c, None) == clean(c, stand(c)) for c in cases)
check("view and key have one distribution in %d of %d cases, with falls before, between and after the batches, and false points at parties that fall early" % (n, len(cases)), n == len(cases))
hit = [c for c in cases if any(p <= c[1] for p in c[3])]
n, idle = (sum(clean(c, None, shown=min(c[3])) == clean(c, min(c[3]), shown=min(c[3]), inert=x) for c in hit) for x in (False, True))
check("control, the marked dealer falls with no swap: equal in %d of %d, and in %d with a mark that shifts nothing" % (n, len(hit), idle), n == 0 and idle == len(hit))
n = sum(clean(c, None) == clean(c, stand(c), False) for c in cases)
check("control, the second copy of m does not move: equal in %d of %d" % (n, len(cases)), n == 0)

print("2. Marks and swaps on integers: three dealers, two falls, masks under 4, a key in {0, 1}")


def masses(pick, planted, swap=True):
    """Masses of (e, shown masks, key). pick(view) names the next dealer to fall."""
    out = {}
    for key, dummy, a, *r in product(range(2), range(2), range(5), range(4), range(4), range(4)):
        r, mark, w = list(r), 0, Fr(1, 2 * 2 * 5 * 64)
        if planted:
            r[0] = a - dummy
        view = (sum(r) + (dummy if planted else key),)
        for _ in range(2):
            p = pick(view)
            if planted and swap and p == mark:
                mark = next(j for j in range(3) if j != p and j not in view[1::2])
                r[p], r[mark] = r[mark], r[p]
            view += (p, r[p])
        out[view, key] = out.get((view, key), 0) + w
    return out


worst = [0, 0]
for seed in range(40):
    pick = lambda view: random.Random(hash((seed, view))).choice([j for j in range(3) if j not in view[1::2]])
    real = masses(pick, False)
    for i, swap in enumerate((True, False)):
        sim = masses(pick, True, swap)
        worst[i] = max(worst[i], max(x / sim[k] if k in sim else 99 for k, x in real.items()))
check("the real mass is at most %s times the planted one over 40 strategies, and the bound is 5/4; control, with no swap %s" % tuple(worst), worst[0] == Fr(5, 4) and worst[1] > Fr(5, 4))
print("3. Terms: the factor (1 + 2^-13) / 0.99 is %.4f bit; the tie adds 2^%.1f at 2^128 calls" % (log2((1 + 2 ** -13) / 0.99), 128 + 12 * (1 - log2(8380417))))
sys.exit(1 if bad else 0)
