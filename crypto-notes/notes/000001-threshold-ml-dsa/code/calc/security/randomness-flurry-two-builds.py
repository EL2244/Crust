"""Two builds of Flurry that expand one hash to different challenges, with nobody corrupt (security/randomness-local.md, section on Flurry, case B), on the parties of _flurry_rules.py.

Run: python3 randomness-flurry-two-builds.py   (under a minute)

The makers in B run a build that flips the sign of the first entry of c. Masks read the hash behind c, so they cancel, and the sum of the responses of a set S holds twice the weighted shares of its members in B.
The coordinator adds such sums with small integer factors, so that all coefficients of the sharing but the one at 0 cancel. What is left is short noise plus (p/d) s1, which shows s1 modulo d.
Which d can be reached depends on the places of the two builds, which the coordinator does not choose. The script counts this over all splits, and plays one of the best.
Sizes and budgets are those of the specification. Pair keys are drawn in place of the pairing.
"""
from itertools import combinations
from math import ceil

from _flurry_plays import *

T, MOST = 3, 60  # sums that need more than MOST sessions are left out
SIGMA = 12.8 * sum(x * x for x in row_of(bytes(10)).uy1) ** .5 * T ** .5  # the deviation of three nonces
def flipped(ctilde): c = R.SampleInBall(ctilde); c[np.flatnonzero(c)[0]] *= -1; return c
def form(S, B): return tuple(2 * sum(weight(S, i) * i ** e for i in S if i in B) for e in range(T))  # on the coefficients of the sharing polynomial


def reach(N, B):
    """The largest d such that integer sums over all sets of T or more give s1 / d, by elimination on the lattice of their forms."""
    forms = {form(S, B) for n in range(T, N + 1) for S in combinations(range(1, N + 1), n)} | {(Fraction(1),) + (Fraction(0),) * (T - 1)}
    scale = lcm(*[x.denominator for v in forms for x in v])
    rows = [[int(x * scale) for x in v[::-1]] for v in forms]
    for col in range(T):
        while len(live := [r for r in rows if r[col]]) > 1:
            p = min(live, key=lambda r: abs(r[col]))
            for r in live:
                if r is not p: n = r[col] // p[col]; r[:] = [x - n * y for x, y in zip(r, p)]
        rows = [r for r in rows if any(r) and (col == T - 1 or not r[col])]
    return Fraction(rows[0][-1], scale).denominator


def cheapest(N, B):
    """For each d the sum over three sets of T that needs the fewest sessions: (sessions for a factor of 1, factors, sets, fraction)."""
    forms, best = {v: S for S in combinations(range(1, N + 1), T) if any((v := form(S, B))[1:])}, {}
    for u, v, w in combinations(forms, 3):
        m = [a[1] * c[2] - a[2] * c[1] for a, c in ((v, w), (w, u), (u, v))]
        if not any(m): continue
        m = [int(x * lcm(*[y.denominator for y in m])) for x in m]
        m = [x // gcd(*m) for x in m]
        f = m[0] * u[0] + m[1] * v[0] + m[2] * w[0]
        each = (SIGMA * 5.5 * 2 * f.denominator / Q) ** 2 * sum(map(abs, m))  # 5.5 deviations of the noise fit between multiples of q / d
        if f.denominator > 1 and each * sum(map(abs, m)) < best.get(f.denominator, (MOST,))[0]: best[f.denominator] = (each * sum(map(abs, m)), each, m, [forms[x] for x in (u, v, w)], f)
    return best


def play(seed, N, B, plan):
    g = Group(Net(seed), T, N)
    k, r, n = g.key(), Residues(), 0
    for i in B: g.host[i].ball = flipped
    def seen(S, times):
        """The mean over sessions of the sum of responses, turned back by the flipped entry."""
        got = []
        while len(got) < times:
            if (s := session(g, k, bytes(S))).whole: a = int(np.flatnonzero(s.ch[3])[0]); got.append(-s.ch[3][a] * X(512 - a if a else 0, s.bare) % Q)
        return got[0] + np.rint(np.mean([centre(x - got[0], Q) for x in got], 0)).astype(np.int64)
    for d in sorted(plan, reverse=True):
        _, each, m, sets, f = plan[d]
        if r.gain(f) > 1:
            times = [ceil(each * abs(x)) for x in m]
            r.add(sum(x * seen(S, t) for x, S, t in zip(m, sets, times) if x), f, np.eye(256, dtype=np.int64)[0])
            n += sum(times)
    return n, r.mod, int(((r.rest - true_key(g, k)) % r.mod == 0).sum())


check("the hosts give the bytes of the vector file", vectors())
for N in (6, 7, 8, 10):
    both_ways = spread(reach, [(N, B) for n in range(3, N // 2 + 1) for B in combinations(range(1, N + 1), n) if 2 * n < N or 1 in B])
    pairs = spread(reach, [(N, B) for B in combinations(range(1, N + 1), 2)])
    check("3 of %d: of %d splits into builds of three or more makers, %d give d = 1, %d give 100 or more, and the largest d is %d; each pair of makers on the other build gives d = %d"
          % (N, len(both_ways), both_ways.count(1), sum(d >= 100 for d in both_ways), max(both_ways), max(pairs)), max(pairs) == 1)
plan = cheapest(10, (1, 2, 3))
for d in sorted(plan): print("3 of 10, d = %d: factors %s on the sets %s give %s s1" % (d, *plan[d][2:]))
runs = [("makers 1, 2, 3 on the other build", (1, 2, 3)), ("control with the same sums: makers 1 and 2 on the other build", (1, 2)), ("control with the same sums: one build", ())]
got = spread(play, [(s, 10, B, plan) for _, B in runs for s in range(2)])
for n, (text, B) in enumerate(runs):
    check("3 of 10, %s: %s" % (text, "; ".join("%d sessions, s1 modulo %d right at %d of 1280" % x for x in got[2 * n:2 * n + 2])), all(x[2] == 1280 if len(B) == 3 else x[2] < 100 for x in got[2 * n:2 * n + 2]))
end()
