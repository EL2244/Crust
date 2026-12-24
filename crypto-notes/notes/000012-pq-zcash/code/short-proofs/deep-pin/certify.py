# Check of every deep-pin parameter set in sizes.out: exact binomials (logs in double precision), full sums over (s,u).
# Each line gives the mode, log2 of the budget, the target in bits, nu, whether the set passes, s0, and named figures.
# Round errors, as -log2 after grinding: uniform, powers, one (the pin round, for three choices of phi),
# gamma (projection), zeta (fold round, if there is one), query (last round), alg (the worst other round).
# A set passes if all of these but 'one' reach the target plus half a bit, and its grinding fits the budget.
import ast, numpy as np
from math import comb, log2, ceil, log


def ls(x):
    x = np.asarray(x, float)
    m = x.max()
    return m + log2(np.exp2(x - m).sum())


def chk(p, Bw, lam, fold=True):
    n = 2 ** p['h']
    L, eta, D, D2, k1, k2, r, t, t0, a, q, w = [p[x] for x in 'L eta D D2 k1 k2 r t t0 a q w'.split()]
    k = k1 * k2
    d = k - 1
    assert (
        t0 <= t
        and d + t0 <= a
        and 2 * a <= n <= 2**L
        and k1 % D == 0
        and q <= d
        and r * k * L >= 2**w
        and min(D, D2) >= 2
    )
    C = []
    c = 1
    F = []
    f = 1
    for m in range(a + 1):
        C.append(log2(c))
        c = c * (n - m) // (m + 1)
        F.append(log2(f))
        f *= m + 1
    C = np.array(C)
    F = np.array(F)
    B = lambda x, y: F[x] - F[y] - F[x - y]
    m0 = -(lam + 2)
    al = -(lam + 6)
    ex = n / 2.0 ** (eta * L) / log(2)
    T = []
    s0 = 0
    for s in range(t0):
        u = np.arange(t0 - s)
        mu = -eta * L * (s + u) + u * p['h'] - F[u] + ex
        N = (s + 1) * L - log2(2**L - 1) + C[k + s] - B(a - u, k + s)
        j = min(len(u), max(0, a - k - 2 * s + 1))
        if j:
            N[:j] = np.minimum(N[:j], C[k + 2 * s] - B(a - u[:j], k + 2 * s))
        T.append(ls(N + np.minimum(0, mu - m0)))
        if mu.max() > m0:
            s0 = s
    S = ls(T)
    sp = C[2] - al + ls(C[d : d + t0] + (2 - eta) * L * np.arange(t0))
    pin = lambda pc, ef: ls([1 - t * L / 2, 2 * S + log2(pc) - t * L, sp + log2(ef) - t * L])
    eg = ls([C[d] + C[t0] - B(a, d) - eta * L * t0, al, m0 + log2(1.62), ex - eta * L * D2])
    assert s0 < D
    be = -(lam + 3)
    cl = ls([1 + 5 * log2(a) - 2 * be + 2 * (C[k] - B(a, k)), log2(a) + 2 * p['h'] - be + C[k + t0 - 2]])
    # The last round's grinding is what the target needs, rounded up to 0.01 bit. It is checked against the budget
    # below.
    raw = sum(log2(n / (a - 1 - i)) for i in range(q))
    gq = ceil(100 * (lam + 0.5 - raw)) / 100
    assert abs(gq - p['gq']) < 0.011
    o = dict(
        uniform=-pin(k + 2 * t0 - 2, 1),
        powers=-pin(k + 2 * t0 - 3 + r - 1, r - 1),
        one=-pin(r * (k + 2 * t0 - 2), r * (k + 2 * t0 - 2)),
        gamma=-eg,
        zeta=D2 * L + p['gz'] - log2(2 * k1 - 2 + s0),
        query=gq + raw,
        closed_extra_B=(ceil((cl + lam + 0.5) / L) - t) * L / 8,
        pin_per_k=t * L / k,
        twice_list_per_k=2 * (C[k] - B(a, k)) / k,
        split_slack=t * L - sp - lam,
        junk_per_k=(C[a] - (a - k) * L) / k,
        xof=((r + 1) * t + eta * (t + D2 * k2)) * L / 2**w,
    )
    if not fold:
        del o['zeta']
    kap = D * L
    fs = []
    x = kap
    for f in range(2, kap + 1):
        while x % f == 0:
            fs.append(f)
            x //= f
    er = [log2(w) - kap] + [1 - kap] * w + [-kap] * (1 + len(fs))
    g = [max(0, ceil(lam + 0.5 + e)) for e in er]
    assert max(g) == p['galg']
    sg = 256 if lam == 128 else 384
    R = w + len(fs) + 6
    s = d
    c = C[d]
    while c - eta * L * (s - d) >= 0:
        s += 1
        c += log2((n - s + 1) / s)
    s -= 1
    el = C[a] - (a - k) * L + (n - a) * log2(1 - 2.0**-L)
    spn = sp + log2(r - 1) + lam + 0.5
    o.update(
        alg=min(y - e for y, e in zip(g, er)),
        galg=max(g),
        grind_mean=log2(sum(2.0**y for y in g) + 2.0 ** p['gz'] + 2.0 ** p['gq']),
        raw_last=raw,
        R=R,
        pos_minus_sigma=q * p['h'] - sg,
        fs_input_B=R * (sg / 8 + 6),
        astar=s,
        gap_first_moment=sum(log2((a - 1 - i) / (s - i)) for i in range(q)),
        gap_k=sum(log2((a - 1 - i) / (k - i)) for i in range(q)),
        pin_over_list=t * L / el,
        list_per_k=el / k,
        split_share=spn / (t * L),
        split_gain_B=(t * L - spn) / 8,
        split_gain_pc=100 * (t * L - spn) / 8 / p['tot'],
        excess=t * L - 2 * (C[k] - B(a, k)),
        t_over_k=t / k,
    )
    fits = 4.61 * (sum(2.0**y for y in g) + 2.0 ** p['gz'] + 2.0**gq) <= 2 ** (Bw - 1)
    ok = fits and min(o[x] for x in ('uniform', 'powers', 'gamma', 'zeta', 'query', 'alg') if x in o) >= lam + 0.5
    return ok, s0, {x: round(float(y), 2) for x, y in o.items()}


if __name__ == '__main__':
    for l in sorted(open('sizes.out')):
        m, B, lam, p = l.split(' ', 3)
        p = ast.literal_eval(p)
        if m in ('dp', 'dps', 'nf'):
            print(m, B, lam, p['w'], *chk(p, int(B), int(lam), m != 'nf'), flush=True)
