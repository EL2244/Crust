#!/usr/bin/env python3
# python3 calc/seeds/vote_norms.py
# Constants of the self-contained vote: Shamir sharing on m-th roots of unity, challenge sets,
# and the share of ternary keys that pass the redraw test.  A few minutes.
"""
slack: the least power of two xi with xi * lambda_i in Z[zeta_m] for every quorum of the point set U.
lam_f, lam_q: log2 of the sum of the f (or all T) largest canonical 2-norms of xi * lambda_i (this bounds the coefficient 1-norm).
G: log2 of the largest geometric mean over embeddings of the 2-norm on f + 1 points of the polynomial that vanishes on the other T - 1.
L0: log2 of the largest embedding of the 2-norm over honest points of the polynomial that vanishes on the f corrupt points alone."""
import sys, os
sys.dont_write_bytecode = True
sys.path = [p for p in sys.path if os.path.abspath(p or ".") != os.path.dirname(os.path.abspath(__file__))]  # numbers.py beside this file would hide the standard module
import numpy as np, itertools, random, sys
from math import log, log2, sqrt, pi, lgamma
def tables(m, U):
    emb = range(1, m, 2); d = np.arange(m)[:, None] - np.arange(m)[None, :]
    L = np.array([np.log2(np.where(d == 0, 1, np.abs(2*np.sin(pi*a*d/m)))) for a in emb])
    rem = [u for u in range(m) if u not in U]
    return L[:, U][:, :, U], L[:, U][:, :, rem].sum(axis=2)
def slack(m, U):
    T = len(U) - (len(U)-1)//3; v = lambda x: x & -x            # valuation of zeta^i - zeta^j at (1 - zeta)
    worst = max(sum(sorted((v((i-j) % m) for j in U if j != i), reverse=True)[:T-1]) for i in U)
    return -(-worst // (m//2))                                   # log2 of the slack
def lam_bound(m, U):
    N = len(U); f = (N-1)//3; T = N-f; L, base = tables(m, U)
    L = L + np.where(np.eye(N) == 1, -1e9, 0); top = -np.sort(-L, axis=2)[:, :, :f].sum(axis=2)
    r = np.sort(np.sqrt((4.0**(base+top)).sum(axis=0)))[::-1]; cut = log2(m) - slack(m, U)
    l0 = (0.5*np.log2(np.sort(4.0**top, axis=1)[:, f:].sum(axis=1))).max()
    return log2(r[:f].sum()) - cut, log2(r[:T].sum()) - cut, l0
def exact(m, U):
    N = len(U); f = (N-1)//3; L, base = tables(m, U); out = []
    for size in (f, f+1):
        best = -1; it = itertools.combinations(range(N), size)
        while len(ch := np.array(list(itertools.islice(it, 20000)))):
            ind = np.zeros((len(ch), N)); np.put_along_axis(ind, ch, 1, axis=1); s = np.einsum('kij,cj->cki', L, ind)
            if size == f: n = np.sort(np.sqrt((4.0**(base+s)).sum(axis=1))*(1-ind), axis=1); best = max(best, np.log2(n[:, -f:].sum(axis=1)).max())
            else: best = max(best, (0.5*np.log2(((4.0**(log2(m)-base-s))*ind[:, None, :]).sum(axis=2))).mean(axis=1).max())
        out.append(best)
    return out[0] - log2(m) + slack(m, U), out[1]
def g_bound(m, c, points):
    """Cauchy-Schwarz over embeddings with the largest shift correlations; valid for any set of c roots."""
    best = 1e9; phi = m//2; l1 = np.log(np.abs(2*np.sin(pi*np.arange(1, m)/m)))
    for g in np.linspace(-6, 4, 41):
        l = np.concatenate(([g], l1)); lt = l - l.mean(); F = np.fft.fft(lt)
        tot = sum(np.fft.ifft(np.conj(F)*np.fft.fft(lt[(r*np.arange(m)) % m])).real.max() for r in range(1, m, 2))
        best = min(best, sqrt(c*(1-c/m))*sqrt(phi*tot) + c*phi*(log(m)+g)/m)
    return (0.5*log(points) + best/phi)/log(2)
# Unused roots, chosen by search.  At 100 they are unions of cosets (the product over a coset of (alpha - zeta^u) is alpha^k - zeta^(k u),
# of size at most 2); at 25 and 37 the sets also hold roots outside cosets (13, 21, 29 at 25; 4, 20, 52 at 37).  The bounds are computed on the sets as they are.
coset = lambda m, step, r: list(range(r, m, step))
UNUSED = {25: (32, [4, 12, 20, 28, 13, 21, 29]), 37: (64, coset(64, 4, 1) + coset(64, 8, 6) + [4, 20, 52]), 64: (64, []),
          100: (128, coset(128, 8, 0) + coset(128, 16, 14) + coset(128, 32, 9))}
def ball(d, bits):
    """The least t with at least 2^bits integer vectors of squared norm at most t, and the table that samples them uniformly."""
    tmax = 700 if d > 32 else 720; cnt = [[1]*(tmax+1)]                              # cnt[i][t]: vectors of length i and squared norm at most t
    for i in range(d): cnt.append([sum((2 if k else 1)*cnt[-1][t-k*k] for k in range(int(sqrt(t))+1)) for t in range(tmax+1)])
    return next(t for t in range(tmax+1) if cnt[d][t] >= 2**bits), cnt
def sample_ball(d, t, cnt, rnd):
    x = rnd.randrange(cnt[d][t]); c = []
    for i in range(d, 0, -1):
        for k in sorted(range(-int(sqrt(t)), int(sqrt(t))+1), key=abs):
            if x < cnt[i-1][t-k*k]: c.append(k); t -= k*k; break
            x -= cnt[i-1][t-k*k]
    return c
def opnorm(c): d = c.shape[1]; return np.abs(np.fft.fft(c*np.exp(1j*pi*np.arange(d)/d), axis=1)).max(axis=1)
W64 = np.exp(1j*pi*np.arange(64)/64)
def flat_S(u):
    """S_k = sum over the R_64 components u of |sigma_k(u)|^2, for the 64 embeddings; u: (trials, components, 64)."""
    return (np.abs(np.fft.fft(u*W64, axis=-1))**2).sum(axis=1)
def negacyclic(a, b):
    c = np.convolve(a, b); return c[:64] - np.append(c[64:], 0)
def flat_rates(ranks, consts, trials=20000, seed=7):
    """Share of ternary keys of each rank n with max_k S_k <= (2/3) n (1 + C/sqrt(n/64)), for each constant C."""
    rng = np.random.default_rng(seed); out = {}
    for n in ranks:
        m = np.concatenate([flat_S(rng.integers(-1, 2, (500, n//64, 64)).astype(np.float64)).max(axis=1) for _ in range(trials//500)])
        out[n] = [float((m <= 2/3*n*(1 + C/np.sqrt(n/64))).mean()) for C in consts]
    return out
def fixed(n, trials=40000):
    rng = np.random.default_rng(1); base = np.repeat(np.arange(len(n)), n)
    return rng.permuted(np.tile(base, (trials, 1)), axis=1)*rng.choice([-1, 1], (trials, sum(n)))
if __name__ == "__main__":
    U = list(range(16)); e = exact(16, U); b = lam_bound(16, U)
    assert e[0] <= b[0] and e[1] <= g_bound(16, 10, 6)           # control: bounds lie above exhaustive maxima
    assert 14.5 < np.quantile(opnorm(fixed([23, 31, 10])), 1/6) < 15.5      # control: LaBRADOR's set, one in six below 15
    for d, bits in ((64, 132), (64, 196), (128, 132), (128, 196)):
        t, cnt = ball(d, bits); rnd = random.Random(1); c = np.array([sample_ball(d, t, cnt, rnd) for _ in range(4000)])
        o = np.quantile(opnorm(c), 1/8); l1 = np.quantile(np.abs(c).sum(axis=1), 0.9); keep = ((opnorm(c) <= o) & (np.abs(c).sum(axis=1) <= l1)).mean()
        print("challenges d=%d: |c|_2^2 <= %d, |c|_1 <= %d, operator norm <= %.1f, log2 of the count %.1f" % (d, t, l1, o, log2(cnt[d][t]*keep)), flush=True)
        if d == 64:                                              # the filters that vote_costs.py uses, rounded up
            o2, l2 = {132: (14.5, 52), 196: (29.0, 110)}[bits]; c = np.array([sample_ball(d, t, cnt, rnd) for _ in range(40000)])
            keep = ((opnorm(c) <= o2) & (np.abs(c).sum(axis=1) <= l2)).mean(); print("  with operator norm <= %.1f and |c|_1 <= %d: log2 of the count %.2f" % (o2, l2, log2(cnt[d][t]*keep)), flush=True)
            assert log2(cnt[d][t]*keep) >= bits - 3 + 0.05          # at least 2^(lambda + 1) challenges
    # the redraw test: |c u|_2^2 = (1/64) sum_k |sigma_k(c)|^2 S_k, checked against direct products
    rng = np.random.default_rng(3)
    for _ in range(20):
        c = rng.integers(-2, 3, 64); u = rng.integers(-1, 2, (5, 64))
        lhs = sum((negacyclic(c, x)**2).sum() for x in u); rhs = (np.abs(np.fft.fft(c*W64))**2*flat_S(u[None])[0]).sum()/64
        assert abs(lhs - rhs) < 1e-6*lhs
    rates = flat_rates((4096, 4352, 4608, 5120, 5632, 6144, 6656, 7168, 7424, 7680, 8192), (3.3, 3.75, 4.0))
    print("redraw test: rank, and the share of ternary keys that pass at C = 3.3, 3.75, 4.0")
    for n, r in rates.items(): print("  ", n, " ".join("%.4f" % x for x in r), flush=True)
    assert all(r[2] >= 0.99 for r in rates.values())             # C = 4.0, the constant used: at least 99 % pass
    assert not all(r[0] >= 0.99 for r in rates.values())         # control: C = 3.3 is seen to fail
    for N, (m, rem) in UNUSED.items():
        f = (N-1)//3; U = [u for u in range(m) if u not in rem]; assert len(U) == N
        print(N, m, "slack 2^%d" % slack(m, U), "bounds: lam_f %.2f lam_q %.2f L0 %.2f G %.2f" % (*lam_bound(m, U), g_bound(m, N-f-1, f+1)), flush=True)
        if N == 25: print("  exhaustive: lam_f %.2f G %.2f" % exact(m, U), flush=True)
