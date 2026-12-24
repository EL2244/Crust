#!/usr/bin/env python3
# Run from code/: python3 calc/security/adaptive-tools.py
"""Exact checks of the small lemmas on adaptive corruption (no sampling: all laws are enumerated)."""
import hashlib, itertools, math, sys
from fractions import Fraction as Fr
from collections import defaultdict

def prf(seed, hist, mod):
    return int.from_bytes(hashlib.sha256(repr((seed, hist)).encode()).digest()[:8], 'big') % mod

# ---------- Lemma Z and Corollary Z1 ----------
# The environment is a deterministic function of a seed and of all that it has seen.
def act(seed, N, L, G, hist, corrupt, sent, steps):
    if len(hist) >= steps: return None
    honest = [i for i in range(N) if i not in corrupt]
    opts = [('send', i, l) for i in honest for l in range(L) if (i, l) not in sent]
    if len(honest) > 1: opts += [('fall', i, 0) for i in honest]
    if not opts: return None
    k, i, l = opts[prf(seed, ('a', hist), len(opts))]
    return (k, i, l, prf(seed, ('v', hist), G))

def pad_law(seed, N, L, G, steps, h=None, delta=None):
    pairs = [(i, j) for i in range(N) for j in range(i + 1, N)]
    law = defaultdict(Fr); tot = G ** (len(pairs) * L)
    for vals in itertools.product(range(G), repeat=len(pairs) * L):
        r = {}
        for n, (l, (i, j)) in enumerate(itertools.product(range(L), pairs)):
            r[l, i, j] = vals[n]; r[l, j, i] = -vals[n] % G
        hist, corrupt, sent = (), frozenset(), {}
        while True:
            a = act(seed, N, L, G, hist, corrupt, sent, steps)
            if a is None: break
            k, i, l, v = a
            if k == 'send':
                d = delta[l] if (h == i) else 0
                m = (v + d + sum(r[l, i, j] for j in range(N) if j != i)) % G
                sent[i, l] = v; hist += ((k, i, l, v, m),)
            else:
                hist += ((k, i, tuple(r[l, i, j] for l in range(L) for j in range(N) if j != i and j not in corrupt)),)
                corrupt |= {i}
        law[hist] += Fr(1, tot)
    return law

def sim_law(seed, N, L, G, steps, delta=None, fault=None):
    """The simulator of Lemma Z. It reads v only through sums at a closure and at a fall."""
    law = defaultdict(Fr); delta = delta or [0] * L
    def rec(hist, corrupt, sent, msg, shown, w):
        a = act(seed, N, L, G, hist, corrupt, sent, steps)
        if a is None: law[hist] += w; return
        k, i, l, v = a
        H = [j for j in range(N) if j not in corrupt]
        sh = lambda l, j: sum(shown.get((l, j, c), 0) for c in corrupt)
        if k == 'send':
            s2 = dict(sent); s2[i, l] = v
            if all((j, l) in s2 for j in H):
                sigma = sum(s2[j, l] for j in H) + delta[l]
                ms = [(sigma - sum(msg[j, l] for j in H if j != i) + sum(sh(l, j) for j in H)) % G]
            else: ms = range(G)
            for m in ms:
                m2 = dict(msg); m2[i, l] = m
                rec(hist + ((k, i, l, v, m),), corrupt, s2, m2, shown, w / len(ms))
        else:
            Hp = [j for j in H if j != i]; per = []
            for l in range(L):
                if (i, l) in sent: target = (msg[i, l] - sent[i, l] - sh(l, i)) % G
                elif all((j, l) in sent for j in Hp) and fault != 'no-closure-by-fall':
                    sigma = sum(sent[j, l] for j in Hp) + delta[l]
                    target = (sigma - sum(msg[j, l] - sh(l, j) for j in Hp)) % G
                else: target = None
                if fault == 'no-explanation' and (i, l) in sent: target = None
                per.append([e for e in itertools.product(range(G), repeat=len(Hp)) if target is None or sum(e) % G == target])
            n = math.prod(len(p) for p in per)
            for choice in itertools.product(*per):
                s3 = dict(shown)
                for l, e in enumerate(choice):
                    for j, x in zip(Hp, e): s3[l, i, j] = x; s3[l, j, i] = -x % G
                rec(hist + ((k, i, tuple(x for e in choice for x in e)),), corrupt | {i}, sent, msg, s3, w / n)
    rec((), frozenset(), {}, {}, {}, Fr(1))
    return law

def tv(a, b, keep=lambda v: True):
    return sum(abs(a.get(k, 0) - b.get(k, 0)) for k in set(a) | set(b) if keep(k)) / 2

def check_Z():
    cases = [(3, 1, 3, 6), (3, 2, 2, 8), (4, 1, 2, 7), (3, 2, 3, 7)]
    out = {'Z': 0, 'Z1': 0, 'no-closure-by-fall': 0, 'no-explanation': 0, 'Z1-when-h-falls': 0}; runs = 0
    for N, L, G, steps in cases:
        for seed in range(40 if G ** (L * N * (N - 1) // 2) < 200 else 12):
            runs += 1; real = pad_law(seed, N, L, G, steps)
            out['Z'] = max(out['Z'], tv(real, sim_law(seed, N, L, G, steps)))
            for f in ('no-closure-by-fall', 'no-explanation'):
                out[f] = max(out[f], tv(real, sim_law(seed, N, L, G, steps, fault=f)))
            delta = [1 + (seed + l) % (G - 1) for l in range(L)]; obl = sim_law(seed, N, L, G, steps, delta=delta)
            for h in range(N):
                hl = pad_law(seed, N, L, G, steps, h=h, delta=delta)
                alive = lambda v: not any(e[0] == 'fall' and e[1] == h for e in v)
                out['Z1'] = max(out['Z1'], tv(hl, obl, alive))
                out['Z1-when-h-falls'] = max(out['Z1-when-h-falls'], tv(hl, obl))
    print('Lemma Z:', runs, 'environments; largest distance', out['Z'], '(want 0); Z1', out['Z1'], '(want 0)')
    print('  controls (want > 0):', {k: str(out[k]) for k in ('no-closure-by-fall', 'no-explanation', 'Z1-when-h-falls')})
    return out['Z'] == 0 and out['Z1'] == 0 and all(out[k] > 0 for k in ('no-closure-by-fall', 'no-explanation', 'Z1-when-h-falls'))

# ---------- Lemma W1 ----------
def dg(s, c, lo, hi):
    w = {x: math.exp(-(x - c) ** 2 / (2 * s * s)) for x in range(lo, hi)}; t = sum(w.values()); return {x: v / t for x, v in w.items()}
def check_W():
    ok = True
    for sa, sb in ((3.0, 0.5), (5.0, 0.8), (2.0, 0.35), (13.0, 1.0)):
        s = math.hypot(sa, sb); ss = sa * sb / s; eps = 2 * sum(math.exp(-2 * math.pi ** 2 * ss ** 2 * k * k) for k in range(1, 50)); F = (1 + eps) / (1 - eps); worst = 1
        for c in (0, .17, .5, .83):
            for d in (0, .31, .5):
                R = int(30 * s) + 2; b = dg(sb, c, -R, R); g = dg(sa, d, -R, R); y = dg(s, c + d, -R, R)
                for x in range(-int(8 * s), int(8 * s)):
                    p = sum(b[u] * g.get(x - u, 0) for u in range(-int(40 * sb) - 2 - int(8*s), int(40 * sb) + 3 + int(8*s)) if u in b); worst = max(worst, p / y[x], y[x] / p)
        tight = (1 + eps / 4) / (1 - eps / 4)
        print(f'Lemma W1: sigma_a {sa} sigma_b {sb}: worst ratio - 1 = {worst-1:.3e}, bound {F-1:.3e}, a quarter of eps (control, must fail) {tight-1:.3e}')
        ok &= worst <= F * (1 + 1e-9) and (worst > tight or eps < 1e-9)
    e = 2 * math.exp(-2 * math.pi ** 2 * 1.8 ** 2); print('  sigma_* = 1.8: log2 eps', round(math.log2(e), 2), '; log2 of the exponent at 2^60 x 2816 x 128:', round(math.log2(2 * e) + 60 + math.log2(2816 * 128), 2))
    return ok

# ---------- Lemma G, part 4, and Table 1 ----------
def check_G():
    ok = True
    for N in range(2, 7):
        for T in range(2, N + 1):
            f = T - 1; kappa = 2; j0 = max(0, min(f, N - kappa)); used = set(); fail_with_f_sets = False
            for c in range(f + 1):
                for C in itertools.combinations(range(N), c):
                    rest = [i for i in range(N) if i not in C]
                    for B in list(itertools.combinations(rest, 1)) + list(itertools.combinations(rest, 2)):
                        free = [i for i in rest if i not in B]
                        Cs = set(C) | set(free[:max(0, j0 - c)])
                        ok &= len(Cs) == max(c, j0) and not Cs & set(B); used.add(len(Cs))
                        if c + len(free) < f: fail_with_f_sets = True
            ok &= used <= set(range(j0, f + 1)) and fail_with_f_sets == (N == T)
    print('Lemma G(4): padding exists in all cases up to N = 6, and sets of size T - 1 alone fail exactly at N = T:', ok)
    for T, N in ((2, 3), (3, 5), (7, 10), (17, 25), (67, 100)):
        f = (T - 1) // 2; l = lambda x: f'{math.log2(x):.1f}'
        print(f'| {T} of {N} | {l(math.comb(N, T-1))} | {l(sum(math.comb(N, j) for j in range(T)))} | {f} | {l(math.comb(N, f))} | {l(N)} |')
    return ok

if __name__ == '__main__':
    r = [check_G(), check_W(), check_Z()]; print('PASS' if all(r) else 'FAIL'); sys.exit(0 if all(r) else 1)
