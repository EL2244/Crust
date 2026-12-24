#!/usr/bin/env python3
# Library for certify.py, model.py and search.py: reads tower/params/*.txt, lists each layer's rounds, and counts errors, bytes, Keccak calls and work.
from functools import lru_cache
from math import ceil, comb, e as EULER, exp, expm1, floor, gcd, log, log2
import numpy as np

RATE, BLOCK_BITS, BLOCKS, GROUPS, SEED_BYTES = 168, 12928, 1283, 9752, 87   # the base circuit of Section K
UNIT = dict(keccak=42, sha=13, tree=14.6, sha512=33, fly=0.09, clmul=0.11, wire=30)   # nanoseconds of one core, from tower/src/bin/kernels.rs; clmul and wire are assumed
SLACK = log2(16 / 15)


def lse(x):
    x = np.asarray(x, float); m = x.max()
    return m + log2(np.exp2(x - m).sum())


# ---------- files ----------
def ints(x): return [int(y) for y in x.split(',') if y]
def counted(x): return [p for y in x.split('/') for p in [tuple(ints(y.split('x')[0]))] * int(y.split('x')[1])]
def parse(text):
    rows = [dict(f.split('=') for f in l.split()[1:]) for l in text.splitlines() if l.strip() and l[0] != '#']
    for r in rows:
        for k, v in r.items():
            if k in ('frob', 'kfrob', 'sigma', 'gseed'): r[k] = ints(v)
            elif k in ('folds', 'grid'): r[k] = [ints(y) for y in v.split('/')]
            elif k == 'trees': r[k] = [d for y in v.split(',') for d in [int(y.split('x')[0])] * int(y.split('x')[1])]
            elif k == 'sched': r[k] = counted(v)
            elif k == 'levels': r[k] = [tuple(map(int, y.split('/'))) for y in v.split(',')]
            elif k not in ('test', 'draw', 'base', 'mod'): r[k] = float(v) if '.' in v else int(v)
    return rows[0], rows[1:]
def runs(x):
    o = []
    for y in x:
        if o and o[-1][0] == y: o[-1][1] += 1
        else: o.append([y, 1])
    return o
def show(head, row):
    j = lambda x: ','.join(map(str, x))
    def f(k, v):
        if k in ('frob', 'kfrob', 'sigma', 'gseed'): return j(v)
        if k in ('folds', 'grid'): return '/'.join(map(j, v))
        if k == 'trees': return ','.join('%dx%d' % tuple(y) for y in runs(v))
        if k == 'sched': return '/'.join('%sx%d' % (j(y), c) for y, c in runs(v))
        if k == 'levels': return ','.join('%d/%d/%d' % y for y in v)
        return str(v)
    return ' '.join([head] + ['%s=%s' % (k, f(k, v)) for k, v in row.items() if k[0] != '_'])
def dump(tw, layers): return '\n'.join([show('tower', tw)] + [show('layer', l) for l in layers]) + '\n'


# ---------- round errors, as log2 ----------
@lru_cache(None)
def log_fact(m): return np.r_[0, np.cumsum(np.log2(np.arange(1, m + 1, dtype=float)))]
@lru_cache(None)
def log_binoms(n, m, exact):
    "log2 C(n, j) for j <= m; 'exact' takes the logarithms of the integers themselves"
    if not exact: return np.r_[0, np.cumsum(np.log2(n - np.arange(m, dtype=float)))] - log_fact(m)
    c, o = 1, []
    for j in range(m + 1): o.append(log2(c)); c = c * (n - j) // (j + 1)
    return np.array(o)
def eps_poly(n, k, e, s0, L, eta, r, exact=False):
    "Fact 1"
    Q = eta * L; js = range(1, min(r - 1, s0 // e) + 1)
    C = log_binoms(n, k + e + s0 + max([0] + [(j + 1) * e for j in js]), exact); T = [C[k + e + s0] - Q * (s0 + 1), -Q * r * e]
    for j in js:
        w = np.arange(s0 - j * e + 1); T += list(C[k - 1 + (j + 1) * np.minimum(w + 1, e) + w] - Q * (j * e + w))
    return lse(T)
@lru_cache(None)
def pin_sums(n, k, L, eta, a, t0, lmu, full):
    "log2 of the sum over candidates and of the sum over split bases in Theorem 1 of the deep pin, and s0; without 'full', on a coarse grid"
    C, F = log_binoms(n, a, full), log_fact(a); B = lambda x, y: F[x] - F[y] - F[x - y]
    g = np.arange(t0) if full or t0 < 30 else np.unique(np.r_[np.arange(14), np.linspace(14, t0 - 1, 12).astype(int)])
    S, U = np.meshgrid(g, g, indexing='ij'); m = S + U < t0; S, U = S[m], U[m]
    wt = -eta * L * (S + U) + U * log2(n) - F[U] + n / 2. ** (eta * L) / log(2)
    N = L * (S + 1) - log2(2. ** L - 1) + C[k + S] - B(a - U, k + S); ok = a - U >= k + 2 * S; z = np.where(ok, k + 2 * S, 0)
    N = np.where(ok, np.minimum(N, C[z] - B(a - U, z)), N); rho = np.arange(t0)
    return lse(N + np.minimum(0, wt + lmu)), C[2] + lse(C[k - 1 + rho] + (2 - eta) * L * rho), int(S[wt > -lmu].max())
def eps_pin(n, p, full=True):
    k = p['k1'] * p['k2']; A, B, s0 = pin_sums(n, k, p['L'], p['eta'], p['a'], p['t0'], p['lmu'], full); tl = p['t'] * p['L']
    return lse([1 - tl / 2, 2 * A + log2(k + 2 * p['t0'] - 2) - tl, B + p['lalpha'] - tl]), s0
def eps_proj(n, p, full=True):
    k, a, L, eta = p['k1'] * p['k2'], p['a'], p['L'], p['eta']; C, F = log_binoms(n, a, full), log_fact(a)
    return lse([C[k - 1] + C[p['t0']] - (F[a] - F[k - 1] - F[a - k + 1]) - eta * L * p['t0'], -p['lalpha'], log2(1.62) - p['lmu'], n / 2. ** (eta * L) / log(2) - eta * L * p['D']])
def gamma(a, q, sizes, draw):
    if draw == 'strata': return q * log2(a / q) - sum(map(log2, sizes))
    return log2(comb(a, q)) - log2(comb(sum(sizes), q))
def sampler(sigma, err, family, omega0=256):
    "log2 of the least U of Lemma 11"
    lu = sigma + err; need = (family + omega0 + 128) * log(2); lo, hi = lu, max(lu, log2(need)) + 4
    for _ in range(60):
        m = (lo + hi) / 2; u = 2. ** m
        if u * (m - lu) * log(2) - u + 2. ** lu >= need: hi = m
        else: lo = m
    return hi


# ---------- trees ----------
@lru_cache(None)
def spread(arity, depths, q):
    "probabilities of the number of inner nodes (5-ary) or of sent digests (binary) on the paths of a uniform q-subset"
    top = q * max(depths) + len(depths) + 1
    def join(x, y):
        z = np.zeros_like(x)
        for i in range(q + 1):
            for j in range(q + 1 - i):
                if x[i].any() and y[j].any(): z[i + j] += np.convolve(x[i], y[j])[:top]
        return z
    t = np.zeros((q + 1, top)); t[1, 0] = 1; t[0, int(arity == 2)] = 1; tabs = {0: t}   # t[j, m]: j-subsets of one subtree with count m
    for h in range(1, max(depths) + 1):
        z = t
        for _ in range(arity - 1): z = join(z, t)
        if arity == 5: z[1:] = np.roll(z[1:], 1, axis=1)
        else: z[0] = 0; z[0, 1] = 1
        tabs[h] = t = z
    z = tabs[depths[0]]
    for d in depths[1:]: z = join(z, tabs[d])
    return z[q] / z[q].sum()
def bounded(arity, depths, q, bound):
    "probability of meeting the bound, and the mean count given that"
    p = spread(arity, tuple(depths), q); p = p[:bound + 1] if bound else p
    return p.sum(), (p * np.arange(len(p))).sum() / p.sum()
def sorted_tree(n0, q, levels, f, w, g1, Y0, theta):
    "Theorem 1 and Lemma 1 of the sorted tree: (three error terms per 2^128 calls, mean bits of the paths, prover's and verifier's calls)"
    h = len(levels) - 1; n = [n0 << j for j in range(h + 1)]; ev = [x * -expm1(q * np.log1p(-1 / x)) if x > 1 else 1 for x in n]
    cnt = [n0 - ev[0]] + [2 * ev[j - 1] - ev[j] for j in range(1, h + 1)]; bits = 3 + 11 * (q - ev[0])
    for j, (s, c, b) in enumerate(levels): bits += level_bits(n0, j, h, f, s, b, cnt[j], ev[j])
    X = max(1.002 * expm1(theta / n[j]) * 2. ** (255 - s) / (c * 2 ** b) ** 2 for j, (s, c, b) in enumerate(levels))
    dl = [log2(n[j] * (1 + Y0) / (c * 2 ** b)) - s for j, (s, c, b) in enumerate(levels)]
    terms = (expm1(X) / expm1(theta * Y0), max(2 ** (128 + dl[j]) * helped(w, n[h] * (1 + Y0) if j < h else 1) for j in range(h + 1)), 2 ** (384 - g1 + 2 * max(dl)) / 6)
    return terms, bits, sum(n[j] * c * 2 ** b for j, (s, c, b) in enumerate(levels[:-1])), sum(min(q, n[j]) * c for j, (s, c, b) in enumerate(levels))
def level_bits(n0, j, h, f, s, b, cnt, ev):
    N = (n0 << j) >> (f if j > h - f else 0); y = N / 2 ** (N - 1).bit_length() if N & N - 1 else .5
    return cnt * (s if j == 0 else s - log2(N) + 2 + log2(y) + 1 / expm1(y)) + (ev * (b + 1 / expm1(.5)) if b else 0)
@lru_cache(None)
def helped(w, u):
    lo, hi = 8., w * u + 300.
    for _ in range(80):
        m = (lo + hi) / 2
        if m * log2(m / EULER) >= w * u + 128: hi = m
        else: lo = m
    return ceil(hi)


# ---------- one layer ----------
def steps(n, arities, stop=1, fold=False):
    "(arity, length after) for each round; a single 2 repeats while the length exceeds 'stop'. A Frobenius round merges ceil(T / T') parts"
    o = []
    for a in (arities if arities != [2] else [2] * 64):
        if n <= (stop if arities == [2] else 1): break
        if a > 1: m = -(-n // a); o.append((a if fold else -(-n // m), m)); n = m
    return o, n
def operands(p, d, calls, blocks):
    if blocks: return 31 * 480 * blocks
    back = (960, 1600) if p['inv'] == 35 else (640, 640)
    return calls * sum(960 * (d <= f) + back[1 - d % 2] * (d <= 2 * b) for b, f in p['sched'])
def blocks_for(nbytes, tag): return (nbytes + tag) // RATE + 1

def rounds(tw, p, calls, last, exact=False):
    "the layer's rounds: dicts with name, bits (message), err, family (S_i), raw (degree, if a raw seed may be the challenge), tail, g (fixed grinding)"
    L, D, r, q, eta = p['L'], p['D'], p['r'], p['q'], p['eta']; kap = L * D; pin = p['test'] == 'pin'; k = p['k1'] * p['k2'] if pin else p['k']
    sizes = [(2 if last else 5) ** d for d in p['trees']]; n = sum(sizes); big = int(n * (1 + p.get('slack', 0))); cut = int(last); R = []
    add = lambda name, bits, err, family, **kw: R.append(dict(name=name, bits=bits, err=err, family=family, **kw))
    agg = calls == 0 and tw['base'] == 'aggregate'; blocks = int(tw['base'].split(':')[1]) if calls == 0 and tw['base'].startswith('blake2s') else 0
    if agg:
        s = 192; inner, outer = p['grid']; nc = int(np.prod(outer)); elements = BLOCKS * -(-BLOCK_BITS // kap); delta = 3 * nc + GROUPS - 1
        assert np.prod(inner) >= 187 and nc >= BLOCKS and (np.prod(inner) - 182) * nc >= 9897, 'grid too small'
        first = dict(err=log2(delta) - 191, family=(delta + 1) * s, raw=delta)
    else:
        s = p['s']; J = 1 if blocks else max(max(f, 2 * b) for b, f in p['sched']); W = 15872 * blocks or 1600 * len(p['sched']) * calls; elements = -(-W // kap)
        M = 32 * 480 * blocks + 256 if blocks else 1600 * (len(p['sched']) + 1) * calls + 4096   # a bound on the number of equations
        first = dict(err=-s, family=M)
        if not blocks: assert sum(b + f for b, f in p['sched']) == tw['keccak'], 'schedule'
    assert elements <= r * k // D and n <= 2 ** L and kap <= 128 and (last or r % 8 == 0), 'witness, positions or rows do not fit'
    assert D >= 2 and min(p['trees']) >= 1 and (len(set(p['trees'])) == 1 and (tw['sorted'] or len(p['trees']) <= 5) if last else p['trees'] == sorted(p['trees'], reverse=True)), 'trees'
    if pin:
        e1, s0 = eps_pin(big, p, exact); assert s0 < D and p['k1'] % D == 0 and gcd(p['t'], L) == 1 and p['t0'] <= p['t'] and k - 1 + p['t0'] <= p['a'] <= n
        add('pin', 0, e1, n * r * L, g=p['g1']); add('y0', p['t'] * L, **first)
    else:
        assert k % D == 0 and 1 <= p['e'] < k
        add('multipliers', 0, eps_poly(big, k, p['e'], p['s0'], L, eta, r, exact), n * r * L, g=p['g1'])
        add('z', eta * L * (k + p['e'] - 1 - cut * q), max(-s, -kap), max(M, r * kap) + 1)
    if agg:
        add('skip', 63 * s, log2(126) - 191, 127 * s, raw=126)
        for a in inner + outer: add('grid', (2 * a - 2) * s, log2(2 * a - 2) - 191, (2 * a - 1) * s, raw=2 * a - 2)
        add('tail', s, lse([-s, -kap]), 2 * s, tail=1)
    else:
        for d in range(J, 0, -1):
            fr, T = steps(s, p['frob']); assert T == 1, 'frob'
            for a, _ in fr: add('frob', (a - 1) * s, -s, a * s, raw=1 if a == 2 else None)
            fo, m = steps(-(-operands(p, d, calls, blocks) // s), p['folds'][(J - d) % len(p['folds'])], p['tail'], True); assert m <= p['tail'], 'tail'
            for a, _ in fo: add('fold', (2 * a - 2) * s, log2(2 * a - 2) - s, (2 * a - 1) * s, raw=2 * a - 2)
            add('tail', m * s, -s, (m + 1) * s, tail=1)
        if s != kap: add('field', 0, -kap, s)
    fr, T = steps(kap, p['kfrob']); assert T == 1, 'kfrob'
    for i, (a, _) in enumerate(fr): add('pack', (a - 1 + (not pin and i == len(fr) - 1)) * kap, -kap, (a + (not pin)) * kap)
    lb = lambda a: float(log_binoms(n, a, exact)[a])
    if pin:
        add('h', L * (2 * p['k1'] - 1 - cut * D), log2(2 * p['k1'] - 2 + D - 1) - kap, (2 * p['k1'] - 1 + s0) * L)
        add("y'", kap * (p['k2'] - cut), eps_proj(big, p, exact), (n * r + (r + 2) * p['t'] + D + (r + 1) * D * p['k2']) * L, g=p['gproj'])
        add('positions', eta * L * (k - 1 - cut * q), gamma(p['a'] - 1, q, sizes, p['draw']), lb(p['a'] - 1))
    else:
        a0 = 2 * k - 2 + p['s0']; add('positions', L * (2 * k - 1 - cut * (q + D)), gamma(a0, q, sizes, p['draw']), lb(a0))
    return R, dict(n=n, k=k, kap=kap, elements=elements, wires=0 if agg else (W * (1 if blocks else 2) * J))

def leaf_ns(tw, col, k, L, last):
    "hashing and encoding, for one position with a column of col bytes (arrays are allowed)"
    h = ((col + 7) // 8 * 8 + 24) // 128 + 1 if last and tw['sorted'] else (col + 8) // 64 + 3 if last else col // RATE + 1.25
    return h * (UNIT['sha512'] if last and tw['sorted'] else UNIT['tree'] if last else UNIT['keccak'] * tw['keccak'] / 24) + col / L * 4 * np.ceil(np.log2(k)) * np.where(L > 24, 4 / 3, 1) * UNIT['fly']

def nonce_bits(G, vs, k=None):
    "mean bits of a nonce whose search takes 2^G tries: the low vs bits are searched, the rest is in a Rice code"
    if G <= 0: return 0
    k = max(0, floor(G) - vs) if k is None else k
    return k + 1 + 1 / expm1(min(500, 2. ** (vs + k - G)))

def layer(tw, p, calls, last, exact=False):
    "everything about one layer: its rounds with grinding, bits sent, calls left to the next layer, and work"
    R, x = rounds(tw, p, calls, last, exact); lam = tw['lam']; seeded = tw['seeds'] and not last; chain = tw['chain'] and last
    L, r, q, vs, n, k = p['L'], p['r'], p['q'], p['vs'], x['n'], x['k']; col = -(-r // 8) * L
    sent = dict.fromkeys(('digests', 'messages', 'nonces', 'columns', 'paths'), 0.); nxt = sha = kec = search = 0; ok = 1.
    if last and tw['sorted']:
        terms, sent['paths'], work, v = sorted_tree(len(p['trees']), q, p['levels'], p['blocks'], (r + 1) * L, p['g1'], p['slack'], p['theta'])
        x['tree_terms'] = terms; sha += work; search += v
        assert all(max(b + 7 * (b > 0), log2(c)) <= min(32, 256 - u[0]) for (_, c, b), u in zip(p['levels'], p['levels'][1:])), 'levels'
    elif last: ok, m = bounded(2, p['trees'], q, p['nodes']); sent['paths'] = 256 * m
    else:
        if p['draw'] == 'subsets': ok = bounded(5, p['trees'], q, p['nodes'])[0]
        else: assert len(p['trees']) == q and p['nodes'] == sum(p['trees'])
        nxt += q * blocks_for(col, 1) + p['nodes']
    if last: sent['columns'] = q * r * L; sent['nonces'] += q * (n - 1).bit_length()
    for i, c in enumerate(R):
        need = lam + SLACK + c['err']; end = i == len(R) - 1; nb = 32 * len(p['trees']) if i == 0 else -(-c['bits'] // 8)
        if seeded and not end:
            g, sg = p['gseed'][i], p['sigma'][i]; raw = c.get('raw') and sg <= min(191, p['s'])
            c.update(g=g, got=sg + g - (log2(c['raw'] + 1) if raw else sampler(sg, c['err'], c['family'])), seed=sg, as_is=int(bool(raw)))
            sent['digests'] += sg; sent['messages'] += c['bits'] * c.get('tail', 0); nxt += blocks_for(nb, 7); kec += 2. ** g
            continue
        if chain and 0 < i and not end:
            j = max(0, ceil(max(need, c.get('g', 0)) - log2(9) - 1e-9)); c['g'] = log2(9) + j; sent['nonces'] += 1 / (1 - (1 - 1 / (9 * 2 ** j)) ** (9 * 2 ** j)); sha += 2 ** c['g']
        else:
            c['g'] = c.get('g', max(0, need)); G = c['g'] - (log2(ok) if end else 0); sha += 2 ** G
            sent['nonces'] += nonce_bits(G, vs, p.get('rice') if end else None); search += min(2 ** G, 2 ** vs / 2) if G > 0 else 0
        c['got'] = c['g'] - c['err']
        if last: sent['messages'] += c['bits']
        elif seeded: sent['digests'] += 256; nxt += blocks_for(nb, 0)
        elif i and (c.get('tail') or c['bits'] <= 256): sent['messages'] += c['bits']
        else: sent['digests'] += 256; nxt += blocks_for(nb, 2 - (i == 0))
    if chain:
        g = max(c['g'] for c in R[1:-1]); j = round(g - log2(9)); x['state'] = log2(9) + 2 * j + 46; assert x['state'] >= 2 * g + 42
        x['chained'] = len(R) - 2; sent['nonces'] += 2 * j + 50
    if calls == 0 and tw['base'] == 'aggregate': sent['messages'] += 8 * SEED_BYTES
    muls = p['t'] * k * (.6 * p['t'] + r) if p['test'] == 'pin' else 8 * r * k * k / p['D']
    ns = sha * UNIT['sha'] + kec * UNIT['keccak'] * tw['keccak'] / 24 + n * float(leaf_ns(tw, col, k, L, last)) + muls * UNIT['clmul'] + (x['wires'] or BLOCKS * BLOCK_BITS) * UNIT['wire']
    x.update(rounds=R, sent=sent, bytes=sum(sent.values()) / 8, next=nxt, sha=sha, keccak=kec, search=search, ok=ok, seconds=ns / 1e9)
    return x

def tower(tw, layers, exact=False):
    calls = int(tw['base'].split(':')[1]) if tw['base'].startswith('keccak') else 0; o = []
    for i, p in enumerate(layers): o.append(layer(tw, p, calls, i == len(layers) - 1, exact)); o[-1]['calls'] = calls; calls = o[-1]['next']
    return o
