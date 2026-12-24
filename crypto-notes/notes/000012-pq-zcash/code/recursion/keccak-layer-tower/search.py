#!/usr/bin/env python3
# search.py [names]: writes tower/params/NAME.txt. It minimizes bytes + beta * (model seconds) over a grid, layer by layer from the top, and takes the
# largest beta whose tower is no longer than the job's target (or the shortest within the job's time, if none is). Layers that follow Section C keep
# the commitments of round_errors.py where a job gives them. Sizes are upper bounds on the optimum.
import os, sys
from multiprocessing import Pool
from shape import *
from certify import irreducible
G1, VS = 17, 16
HIDDEN = [(d,) * c for d in (8, 9, 10) for c in range(2, 13) if 1.1e6 < c * 5 ** d < 2.1e7 and c != 5 and (c != 10 or d == 8)]
LAST = [(h,) * c for c in (1, 3, 5) for h in range(20, 28) if 2 ** 22 <= c << h <= 2 ** 27]
SORTED = [(h,) * c for c in (4, 5, 6, 7) for h in range(20, 25)]
def fields(n): return [(L, D) for L in range((n - 1).bit_length(), 29) for D in (4, 5, 6) if 100 <= L * D <= 128 and L <= (n - 1).bit_length() + 2]

@lru_cache(None)
def pin_for(n, L, D, k, a, lam, full=False):
    "thresholds, t0 and t for 17 bits of grinding before the pin and the projection"
    T = lam + SLACK - G1; lmu, lal = ceil(10 * (T + 1.02)) / 10, ceil(T + 4); C, F = log_binoms(n, a, full), log_fact(a); ts = np.arange(1, a - k + 2)
    ok = np.nonzero(C[k - 1] + C[ts] - (F[a] - F[k - 1] - F[a - k + 1]) - 2 * L * ts <= -T - 3)[0]
    if not len(ok): return
    t0 = int(ts[ok[0]]); A, B, s0 = pin_sums(n, k, L, 2, a, t0, lmu, full); t = max(t0, ceil((lse([2 * A + log2(k + 2 * t0 - 2), B + lal]) + T + .01) / L))
    while gcd(t, L) > 1: t += 1
    return dict(t=t, t0=t0, a=a, lmu=lmu, lalpha=lal, g1=G1, gproj=G1) if s0 < D else None
@lru_cache(None)
def poly_for(n, L, k, lam, g1):
    T = lam + SLACK - g1; C = log_binoms(n, 4 * k, False)
    def s0(e): s = np.arange(k); z = np.nonzero(C[k + e + s] - 2 * L * (s + 1) <= -T - 1)[0]; return int(z[0]) if len(z) else None
    return next((dict(e=e, s0=s0(e), g1=g1) for e in range(k // 5, k // 2 + 20) if s0(e) and eps_poly(n, k, e, s0(e), L, 2, 99) <= -T), None)
@lru_cache(None)
def commitments(test, trees, last, lam, slack, lo, hi):
    "candidates without r: (fields, symbols sent or hashed as a list of message lengths in bits, bits to grind at the positions)"
    n = sum((2 if last else 5) ** d for d in trees); big = int(n * (1 + slack)); o = []
    for L, D in fields(n):
        shapes = set()
        for k0 in {int(lo * 1.04 ** i) for i in range(99) if lo * 1.04 ** i <= hi}:
            if test == 'poly': shapes.add((k0 // D * D, 1)); continue
            for u in range(-1, 2): k1 = D * max(1, round((D * k0 / 2) ** .5 / D) + u); shapes.add((k1, k0 // k1))
        for k1, k2 in shapes:
            k = k1 * k2
            for x in ((1.35, 1.4, 1.45, 1.5, 1.55, 1.6, 1.7, 1.8, 2) if test == 'pin' else (0,)):
                p = pin_for(big, L, D, k, int(k * x), lam) if x else poly_for(big, L, k, lam, G1)
                if not p: continue
                a = p['a'] - 1 if x else 2 * k - 2 + p['s0']
                for q in range(5, 14):
                    g = lam + SLACK + gamma(a, q, [n], 'subsets')
                    if 14 <= g <= 32: o.append((dict(test=test, L=L, D=D, **(dict(k1=k1, k2=k2) if x else dict(k=k)), eta=2, **p, q=q, draw='subsets', trees=list(trees)), g))
    return o
def messages(p, cut):
    L, D, q = p['L'], p['D'], p['q']
    if p['test'] == 'poly': return [2 * L * (p['k'] + p['e'] - 1 - cut * q), L * (2 * p['k'] - 1 - cut * (q + D))]
    return [L * p['t'], L * (2 * p['k1'] - 1 - cut * D), L * D * (p['k2'] - cut), 2 * L * (p['k1'] * p['k2'] - 1 - cut * q)]
COLUMNS = {}
def columns(cs, key, last):
    if key not in COLUMNS: COLUMNS[key] = [np.array(x) for x in zip(*[(p['L'], p['D'], dim(p), p['q'], g, p.get('t', 0), sum(messages(p, last)), sum(blocks_for(-(-b // 8), 2) for b in messages(p, last))) for p, g in cs])]
    return COLUMNS[key]
def dim(p): return p.get('k') or p['k1'] * p['k2']
def table_seconds(p, r, n, last, tw):
    L, k = p['L'], dim(p)
    m = p['t'] * k * (.6 * p['t'] + r) if p['test'] == 'pin' else 8 * r * k * k / p['D']
    return (n * float(leaf_ns(tw, -(-r // 8) * L, k, L, last)) + m * UNIT['clmul']) / 1e9

PLANS = {}
def plan(n, s, fold, price, last, key):
    "cheapest arities down to one map (Frobenius) or to a tail (folds); price(elements, log2 of the degree, tail) = (cost, calls)"
    full = [(RATE * c - 9) * 8 // s for c in range(1, 8)] + [(RATE * c - 3) * 8 // s for c in range(1, 8)]   # elements that fill whole calls
    tries = (2, 3) if last else sorted({2, 3} | {m // 2 + 1 if fold else m + 1 for m in full} | (set() if fold else set(range(4, 13))))
    memo = PLANS.setdefault((s, fold, last, key), {})
    def go(n):
        if n not in memo:
            best = (*price(n, 0, 1), ()) if fold and n <= 8 else (0, 0, ()) if n == 1 else (1e18, 0, ())
            for a in tries:
                m = -(-n // a); a = -(-n // m)
                if m == n: continue
                c, k = price(2 * a - 2 if fold else a - 1, log2(2 * a - 2) if fold else 0, 0); z = go(m)
                if c + z[0] < best[0]: best = (c + z[0], k + z[1], (a,) + z[2])
            memo[n] = best
        return memo[n]
    return go(n)
def fix(ar, n):
    "a list that FORMAT would not read as 'repeat 2'"
    return [2, 1] if list(ar) == [2] else list(ar) or [1]
@lru_cache(None)
def seed_for(lam, err, family, raw, cap, beta):
    "(cost, zero bits, seed bits) of a seeded round"
    o = []
    for g in range(10, 25):
        sg = next((s for s in range(int(lam) - g, 257) if s + g - (log2(raw + 1) if raw and s <= cap else sampler(s, err, family)) >= lam + SLACK), None)
        if sg: o.append((sg / 8 + beta * 2 ** g * UNIT['keccak'] / 1e9, g, sg))
    return min(o, default=(1e9, 0, 0))
def algebra(tw, job, calls, last, beta, lam_call, s, inv, kap, extra):
    "cost without the calls' price, calls, and fields of the algebraic rounds of a layered front end (s = 0: the pack rounds only)"
    lam, seeded = tw['lam'], tw['seeds'] and not last
    def price(w):
        def f(m, dg, tail):
            need = lam + SLACK + dg - w; bits = m * w
            if seeded:
                a = m // 2 + 1 if dg else m + 1; raw = round(2 ** dg) if dg or (m == 1 and not tail and w == s) else None; c = blocks_for(-(-bits // 8), 7)
                return seed_for(lam, dg - w, (2 * a - 1 if dg else a) * w, raw, w, beta * tw['keccak'] / 24)[0] + tail * bits / 8 + lam_call * c, c
            if last and tw['chain']: return bits / 8 + .2 + beta * 9 * 2 ** max(0, ceil(need - log2(9))) * UNIT['sha'] / 1e9, 0
            x = nonce_bits(need, VS) / 8 + beta * 2 ** need * UNIT['sha'] / 1e9
            if last or tail or bits <= 256: return bits / 8 + x, 0
            c = blocks_for(-(-bits // 8), 2); return 32 + x + lam_call * c, c
        return f
    top = (beta, lam_call, job['text']); c, k, kf = plan(kap, kap, 0, price(kap), last, top); o = dict(kfrob=fix(kf, kap))
    if extra: x, y = price(kap)(kf[-1], 0, 0), price(kap)(kf[-1] - 1, 0, 0); c += x[0] - y[0]; k += x[1] - y[1]
    if s:
        blocks = int(tw['base'].split(':')[1]) if not calls else 0; p = dict(inv=inv, sched=job['sched'][last]); J = 1 if blocks else max(max(f, 2 * b) for b, f in p['sched'])
        fc, fk, fr = plan(s, s, 0, price(s), last, top); c += J * fc; k += J * fk; folds = []; tail = 1
        for d in range(J, 0, -1):
            n = -(-operands(p, d, calls, blocks) // s); x = plan(n, s, 1, price(s), last, top); c += x[0]; k += x[1]; folds.append(fix(x[2], n)); tail = max(tail, steps(n, folds[-1], 1, True)[1])
        if all(f == folds[0] for f in folds): folds = folds[:1]
        if s != kap: x = price(kap)(0, 0, 1); c += x[0]; k += x[1]
        o = dict(s=s, **({} if blocks else dict(sched=p['sched'], inv=inv)), frob=fix(fr, s), folds=folds, tail=tail, **o)
    return c - lam_call * k, k, o
def grids(tw, job, beta, lam_call):
    "the block front end of the aggregate base"
    best = None; per = lambda m: (seed_for(tw['lam'], log2(m) - 191, (m + 1) * 192, m, 191, beta * tw['keccak'] / 24)[0], blocks_for(24 * m, 7)) if tw['seeds'] else (32, blocks_for(24 * m, 2))
    for inner in ((14, 14),):
        for outer in ((36, 36), (11, 11, 11), (6, 6, 6, 6), (10, 10, 13), (7, 14, 14), (8, 8, 21)):
            if np.prod(outer) < BLOCKS or (np.prod(inner) - 182) * np.prod(outer) < 9897: continue
            x = [per(2 * a - 2) for a in inner + outer] + [per(63)]; c, k = sum(y[0] for y in x) + 24 + SEED_BYTES, sum(y[1] for y in x) + tw['seeds']
            if not best or c + lam_call * k < best[3]: best = (c, k, dict(s=192, grid=[list(inner), list(outer)]), c + lam_call * k)
    return best[:3]
@lru_cache(None)
def levels(n0, h, q, w, lam, beta, theta_x, g1=G1):
    "digest bits, calls and zero bits of each level of a sorted tree with slack 1, by the rule of code/sets/short-digest-merkle-trees/params.py"
    room = 2. ** (124 - lam); X = theta_x; th = round(X + log(1 / (.7 * room)), 1) + .1; f = max(0, h + 2 - 24); o = []; cost = (3 + 11 * (q - n0 * (1 - (1 - 1 / n0) ** q))) / 8
    n = [n0 << j for j in range(h + 1)]; ev = [x * -expm1(q * np.log1p(-1 / x)) for x in n]; cnt = [n0 - ev[0]] + [2 * ev[j - 1] - ev[j] for j in range(1, h + 1)]
    for j in range(h + 1):
        best = None
        for s in range(170, 257):
            a = max((log2(1.002 * expm1(th / n[j]) / X) + 255 - s) / 2, 128 + log2(helped(w, 2 * n[h] if j < h else 1) * n[j] * 2 / (.1 * room)) - s, log2(2 * n[j]) - s + (384 - g1 - log2(6 * .15 * room)) / 2, 0)
            if a > 40 or a > 0 and j == h: continue
            b = max(0, ceil(a - 13)); c = ceil(2 ** (a - b) * (1 + 1e-9)) if a > 0 else 1
            x = level_bits(n0, j, h, f, s, b, cnt[j], ev[j]) / 8 + beta * n[j] * c * 2 ** b * UNIT['sha'] / 1e9 * (j < h)
            if s + b <= 256 and s <= 236 and (not best or x < best[0]): best = (x, (s, c, b))
        if not best: return 1e18, None
        cost += best[0]; o.append(best[1])
    return cost, dict(levels=o, blocks=f, slack=1, theta=round(th, 1))

class Search:
    def __init__(self, tw, job, beta): self.tw, self.job, self.beta, self.memo = tw, job, beta, {}
    def candidates(self, i, last, elements):
        "commitments worth trying; elements(kappa) is the length of the packed witness"
        fixed, tw = self.job['layers'][i], self.tw
        if isinstance(fixed, dict): return [(fixed, tw['lam'] + SLACK + gamma(2 * fixed['k'] - 2 + fixed['s0'], fixed['q'], [(2 if last else 5) ** d for d in fixed['trees']], fixed['draw']))]
        test, lo, hi = fixed; srt = last and tw['sorted']; o = []
        for t in (SORTED if srt else LAST if last else HIDDEN):
            cs = commitments(test, t, last, tw['lam'], int(bool(srt)), lo, hi); n = sum((2 if last else 5) ** d for d in t); L, D, k, q, g, pin, bits, calls = columns(cs, id(cs), last)
            r = -(-np.array([elements(x) for x in range(130)])[L * D] * D // k); col = -(-r // 8) * L
            sec = (n * leaf_ns(tw, col, k, L, last) + pin * k * (.6 * pin + r) * UNIT['clmul']) / 1e9; grind = 2. ** g * UNIT['sha'] / 1e9
            size = (bits + q * r * L) / 8 if last else calls + q * (col // RATE + 1); keep = set()
            for group in set(zip(L * D, q)):
                m = np.nonzero((L * D == group[0]) & (q == group[1]))[0]
                for w in (1, 4):
                    for slope in ((1,) if last else (3, 6, 10, 16, 30, 60)): keep |= set(m[np.argsort((slope * size + self.beta * (sec + w * grind))[m])[:2]])
            o += [cs[j] for j in keep]
        return o
    def best(self, i, calls):
        "(cost, layers) from layer i up, when it proves this many calls"
        if (i, calls) in self.memo: return self.memo[i, calls]
        tw, job, beta = self.tw, self.job, self.beta; last = i == len(job['layers']) - 1; agg = calls == 0 and tw['base'] == 'aggregate'; alg = {}; opts = []
        bits = 15872 * int(tw['base'].split(':')[1]) if not calls and not agg else 1600 * len(job['sched'][last]) * calls
        for p, g in self.candidates(i, last, lambda x: BLOCKS * -(-BLOCK_BITS // max(x, 1)) if agg else -(-bits // max(x, 1))):
            L, D, q, k = p['L'], p['D'], p['q'], dim(p); kap = L * D; el = BLOCKS * -(-BLOCK_BITS // kap) if agg else -(-bits // kap); r = -(-el * D // k); r = r if last else -(-r // 8) * 8
            if r > p.get('r', 1e9): continue
            r = p.get('r', r); n = sum((2 if last else 5) ** d for d in p['trees']); base = beta * table_seconds(p, r, n, last, tw); gz = tw['lam'] + SLACK + log2(2 * p.get('k1', 1)) - kap
            base += beta * 2 ** gz * (2 * UNIT['keccak'] * tw['keccak'] / 24 if tw['seeds'] and not last else UNIT['sha']) / 1e9 * (p['test'] == 'pin')
            key = (kap, p['test'])
            if key not in alg:
                lc = (0,) if last else job.get('prices', (2, 4, 8, 14, 24, 40)); ss = range(100, 123) if last else sorted({kap, 120, 124, 128}); A = []
                for x in lc:
                    if agg: c, kk, o = algebra(tw, job, 0, 0, beta, x, 0, 0, kap, 0); c2, k2, o2 = grids(tw, job, beta, x); A.append((c + c2, kk + k2, {**o2, **o}))
                    else: A.append(min((algebra(tw, job, calls, last, beta, x, s, job['inv'], kap, p['test'] == 'poly') for s in job.get('s', ss)), key=lambda y: y[0] + x * y[1]))
                alg[key] = list({a[1]: a for a in A}.values())
            grind = beta * 2 ** g * UNIT['sha'] / 1e9; m = messages(p, last)
            if last:
                c = base + (sum(m) + q * r * L + q * log2(n)) / 8 + alg[key][0][0]
                if tw['sorted']: x = min((levels(len(p['trees']), p['trees'][0], q, -(-(r + 1) * L // 500) * 500, tw['lam'], beta, X) for X in (2, 4, 7)), key=lambda y: y[0]); opts.append((c + x[0] + grind + g / 8, p, r, 0, g, alg[key][0], x[1])); continue
                pr = spread(2, tuple(p['trees']), q); cum = np.cumsum(pr); B = np.nonzero(cum > 2. ** -7)[0]; x = 32 * np.cumsum(pr * np.arange(len(pr)))[B] / cum[B] + grind / cum[B] + (g - np.log2(cum[B])) / 8
                j = int(x.argmin()); opts.append((c + x[j], p, r, int(B[j]) if cum[B[j]] < .99 else 0, g - log2(cum[B[j]]), alg[key][0], {}))
            else:
                sd = tw['seeds']; fixed = q * blocks_for(r // 8 * L, 1) + blocks_for(32 * len(p['trees']), 7 if sd else 1) + sum(blocks_for(-(-b // 8), 7 if sd else 2) for b in m[:-1]) + blocks_for(-(-m[-1] // 8), 0 if sd else 2)
                c = base + ((len(m) * 18 + 32) if sd else 32 * (len(m) + 1))
                if p['draw'] == 'strata': bounds = [(sum(p['trees']), 1.)]
                else: cum = np.cumsum(spread(5, tuple(p['trees']), q)); bounds = [(int(b), cum[b]) for b in np.nonzero(cum > 2. ** -7)[0] if cum[b - 1] < .999]
                for b, ok in bounds:
                    for a in alg[key]: opts.append((c + a[0] + grind / ok + max(0, g - log2(ok) - VS) / 8, p, r, b, g - log2(ok), a, fixed + b + a[1]))
        if opts and not last:   # keep the cheapest option for each number of calls, then add the layers above
            by = {}
            for o in opts:
                if o[6] not in by or o[0] < by[o[6]][0]: by[o[6]] = o
            front, low = [], 1e18
            for nx in sorted(by):
                if by[nx][0] < low: low = by[nx][0]; front.append(by[nx])
            guess = min(front, key=lambda o: o[0] + job.get('slope', 10) * o[6]); near = [o for o in front if o[0] + job.get('slope', 10) * o[6] < guess[0] + job.get('slope', 10) * guess[6] + job.get('window', 150)]
            opts = [(o[0] + self.best(i + 1, o[6])[0], *o[1:]) for o in near]
        if not opts or min(o[0] for o in opts) > 1e17: self.memo[i, calls] = (1e18, None); return self.memo[i, calls]
        c, p, r, b, G, a, more = min(opts, key=lambda o: o[0]); row = {**p, 'r': r, 'nodes': b, **a[2], **(more if last else {}), 'vs': VS, 'rice': max(0, floor(G) - VS)}
        self.memo[i, calls] = (c, [row] + ([] if last else self.best(i + 1, more)[1])); return self.memo[i, calls]

def finish(tw, ls, beta):
    "exact pins, moduli and seed lengths"
    calls = int(tw['base'].split(':')[1]) if tw['base'].startswith('keccak') else 0
    for i, p in enumerate(ls):
        last = i == len(ls) - 1
        if p['test'] == 'pin':
            n = sum((2 if last else 5) ** d for d in p['trees']); p.update(pin_for(int(n * (1 + p.get('slack', 0))), p['L'], p['D'], dim(p), p['a'], tw['lam'], True)); t = p['t']
            p['mod'] = ','.join(map(str, next(m for m in [(a,) for a in range(1, t // 2)] + [(a, b, c) for a in range(3, 60) for b in range(2, a) for c in range(1, b)] if irreducible(t, m))))
        if tw['seeds'] and not last:
            x = [seed_for(tw['lam'], c['err'], c['family'], c.get('raw'), min(191, p['s']), beta * tw['keccak'] / 24) for c in rounds(tw, p, calls, last, True)[0][:-1]]
            p['gseed'], p['sigma'] = [y[1] for y in x], [y[2] for y in x]
        calls = layer(tw, p, calls, last)['next']
    return ls

def C(k, e, s0, r, L, q, trees, g1=17, draw='subsets'): return dict(test='poly', L=L, D=4 if L > 25 else 5, k=k, r=r, eta=2, e=e, s0=s0, g1=g1, q=q, draw=draw, trees=trees)
SCHED, TWELVE, EVERY = ([(1, 2)] * 8, [(4, 8)] * 2), ([(1, 2)] * 4, [(2, 4)] * 2), [(0, 1)] * 24
BASE, MID, TOP = ('pin', 900, 2200), ('pin', 300, 900), ('pin', 100, 330)
def job(text, lam, base, layers, target, seconds, chain=1, seeds=0, srt=0, keccak=24, **kw):
    return dict(lam=lam, keccak=keccak, chain=chain, seeds=seeds, sorted=srt, base=base), dict(text=text, layers=layers, target=target, seconds=seconds, **{'sched': SCHED if keccak == 24 else TWELVE, 'inv': 22, **kw})
JOBS = {
 'proxy-23': job('larger witnesses, 2^23', 132, 'blake2s:529', [C(710, 239, 434, 496, 24, 8, [9] * 8), C(164, 64, 126, 157, 27, 6, [26])], 14208, 129, window=1e4),
 'proxy-24': job('larger witnesses, 2^24', 132, 'blake2s:1057', [C(1050, 309, 514, 696, 23, 10, [8] * 10), C(500, 172, 315, 328, 24, 8, [9] * 7), C(148, 59, 116, 145, 27, 6, [26])], 14196, 92, window=1e4),
 'proxy-25': job('larger witnesses, 2^25', 132, 'blake2s:2114', [C(1790, 485, 771, 816, 23, 11, [8] * 9), C(555, 188, 340, 408, 23, 9, [9] * 4), C(168, 66, 129, 144, 27, 6, [26])], 14527, 101, window=1e4),
 'proxy-26.5': job('larger witnesses, 2^26.5', 132, 'blake2s:5981', [C(3225, 865, 1370, 1280, 23, 11, [9] * 3), C(835, 271, 477, 408, 23, 9, [9] * 4), C(172, 67, 131, 160, 27, 6, [26])], 15069, 183, window=1e4),
 'aggregate-c1': job('Section C above the base, one hidden layer', 132, 'aggregate', [BASE, C(200, 78, 151, 181, 24, 7, [24])], 15599, 51, window=1e4),
 'aggregate-c2': job('Section C above the base, two hidden layers', 132, 'aggregate', [BASE, C(550, 181, 319, 288, 23, 9, [9] * 3), C(175, 69, 135, 141, 24, 7, [24])], 14826, 50, window=1e4),
 'aggregate-d1': job('deep pin throughout, one hidden layer', 132, 'aggregate', [BASE, TOP], 14638, 61),
 'aggregate-d2': job('deep pin throughout, two hidden layers', 132, 'aggregate', [BASE, MID, TOP], 13866, 47),
 'aggregate-d1-every': job('every Keccak round committed, no chain', 132, 'aggregate', [BASE, ('pin', 500, 1500)], 26900, 61, chain=0, sched=(EVERY, EVERY), slope=40, window=300),
 'aggregate-seeds': job('seeds and more work, 256-bit trees', 132, 'aggregate', [BASE, MID, TOP], 13000, 83, seeds=1),
}
JOBS.update({'proxy-25-lam128' + x: job('the 2^25 row with 128-bit rounds, and ' + ('seeds' if x else 'digests'), 128, 'blake2s:2114', [('poly', 1400, 2200), ('poly', 400, 800), ('poly', 110, 220)], 14100 - 400 * bool(x), 101, seeds=int(bool(x))) for x in ('', '-seeds')})

def fixed():
    "the test case of Section I in its forms, and a last layer alone on 214 Keccak calls"
    hidden = {**C(800, 260, 461, 440, 24, 8, [9] * 6 + [8] * 2, 15, 'strata'), 'nodes': 70, 's': 120, 'frob': [12, 10], 'folds': [[12, 12, 17, 17]], 'tail': 2, 'kfrob': [12, 10], 'vs': 17}
    alg = lambda s, sched: dict(s=s, sched=sched, inv=35, frob=[2], folds=[[2]], tail=5, kfrob=[2], vs=16); plain = {**C(175, 71, 139, 159, 25, 6, [25], 15), 'nodes': 0}
    tree = min((levels(4, 23, 6, 4000, 128, 10, X, 15) for X in (2, 4, 7)), key=lambda y: y[0])[1]; srt = {**C(175, 78, 154, 159, 25, 6, [23] * 4, 15), 'nodes': 0}
    tw = lambda **kw: {**dict(lam=128, keccak=24, chain=0, seeds=0, sorted=0, base='blake2s:529'), **kw}; o = {}
    o['test-plain'] = ('the test case with a 256-bit last tree', tw(), [hidden, {**plain, **alg(106, SCHED[1])}])
    o['test-chain'] = ('the same with the nonce chain and a field one bit smaller', tw(chain=1), [hidden, {**plain, **alg(105, SCHED[1])}])
    o['test-sorted'] = ('the test case', tw(sorted=1), [hidden, {**srt, **alg(106, SCHED[1]), **tree}])
    o['test-sorted-12'] = ('the test case with twelve rounds', tw(sorted=1, keccak=12), [hidden, {**srt, **alg(106, TWELVE[1]), **tree}])
    t = tw(base='keccak:214'); o['paired-poly'] = ('214 Keccak calls, polynomial test', t, [{**plain, 'r': 157, **alg(106, SCHED[1])}])
    o['paired-sorted'] = ('214 Keccak calls, polynomial test, sorted tree', {**t, 'sorted': 1}, [{**srt, 'r': 157, **alg(106, SCHED[1]), **tree}])
    for name, (text, t, ls) in o.items(): open(os.path.dirname(os.path.abspath(__file__)) + '/tower/params/%s.txt' % name, 'w').write('# %s\n' % text + dump(t, ls))
    return 'fixed: ' + ' '.join(o)

def solve(name):
    if name == 'fixed': return fixed()
    tw, jb = JOBS[name]; calls = int(tw['base'].split(':')[1]) if tw['base'].startswith('keccak') else 0; seen = []; pick = None
    for beta in (160, 110, 80, 56, 40, 28, 20, 14, 10, 7, 5, 3.5, 2.5, 1.7, 1.2):
        c, ls = Search(tw, jb, beta).best(0, calls)
        if not ls: continue
        ls = [dict(p) for p in ls]
        if tw['seeds']: ls = finish(tw, ls, beta)
        T = tower(tw, ls); b, s = sum(x['bytes'] for x in T), sum(x['seconds'] for x in T); seen.append((beta, round(b), round(s)))
        if s > jb['seconds'] * 1.1 and pick: break
        pick = ls, beta
        if b <= jb['target'] * 1.002: break
    open(os.path.dirname(os.path.abspath(__file__)) + '/tower/params/%s.txt' % name, 'w').write('# %s\n' % jb['text'] + dump(tw, finish(tw, *pick)))
    return '%s: (beta, bytes, seconds) %s' % (name, seen)
if __name__ == '__main__':
    for l in Pool(int(os.environ.get('J', 4))).imap(solve, sys.argv[1:] or ['fixed', *JOBS]): print(l, flush=True)
