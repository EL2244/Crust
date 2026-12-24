#!/usr/bin/env python3
# model.py: the expected length of a terminal's proof, part by part, and the work of making and checking it.
#
# usage: model.py shape [export-bytes]
#
# The model walks through the layers as terminal/layer.h does. Messages have fixed lengths. The nonces, the positions
# and the Merkle paths of the last layer vary, and their means come from the distributions of the codes: in closed
# form for nonces, and by simulation for positions, paths and the caps on them.
# export-bytes is what the program makes public beside the layers: an accumulator, or the challenges of a suffix.
import functools
import math
import sys
from collections import Counter
from math import ceil, log2

import numpy as np

ARITY = 5  # of the hidden layers' trees
TRIALS = 20000


def parse(text):
    g, layers = {}, []
    for line in text.splitlines():
        w = line.split()
        if not w or line[0] == '#':
            continue
        d = g
        if w[0] == 'layer':
            d = {}
            layers.append(d)
            w = w[1:]
        d.update(x.split('=') for x in w)
    return g, layers


def numbers(s, part=0):
    "A list such as 2,11x3, or one part of a list with slashes."
    if not s:
        return []
    parts = str(s).split('/')
    out = []
    for t in parts[part % len(parts)].split(','):
        a, _, n = t.partition('x')
        out += [int(a)] * int(n or 1)
    return out


def threshold(lam, s, bad):
    "The grinding threshold of a round with this many bad values in a field of s bits (0: no grinding)."
    e = 64 + s - lam
    t = (15 << (e - 4)) // bad if e < 100 else 0
    return 0 if t >> 64 else t


def golomb_mean(p, m):
    "Mean bits of the Golomb code with modulus m, on a geometric variable with success probability p."
    lq = math.log1p(-p) if p < 1 else -math.inf
    rho = math.exp(m * lq)
    bits = rho / (1 - rho) + 1
    if m > 1:
        k = (m - 1).bit_length()
        bits += k - (1 - math.exp(((1 << k) - m) * lq)) / (1 - rho)
    return bits


def golomb_bits(x, m):
    k = (m - 1).bit_length()
    return x // m + 1 + (k - (x % m < (1 << k) - m) if m > 1 else 0)


def nonce(thr, V, gx=1, p_ok=1.0):
    "Bits sent, and hash calls of the prover and of the verifier, for one ground round."
    if not thr:
        return 0.0, 0.0, 0.0
    E = (1 << 64) // thr
    if E <= 1 << (V - 1):
        return 0.0, E, E
    x = 2.0**V / E
    window = -math.expm1(-x)
    within = E - 2.0**V * math.exp(-x) / window
    m = max(1, (E * gx * 693 // 1000 + (1 << (V - 1))) >> V)
    scanned = window * within + (1 - window) * 2.0**V
    return golomb_mean(window * p_ok, m), scanned / (window * p_ok), within


def draw(rng, n, q):
    x = np.sort(rng.integers(0, n, (TRIALS, q)), axis=1)
    return x[(np.diff(x, axis=1) > 0).all(axis=1)]


@functools.lru_cache(None)
def node_counts(trees, height, q):
    "Sorted sample of the number of nodes on q paths of a hidden layer."
    x = draw(np.random.default_rng(1), trees * ARITY**height, q)
    c = np.zeros(len(x), int)
    for h in range(1, height + 1):
        c += 1 + (np.diff(x // ARITY**h, axis=1) > 0).sum(axis=1)
    return np.sort(c)


@functools.lru_cache(None)
def position_bits(n, q):
    x = draw(np.random.default_rng(2), n, q)
    gaps = np.diff(np.concatenate([-np.ones((len(x), 1), int), x], axis=1), axis=1) - 1
    return golomb_bits(gaps, max(1, n // (q + 1) * 69 // 100)).sum(axis=1).mean()


def zero_bits(n, h, jb, gw, gv):
    return max(0, min(gv, gw - (((n >> h) - 1) | 1).bit_length())) if h > jb else 0


@functools.lru_cache(None)
def path_bits(trees, height, q, sorted_tree, jb, gw, gv):
    "Sorted sample of the bits of the last layer's paths."
    rng = np.random.default_rng(3)
    n = trees << height
    x = draw(rng, n, q)
    bits = np.zeros(len(x))
    for h in range(jb if sorted_tree else height):
        live = 1 + (np.diff(x >> h, axis=1) > 0).sum(axis=1)
        above = 1 + (np.diff(x >> (h + 1), axis=1) > 0).sum(axis=1)
        bits += 256 * (2 * above - live)
    if not sorted_tree:
        return np.sort(bits + 256 * (trees - above))
    live = 1 + (np.diff(x >> jb, axis=1) > 0).sum(axis=1)
    col = np.arange(q)[None, :]
    for h in range(jb, height):
        cnt, z = n >> h, zero_bits(n, h, jb, gw, gv)
        shift = 250 - cnt.bit_length() - z
        scale = 2.0 ** (256 - z - shift)
        m = (693 << (256 - z - shift)) // 1000 // (cnt + 1)
        # The live nodes have distinct uniform ranks among cnt sorted digests.
        if cnt <= 64:
            rank = np.argsort(rng.random((len(x), cnt)), axis=1)[:, :q]
            rank = np.pad(rank, ((0, 0), (0, q - rank.shape[1])))
        else:
            rank = rng.integers(0, cnt, (len(x), q))
            for _ in range(3):
                s = np.sort(rank, axis=1)
                again = (np.diff(s, axis=1) == 0).any(axis=1)
                rank[again] = rng.integers(0, cnt, (again.sum(), q))
        rank = np.sort(np.where(col < live[:, None], rank, 4 * cnt + 4 * col), axis=1)
        on = col < live[:, None]
        step = np.diff(rank, axis=1)
        merged = on[:, 1:] & (step == 1) & (rank[:, :-1] % 2 == 0)
        second = np.pad(merged, ((0, 0), (1, 0)))
        near = on[:, 1:] & (step * (scale / (cnt + 1)) < 58 * m) & ~second[:, :-1]
        alone = on & ~second & ~np.pad(merged, ((0, 0), (0, 1)))
        gap = (-np.expm1(np.log(rng.random((len(x), q))) / cnt) * scale).astype(np.int64)
        bits += near.sum(axis=1) + (alone * (1 + shift + golomb_bits(gap, m))).sum(axis=1)
        live = live - merged.sum(axis=1)
    return np.sort(bits + (trees - live) * (256 - zero_bits(n, height, jb, gw, gv)))


def capped(sample, cap):
    "The probability of meeting a cap, and the mean below it."
    ok = sample[sample <= cap]
    return (len(ok) / len(sample), ok.mean()) if len(ok) else (1e-9, cap)


def blocks(bits, chained, sponge):
    "Keccak calls that hash a string: 128 bytes a call after the first 160, or 167 in the framed sponge."
    by = (bits + 7) // 8
    if sponge:
        return (by + 173 + 32 * chained) // 167
    return max(1, -(-(by - (0 if chained else 32)) // 128))


def splits(size, arities):
    "The numbers of parts in the rounds that cut size terms down to one."
    out, i = [], 0
    while size > 1:
        a = arities[min(i, len(arities) - 1)] if arities else 2
        h = ceil(size / a)
        out.append(ceil(size / h))
        size, i = h, i + 1
    return out


def keccak_table(N, p, kap):
    "Committed bits, units and left operands by depth, for a Keccak layer on N calls."
    sch = numbers(p['sch'])
    back, fwd = sch[::2], sch[1::2]
    depth = max(fwd + [2 * b for b in back])
    ua, s, m31 = numbers(p.get('ua')), int(p['s']), int(p.get('m31', 0))
    units = math.prod(ua)
    per = ceil(N / units)
    lanes = [per * sum((15 if d <= f else 0) + (10 if d <= 2 * b else 0) for b, f in zip(back, fwd))
             + 5 * min(per, m31) * (1 if d & 1 else -1) * sum(d <= 2 * b for b in back) for d in range(1, depth + 1)]
    if not ua:
        return 1600 * N * len(back), 1, N, [ceil(64 * x / s) for x in lanes]
    up = int(p['up'])
    W = 8 * kap * sum(ceil(200 * len(back) * (per - ((per - 1) * units + h >= N)) / (kap // up))
                      for h in range(0, units, up))
    return W, units, per, [8 * ceil(x / (s // 8)) for x in lanes]


class Layer:
    "The bits that one layer sends, the Keccak calls that it leaves to the next, and counts of work."

    def __init__(self, g, layers, i, N):
        p = layers[i]
        I = lambda k, d=0: int(p.get(k, d))
        self.bits, self.work, self.calls, self.rounds = Counter(), Counter(), 0, 0
        lam, V = int(g['lam']), int(g['V'])
        last = i == len(layers) - 1
        s, L, D, k, k2, q, t, zk, sp = (I(x) for x in 's L D k k2 q t zk sp'.split())
        assert not I('jc'), 'two levels are not modelled'
        kap, k0 = L * D, k - zk * (q + 1)
        k1 = k0 // k2
        dz, vg = I('dz'), I('vg')
        sponge = int(g.get('spg', 0)) | I('fr')
        hn = 24 * bool(dz and int(layers[i + 1].get('ht', 0)))
        seeded, first = False, True

        def ground(thr, gx=1, p_ok=1.0):
            b, wp, wv = nonce(thr, V, gx, p_ok)
            self.bits['nonce'] += b
            self.work['P.grind'] += wp
            self.work['V.grind'] += wv
            self.rounds += 1

        def hide(bits, roots=0, field=0, public=False):
            "A hashed message: a digest, or a seed if it ends a seeded round."
            nonlocal first, seeded
            self.calls += blocks(bits + hn, seeded and (first or not sponge), sponge)
            first &= not seeded
            if seeded and roots:
                total = lam + (roots - 1).bit_length()
                sg = min(field, total - vg)
                self.bits['seed'] += sg
                self.work['P.kgrind'] += 2.0 ** (total - sg)
            else:
                seeded = False
                self.bits['digest'] += 256 - dz
                self.work['P.kgrind'] += 2.0**dz if dz else 0

        def post(name, count, field, roots, clear=False):
            if not last and not clear and (seeded or count > 3):
                return hide(count * field, roots, field)
            self.bits[name] += count * field
            if seeded:
                hide(count * field, roots, field)

        def challenge(field, bad):
            if not seeded:
                ground(threshold(lam, field, bad))

        def frobenius(name, field, arities):
            for a in splits(field, arities):
                post(name, a - 1, field, a - 1)
                challenge(field, 1)

        def rows(name, count, sent):
            if last:
                self.bits[name] += sent * L
            else:
                hide(count * L)

        ring = numbers(p.get('ra'))
        if i == 0:
            kc = int(g.get('kc', 1))
            W = (kc * int(g['nb']) * ceil(64 * int(g['nw']) / kap) + zk * sum(a - 1 for a in splits(kap, ring))) * kap
            operands = []
        else:
            W, units, per, operands = keccak_table(N, p, kap)
        r = ceil(ceil(W / kap) / (k0 // D)) + 4 * zk
        if not last:
            r = (r + 7) // 8 * 8
        dep = numbers(p['dep'])
        n = len(dep) * (2 if last else ARITY) ** dep[0]
        self.W, self.r, self.n, self.N = W, r, n, N
        if not last:
            cz = 0 if zk else dz
            self.bits['root'] += 256 - cz
            self.work['P.kgrind'] += 2.0**cz if cz else 0
        ground(I('thrpin'))
        rows('y0', t, t)
        if sp:
            ground(I('thrpin'))
            rows('z', k - 1, k - 1 - q)
        if i == 0:
            ground(threshold(lam, 128, int(g['deg'])))
            seeded = bool(vg)
            digits = numbers(g['ai']) + numbers(g['ab']) + [kc] * (kc > 1)
            for count, bad in [(62, 93)] + [(3 * a - 3, 3 * a - 3) for a in digits]:
                hide(128 * count, bad, 128)
                challenge(128, bad)
            self.bits['operand'] += 256
            if seeded:
                hide(256, 3 << (128 - kap), 128)
            challenge(kap, 2)
        else:
            ground(threshold(lam, s, 1 + (units > 1)))
            seeded = bool(vg)
            ua = [a for a in numbers(p.get('ua')) if a > 1]

            def unit(e):
                for a in ua:
                    post('unit', e * (a - 1), s, e * (a - 1))
                    challenge(s, e * (a - 1))

            unit(2)
            for d in range(len(operands), 0, -1):
                frobenius('frob', s, numbers(p.get('fa')))
                unit(3)
                m, arity, j = operands[d - 1], numbers(p.get('pa'), d - 1), 0
                while m > I('tail', 5):
                    h = ceil(m / (arity[min(j, len(arity) - 1)] if arity else 2))
                    a = ceil(m / h)
                    post('prod', 2 * a - 2, s, 2 * a - 2)
                    challenge(s, 2 * a - 2)
                    m, j = h, j + 1
                post('tail', m, s, m, clear=True)
                challenge(s, 1)
            if s > kap:
                challenge(kap, 1)
        frobenius('ring', kap, ring)
        hl = 2 * k1 - 1 + zk
        if last:
            self.bits['h'] += (2 * k1 - 1 - D) * L
        else:
            hide(hl * L, hl - 1 + I('sig0'), kap)
        challenge(kap, hl - 1 + I('sig0'))
        rows('y1', k2 * D, (k2 - 1) * D)
        ground(I('thrgam'))
        rows('z', (2 - sp) * (k - 1), (2 - sp) * (k - 1 - q))
        if last:
            gst, jb, gw, gv = I('gst'), I('jb'), I('gw'), I('gv')
            p_ok, mean = capped(path_bits(len(dep), dep[0], q, gst, jb, gw, gv), I('maxpath', 1 << 30))
            self.bits['paths'] += mean
            self.bits['positions'] += position_bits(n, q)
            self.bits['columns'] += q * r * L
            leaf = ceil((L + 7) // 8 * r / 88)
            again = q * (1 << (k - 1).bit_length()) / p_ok  # columns recomputed for each try at the cap
            self.work['P.leaf'] += (n + again) * leaf
            self.work['P.node'] += n + again
            self.work['P.sort'] += gst * 2 * (n >> jb)
            for h in range(jb + 1, dep[0] + 1):
                z = zero_bits(n, h, jb, gw, gv) * gst
                self.work['P.ground'] += ((n >> h) << z) - (n >> h)
                self.work['V.grind'] += min(q, n >> h) * (1 << z) * (z > 0)
        else:
            p_ok, _ = capped(node_counts(len(dep), dep[0], q), I('nodes'))
            column = blocks(r * L, not I('ns'), sponge)
            self.calls += blocks(256 * len(dep) + hn * (not zk), False, sponge) + I('nodes') + q * column
            self.work['P.keccak'] += n * (column + 1 / (ARITY - 1))
        ground(I('thrq'), I('gx', 1), p_ok)
        self.p_ok = p_ok
        planes = (L + 7) // 8
        self.work['P.encode'] += n * ceil(r / 64) * planes * planes * max(4, (k - 1).bit_length())
        self.work['P.sample'] += r * k * (k2 * D + (0 if I('mp') else t))
        self.work['V.sample'] += q * r * (k2 * D + (0 if I('mp') else t))
        self.work['V.pin'] += t * t / 64 + q * (t + k)
        if i == 0:
            grid = math.prod(numbers(g['ai'])) * math.prod(numbers(g['ab']))
            self.work['P.program'] += 1
            self.work['P.grid'] += grid * sum(numbers(g['ai'])[:1])
            self.work['V.program'] += 1
        else:
            states = len(numbers(p['sch'])) // 2
            gates = sum(operands) * units
            self.work['P.gates'] += gates
            self.work['P.units'] += gates * sum(a - 1 for a in ua)
            self.work['V.gates'] += sum(operands)
            self.work['V.calls'] += N
            self.work['V.symbols'] += per * states * units // max(1, I('up', 1))


# Seconds on one core for each count of work, fitted by calibrate.py. P.keccak and P.kgrind are for 24 rounds.
COST = {}


def load_costs(path):
    for line in open(path):
        if line[0] != '#':
            k, v = line.split()
            COST[k] = float(v)


def seconds(work, rounds):
    out = {'P': 0.0, 'V': 0.0}
    for k, v in work.items():
        out[k[0]] += v * COST.get(k, 0) * (rounds / 24 if k in ('P.keccak', 'P.kgrind') else 1)
    return out['P'] + out['V'], out['V']  # the prover runs the verifier on its own proof


def run(text):
    g, layers = parse(text)
    out, N = [], None
    for i in range(len(layers)):
        out.append(Layer(g, layers, i, N))
        N = out[-1].calls
    return g, out


def length(layers, exports=0):
    "Mean bytes: one bit for the salt, and half a byte of padding."
    return exports + (1 + sum(sum(y.bits.values()) for y in layers)) / 8 + 0.5


if __name__ == '__main__':
    import os
    g, layers = run(open(sys.argv[1]).read())
    load_costs(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'costs.txt'))
    for i, y in enumerate(layers):
        print(f'layer {i}: calls in {y.N}, rows {y.r}, columns 2^{log2(y.n):.2f}, cap met {y.p_ok:.2f}, bytes',
              ' '.join(f'{k} {v / 8:.1f}' for k, v in sorted(y.bits.items())))
    work = sum((y.work for y in layers), Counter())
    p, v = seconds(work, int(g['R']))
    print(f'bytes {length(layers, int(sys.argv[2]) if sys.argv[2:] else 0):.0f}, prover {p:.1f} s, '
          f'verifier {1e3 * v:.0f} ms, grinding 2^{log2(work["P.grind"]):.2f}')
