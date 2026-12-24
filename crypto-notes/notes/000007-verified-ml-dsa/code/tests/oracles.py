#!/usr/bin/env python3
"""oracles.py WORK: answers that SHAKE never gives. Each loop bound and each test is reached and just missed; the generated C and the binary must show the events of ../ref.
oracles.py lines: the calls of up to 100 attempts as test vectors for the transcription: entry, inputs, reply (- if a stream runs out), the changed answers."""
from rig import *
import mldsa as F, numpy as np
rule = [None]
def xof(d, x, n):
    r = rule[0] and rule[0](d, x, n)
    return shake(d, x, n) if r is None else r[:n]
F.xof = xof
class Kept(Py):      # the reference, which answers a second pass over the same calls from memory
    kept, n = [], 0
    def call(s, *c):
        if s.n == len(s.kept): s.kept.append(super().call(*c))
        s.n += 1; return s.kept[s.n - 1]
k, l, G1, G2, B, OM, TAU, CT, SB, Q, ZP = F.K, F.L, F.GAMMA1, F.GAMMA2, F.BETA, F.OMEGA, F.TAU, F.CT_LEN, F.BALL_BYTES - 8, F.Q, 32 * ZB; G = (Q - 1) // (2 * G2); I0 = 256 - TAU
def cases(P):
    """(name, rule for the oracle, call, expected outcome: the byte of verify, or length of the reply and number of reveals)"""
    R = Rng('oracles')
    def ntt(good, last, at):      # good triples in all, at the end of the stream or at its start
        ok, no = R(2) + b'\x12', b'\xff\xff\x7f'; t = [no] * (336 - good) + [ok] * good if last else [ok] * good + [no] * (336 - good)
        return lambda d, x, n: b''.join(t) if d == 'shake128' and x[32:] == at else None
    xi = R(32); pk, sk = keygen(P, xi); M, rnd = R(40), R(32); s = sign(P, sk, M, rnd); K = ('keygen', E, E, E, xi); V = lambda p, x, m=M: ('verify', p, m, x, E)
    S = lambda e, key=sk: (e, E, M, key, rnd); good, short = (len(pk), k + l + 2), (0, k + l + 1); ball = lambda d, x, n: len(x) == CT and n == SB + 8; both = ('sign', 'quick')
    for at in (b'\0\0', bytes([l - 1, k - 1])):
        for last in (0, 1):
            for g, full in ((256, 1), (255, 0), (0, 0), (336, 1)):
                f = ntt(g, last, at); n = f'ExpandA {g} {at.hex()} {last}'; yield (n, f, K, good if full else short); yield (n, f, V(pk, s), 0)
                for e in both: yield (n, f, S(e), None if full else (0, 1))
    edge = lambda v: lambda d, x, n: b''.join(w.to_bytes(3, 'little') for w in v) * 336 if d == 'shake128' else None
    for v in ([Q - 1], [Q - 1 + 2**23], [Q, Q - 1, 0, 1, 2]): yield (f'ExpandA values {v}', edge(v), K, good); yield (f'ExpandA values {v}', edge(v), S('sign'), None)
    for e in both: yield ('ExpandA q, on mu', edge([Q]), (e + '_mu', E, R(64), sk, rnd), (0, 1))
    yield ('ExpandA q', edge([Q]), K, short); a = 8 if F.ETA == 4 else 14; no = bytes([17 * (a + 1)])      # a is the largest half that is accepted
    for r in (0, k + l - 1):
        for name, t, full in (('256 low', b'\xff' * 256 + bytes([240 + a]) * 256, 1), ('255', b'\xff' * 257 + bytes([240 + a]) * 255, 0), ('last high', no * 384 + bytes([16 * a]) * 128, 1), ('odd end', b'\xf0' + b'\x12' * 511, 1),
                              ('255 odd', no * 384 + b'\xf0' + bytes([a]) * 127, 0), ('none', no * 512, 0), ('all', R(512), 1), ('each byte', bytes(range(256)) * 2, None)):
            yield (f'ExpandS {r} {name}', lambda d, x, n: t if n == 512 and x[64] == r else None, K, None if full is None else good if full else short)
    for name, t, full in (('tau at the end', b'\xff' * (SB - TAU) + bytes(TAU), 1), ('tau - 1', b'\xff' * (SB - TAU + 1) + bytes(TAU - 1), 0), ('none', b'\xff' * SB, 0), ('j = i', bytes(range(I0, 256)).ljust(SB, b'\0'), 1),
                          ('j = i + 1', bytes(range(I0 + 1, 256)).ljust(SB, b'\xff'), 0), ('255 last', bytes(TAU - 1).ljust(SB, b'\xff'), 1), ('one place', b'\7' * SB, 1)):
        for sg in (bytes(8), b'\xff' * 8, R(8)):
            f = lambda d, x, n: sg + t if ball(d, x, n) else None
            yield (f'SampleInBall {name}', f, S('sign'), None if full else lambda a: a[1:] == [('reveal', [2]), ('reply', E, E)]); yield (f'SampleInBall {name}', f, S('quick'), None if full else (0, 2))
            rule[0] = f; x = sign(P, sk, M, rnd); rule[0] = None; yield (f'SampleInBall {name}', f, V(pk, x if full else s), int(full))
    poly = lambda *y: F.pack(G1 - np.array(list(y) + [0] * (256 - len(y))), ZB); zero, top = poly(), poly(G1); count = lambda x: x[64] + 256 * x[65]
    masks = lambda f: lambda d, x, n: (f(count(x)) or zero) if n == ZP and len(x) == 66 else None; join = lambda *fs: lambda d, x, n: next((r for f in fs if (r := f(d, x, n)) is not None), None)
    for p in (0, 1, 255 // l, 255 // l + 1, 1022, 1023, 1024):      # masks that fail before the attempt p; then y = 0
        for e in both: yield (f'{p} attempts fail', masks(lambda c: top if c < l * p else None), S(e), (lambda a: len(a[-1][1]) == 0) if p == 1024 else None)
    key = lambda t0, s=0: sk[:128] + F.pack(np.full((k + l, 256), F.ETA - s), F.S_BITS) + F.pack(4096 - t0, 13); T0 = np.zeros((k, 256), int); z = key(T0)      # s = 0, so z = y
    mat = lambda f: lambda d, x, n: f(x[33], x[32]).to_bytes(3, 'little') * 336 if d == 'shake128' else None; null = mat(lambda r, c: 0)
    steps = lambda e, n, b: (len(s), {'sign': 5 + n, 'quick': 7 + b * n}[e])      # n attempts fail, each with b reveals in the quick form
    for v in (G1 - B, G1 - B - 1, -G1 + B + 1, -G1 + B):
        for c, j in ((0, 0), (l - 1, 255)):
            for e in both: yield (f'z = {v} at {c} {j}', join(null, masks(lambda n: poly(*[0] * j, v) if n == c else None)), S(e, z), steps(e, abs(v) >= G1 - B, 3))
    yield ('c short, all tests pass', join(null, masks(lambda n: None), lambda d, x, n: b'\xff' * n if ball(d, x, n) else None), S('sign', z), lambda a: a[1:] == [('reveal', [2]), ('reply', E, E)])
    def wide(w, rows=None):       # w = 64 y0 + y1 in the given rows, for the first attempt
        w = np.array(list(w) + [0] * (256 - len(w))); w = F.mod_pm(w, Q)
        return join(mat(lambda r, c: (64, 1)[c] if c < 2 and (rows is None or r in rows) else 0), masks(lambda n: poly(*(w // 64, w % 64)[n]) if n < 2 else None))
    inside = [2 * G2 * j + d for j in range(G) for d in (G2 - B - 1, -G2 + B + 1 + (j == 0), 0, 1, -1)]
    for e in both:
        yield ('all cells, inside', wide(inside), S(e, z), steps(e, 0, 2))
        for j in range(G + 1):
            for d in (G2 - B, -G2 + B, -G2 + B + 1, G2, G2 + 1, -G2, -G2 + 1, -G2 - B - 2, -G2 - B - 3, -B) if j in (0, 1, G - 1, G) else (G2 - B, -G2 + B): yield (f'w = {j} cells + {d}', wide([0] * (255 * (j % 2)) + [2 * G2 * j + d], (j % k,)), S(e, z), None)
    fixed = lambda d, x, n: bytes(8) + bytes(range(I0, 256)).ljust(SB, b'\0') if ball(d, x, n) else None      # c is 1 from I0 on
    first = shake('shake256', shake('shake256', z[64:128] + M, 64) + bytes(32 * k * F.W_BITS), CT)      # for w1 = 0
    for d, j, sg in np.ndindex(2, 6, 2) if TAU * 4096 > G2 else ():      # c t0 at its bound in the place j - 1 alone
        t0 = T0.copy(); t0[k - 1, j:j + TAU] = G2 // TAU; t0[k - 1, j] += G2 % TAU + d - 1; t0 *= 1 - 2 * sg
        yield ('c t0 in one place', join(lambda d, x, n: fixed(d, x, n) if x == first else None, wide([])), S('quick', key(t0)), lambda a, d=d: [x[1] for x in a[2:5]] == [[1], [1], [1 - d]])
    for n in (OM - 1, OM, OM + 1):      # n hints, one of them in the last place
        t0 = T0.copy(); t0[:, 0] = 4000; m = -(-n // k); t0[0, TAU - (k * m - n)] = -4000      # m hints in each row, fewer in the first
        for e in both: yield (f'{n} hints', join(fixed, wide([0] * (256 - m) + [G2 - B - 5] * m)), S(e, key(t0)), steps(e, n > OM, 4))
        t0 = T0.copy(); t0[:, TAU] = -4000; t0[k - 1, k * m - n] = 4000      # the same from the first place on
        for e in both: yield (f'{n} hints, first place', join(fixed, wide([G2 - B - 5] * m)), S(e, key(t0)), steps(e, n > OM, 4))
    for sg in (1, -1):      # r0 + c t0 at a border of its cell, in the last place, through each of eight places in t0
        for d, j in np.ndindex(3, 8):
            t0 = T0.copy(); t0[k - 1, j] = sg * (B + d)
            for e in both: yield (f'hint at a border {sg} {d}', join(fixed, wide([0] * 255 + [2 * G2 + sg * (G2 - B - 1)], (k - 1,))), S(e, key(t0)), steps(e, 0, 0))
    for i in range(30):
        t0 = np.array(list(R(256 * k))).reshape(k, 256) * 32 - 4080
        for e in both: yield (f'hints {i}', wide([G2 - B - 9] * (2 * OM // k - 8 + i)), S(e, key(t0)), None)
    for v in (G2 - 1, G2, -G2 + 1, -G2):      # c t0 at its bound, where this can be
        if G2 <= 4095 * TAU:
            for r in (0, k - 1):
                t0 = T0.copy(); t0[r, :TAU] = v // TAU; t0[r, 0] += v - TAU * (v // TAU)
                for e in both: yield (f'c t0 = {v}', join(fixed, null), S(e, key(t0)), None); yield (f'c t0 = {v}, first place', join(fixed, null), S(e, key(-np.roll(t0, 1, 1))), None)
    for v in (F.ETA, F.ETA - 2**F.S_BITS + 1):      # c s at its largest
        for sg in (bytes(8), b'\xff' * 8):
            for e in both: yield (f's = {v}', lambda d, x, n: sg + fixed(d, x, n)[8:] if ball(d, x, n) else None, S(e, key(T0, v)), None)
    for r in (0, l - 1, k - 1):      # s = 1, so c s2 is tau in the last place and -tau in the first
        for d in (0, 1):
            for e in both: yield (f'w - c s2 in row {r}, first place', join(fixed, wide([G2 - B - TAU - 1 + d], (r,))), S(e, key(T0, 1)), steps(e, d, 2))
            for e in both: yield (f'w - c s2 in row {r}', join(fixed, wide([0] * 255 + [G2 - B + TAU - 1 + d], (r,))), S(e, key(T0, 1)), steps(e, d, 2))
    for w in ([0] * 255 + [2 * G2 * (G - 1) + G2 - 1], [2 * G2 * (G - 1) - G2 + 1]):      # w next to a border of its cell, and c s2 = ±beta brings it inside
        for e in both: yield ('w next to a border', join(fixed, wide(w, (k - 1,))), S(e, key(T0, F.ETA)), steps(e, 0, 0))
    p0 = R(32) + bytes(320 * k); Z0 = np.zeros((l, 256), int)      # under t1 = 0
    made = lambda w, h, zz, m=M, y=None: shake('shake256', mu(p0, m) + F.pack(F.use_hint(h, w % Q), F.W_BITS), CT) + F.pack(G1 - zz, ZB) + (y or F.hint_pack(h))
    vals = [2 * G2 * j + d for j in range(G + 1) for d in (0, 1, -1, G2, G2 + 1, -G2)]
    for a in range(0, len(vals), OM):
        for hb, way in ((0, 1), (1, 1), (1, -1)):      # from the first place, or from the last
            w = F.mod_pm(np.array((vals[a:a + OM] + [0] * 256)[:256][::way]), Q); zz = Z0.copy(); zz[0], zz[1] = w // 64, w % 64; h = T0.copy(); h[k - 1, ::way][:len(vals[a:a + OM])] = hb
            yield (f'UseHint {a} {hb}', mat(lambda r, c: (64, 1)[c] if c < 2 else 0), V(p0, made(np.tile(w, (k, 1)), h, zz)), 1)
    for v in (G1 - B - 1, G1 - B, -G1 + B + 1, -G1 + B):
        for c, j in ((0, 0), (l - 1, 255)): zz = Z0.copy(); zz[c, j] = v; yield (f'verify z = {v}', null, V(p0, made(T0, T0, zz)), int(abs(v) < G1 - B))
    h = T0.copy(); h[0, :2] = 1
    for n in (1, 2, OM + 1): yield (f'last count {n}', None, V(p0, made(T0, h, Z0)[:-1] + bytes([n])), int(n == 2))
    for n in (OM - 1, OM, OM + 1):      # these hold for any A and c
        h = T0.copy(); h[-1, :n] = 1; x = made(T0, h, Z0, y=bytes(range(n))[:OM].ljust(OM, b'\0') + bytes(k - 1) + bytes([n])); yield (f'weight {n}', None, V(p0, x), int(n <= OM))
        if n < OM: yield ('last place not zero', None, V(p0, x[:-k - 1] + b'\1' + x[-k:]), 0)
        yield ('A short', ntt(255, 0, b'\1\1'), V(p0, x), 0); yield ('c short', lambda d, u, m: b'\xff' * m if ball(d, u, m) else None, V(p0, x), 0)
        for i in (0, 31, CT // 2, CT - 1): yield (f'byte {i} of c~', None, V(p0, x[:i] + bytes([x[i] ^ 1]) + x[i + 1:]), 0)
    for name, rw, y in (('counts go back', {0: [3, 5], 2: [5]}, bytes([3, 5]).ljust(OM, b'\0') + bytes([2, 1] + [2] * (k - 2))), ('count omega + 1', {0: list(range(OM)) + [OM + 1]}, bytes(range(OM)) + bytes([OM + 1]) * k),
                        ('count omega + 1 in the last row', {0: list(range(OM - 9)), k - 1: list(range(9)) + [OM - 9]}, bytes([*range(OM - 9), *range(9)] + [OM - 9] * (k - 1) + [OM + 1]))):
        h = T0.copy()
        for i, r in rw.items(): h[i, r] = 1
        yield (name, None, V(p0, made(T0, h, Z0, y=y)), 0)
    for m in (E, b'\0'):
        yield (f"M' of {len(m)} bytes", None, V(p0, made(T0, T0, Z0, m), m), int(SET != 87 or m != E))
        for e in both: yield (f"M' of {len(m)} bytes", None, (e, E, m, sk, rnd), (0, 0) if SET == 87 and m == E else None)
def wrong(I):
    """The cases in which I differs from the reference or from the expected outcome, and None for each other case."""
    P = Kept()
    for name, f, c, want in cases(P):
        rule[0] = f; a, b = I.call(*c), P.call(*c); rule[0] = None
        got = a[-1][1][0] if c[0] == 'verify' else (len(a[-1][1]), len(a) - 1)
        yield None if a == b and (want is None or got == want or callable(want) and want(a)) else f'{name}, {c[0]}'
def lines():
    P = Py()
    for _, f, c, _ in cases(P):
        seen = {}
        def noted(d, x, n):
            if f and (r := f(d, x, n)) is not None: seen[d, x] = r; return r
        rule[0] = noted; a = P.call(*c); y = a[-1][1] + a[-1][2]
        if c[0] == 'verify' and not F.refused(c[2]) and F.hint_unpack(c[3][HZ:]) is not None and (F.expand_a(c[1][:32]) is None or F.sample_in_ball(c[3][:CT]) is None): y = E
        rule[0] = None
        if c[0] in ('keygen', 'sign', 'sign_mu', 'verify') and len(a) < 100: print('dsa-odd', SET, c[0], *map(hx, (*c[1:], y)), *[f'{d}:{x.hex()}:{r[:1024].hex()}' for (d, x), r in seen.items()])
if __name__ == '__main__':
    if sys.argv[1] == 'lines': sys.exit(lines())
    W, bad = f'{sys.argv[1]}/oracles/{SET}', 0
    for name, so in (('generated C', rigged_c(W + '/c')), ('binary', rigged_binary(W + '/bin'))):
        r = list(wrong(Lib(so, xof))); w = [x for x in r if x]; bad += len(w); print(f'oracles {SET} {name}: {len(r)} calls, {len(w)} wrong', *w[:3], sep='; ', flush=True)
    sys.exit(bad > 0)
