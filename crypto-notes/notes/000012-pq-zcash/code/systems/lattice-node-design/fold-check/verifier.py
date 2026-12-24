#!/usr/bin/env python3
"""The checks Ver of Appendix G, Section 3, written from the text, against the recorded circuit.

Reads the output of "tables cases". For each case it recomputes, from the free cells alone, what every remaining
constraint leaves over, and compares that with the value in the tables. Weights are tabulated row by row from the
table of links and extended by brute force. At random cells, where the outputs of the permutations are left free
and their inputs are compared, agreement tests identities of polynomials of low degree. At the cells of an honest
proof every check must also give 0."""
import contextlib, io, os, runpy, sys
from collections import defaultdict
from math import comb

with contextlib.redirect_stdout(io.StringIO()):
    _c = runpy.run_path(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'node', 'poseidon_constants.py'))
p, RC, MDS = _c['p'], _c['RC'], _c['M']
UNIT = pow(2, -256, p)  # an element is its word times this unit
n, K, CAP, T5 = 2048, 31, 170, p // 5**96
LABELS = ('REC EVAL NORM NUR PROJ BOOL PRE PLINK YLINK Z MSG SLINK OPEN SETY APP REG1 REG2 REGB FIN1 FIN2 ZBITS CBITS FOLDU FOLDV '
          'OUT VK FLAG CANON NLINK NPRE RM TB TS T1 TI TO MODE ID CNT U0 TAU UV ONE PIN LC').split()
# Columns: 0-3 bytes of z_0, z_1; 4-9 stage; 10-17 wires; 18-21 P; 22-27 sets; 28 Nm; 29 Q; 30 Y.
MASKED = {0: 4, 1: 5, 2: 7, 3: 8, 4: 6, 5: 9, 12: 10, 13: 11, 14: 12, 16: 13, 17: 14, 18: 15, 19: 16, 20: 17, 21: 24}  # lane: column, if mb = 1
DIGITS, MK = (0, 2, 1, 3, 22, 23), 25
MSG, HEADER, SHIFT, MOVED, SELECT, PADS = 7680, 7776, 7808, 7862, 7880, 7920  # places in G1
OPENINGS = [(0, c) for c in range(6)] + [(1, c) for c in (0, 1, 4, 5)] + [(2, c) for c in (2, 3)]  # (point, set column)
POINT = (33, 35, 34)
COEF = ('O0 R0O0 O1 K1 N M0 M1 U0 tO1 tR1O1 tO0O1 tL0 k2 sL0 sR0 sL1 sR1 P00 P01 P02 P03 P10 P11 P12 P13 P14 P15 P16 '
        'wL vL wR vR wO U1 FL').split()
place = lambda k: 50 + k if k < 14 else 100 + k if k < 28 else (36, 37, 43, 44, 45, 46, 47)[k - 28]  # among the 128 messages

dot = lambda a, b: sum(x * y for x, y in zip(a, b)) % p
powers = lambda x, m: [pow(x, i, p) for i in range(m)] if m < 3 else _powers(x, m)
at = lambda c, x: dot(c, powers(x, len(c)))


def _powers(x, m):
    o = [1]
    while len(o) < m:
        o.append(o[-1] * x % p)
    return o


def eq_table(r):
    t = [1]
    for x in r:
        t = [a * (1 - x) % p for a in t] + [a * x % p for a in t]
    return t


def eq(a, b):
    o = 1
    for x, y in zip(a, b):
        o = o * (x * y + (1 - x) * (1 - y)) % p
    return o


def permute(s, one=1):
    for r in range(64):
        s = [(x + c * one) % p for x, c in zip(s, RC[5 * r:])]
        s = [pow(x, 5, p) if i == 0 or r < 4 or r > 59 else x for i, x in enumerate(s)]
        s = [dot(m, s) for m in MDS]
    return s


class Permutations:
    """The circuit's permutations in order. Each call compares the input with the circuit's, and returns the circuit's output.
    At random cells that output is free. In an honest case it must be Poseidon's."""
    def __init__(self, listed, honest):
        self.listed, self.honest, self.bad = iter(listed), honest, 0

    def __call__(self, s, one=1):
        x = next(self.listed)
        out = [dot(m, x[6:]) for m in MDS]
        self.bad += x[:6] != [(a + c * one) % p for a, c in zip(s, RC)] + [one % p] or self.honest and out != permute(s, one)
        return out


class Sponge:
    def __init__(self, s, perm):
        self.s, self.o, self.perm = list(s), 0, perm

    def absorb(self, x):
        for b in range(0, len(x), 4):
            self.s = self.perm([a + c for a, c in zip(self.s, (x[b:b + 4] + [0] * 4)[:4] + [0])])
        self.o = 0

    def absorb_if(self, bit, *digests):
        """The circuit always runs these permutations, and keeps their result if the bit is 1."""
        old = self.s
        for x in digests:
            self.absorb([bit * y for y in x])
        self.s = self.s if bit else old

    def squeeze(self):
        if self.o == 4:
            self.s, self.o = self.perm(self.s), 0
        self.o += 1
        return self.s[self.o - 1]


def pack(t):
    """64 unreduced coefficients to the 11 words of a digest."""
    h = [t[j] - t[j + 32] for j in range(32)] + [0]
    return [(h[3 * j] + 2**81 * h[3 * j + 1] + 2**162 * h[3 * j + 2]) % p for j in range(11)]


def roots():
    """The root of X^64 + 1 that belongs to each slot."""
    psi, a, k, l = pow(5, (p - 1) // 128, p), [0, 1] + [0] * 62, 1, 32
    while l:
        for s in range(0, 64, 2 * l):
            z = pow(psi, int(format(k, '06b')[::-1], 2), p)
            k += 1
            for j in range(s, s + l):
                a[j], a[j + l] = (a[j] + z * a[j + l]) % p, (a[j] - z * a[j + l]) % p
        l //= 2
    assert len(set(a)) == 64 and all(pow(x, 64, p) == p - 1 for x in a)
    return [powers(x, 64) for x in a]


ROOTS = roots()
slots = lambda a: [dot(a, w) for w in ROOTS]


def sumcheck(sponge, claim, degree, rounds, wires, shifts, extra=lambda b: []):
    point = []
    for b in range(rounds):
        sent = [next(wires) for _ in range(degree)]
        c = [sent[0], (claim - sent[0] - sum(sent)) % p] + sent[1:]
        sponge.absorb(sent + extra(b))
        point.append((sponge.squeeze() + shifts[b]) % p)
        claim = at(c, point[-1])
    return claim, point


def row_summand(cfg, G1, U, V, lam, bstar, sc, gx, r, x, eta, alpha, g, tau2, zeta):
    """The claimed sum of the row sumcheck, and its summand at r. A term is a table of weights times at most two row forms."""
    ms = G1[MSG:MSG + 128]
    mb, f = ms[42], (ms[31], ms[95])
    nb, k, t = 1 - mb, {c: ms[place(i)] for i, c in enumerate(COEF)}, G1[SELECT:SELECT + 40]
    er, e, gp = eq_table(r), powers(eta, 6144), powers(g, 20)
    lamJ, lamN = (f[0], mb + nb * f[1]), nb - sum(t[i] for i in range(40) if cfg['luse'][i] & 16)
    theta = [dot(er, [comb(i, m) for i in range(n)]) for m in range(4)]
    byte = lambda j, h: at(V[j][32 * h:32 * h + 32], 256) * UNIT % p
    hexa = lambda j: at(V[j], 16) * UNIT % p
    E = [hexa(MASKED[s]) if mb and s in MASKED else 0 if mb else
         (byte(4 + s // 2, s % 2) - dot(G1[PADS + 4 * s:PADS + 4 * s + 4], theta)) % p for s in range(28)]
    if mb:
        z = [[sum(16**i * V[j][u] for i, j in enumerate(DIGITS)) % p for u in range(64)], [0] * 64]
    else:
        z = [[(V[2 * J][u] + 256 * V[2 * J + 1][u]) % p for u in range(64)] for J in (0, 1)]
    W, form, claim = defaultdict(lambda: [0] * n), {}, defaultdict(int)  # keyed by (power of g, name of the form)

    def term(power, name, value, weights):
        form[power, name] = value % p
        for i, w in weights:
            W[power, name][i] += w
    rows = lambda w: enumerate(w)
    ones = [1] * n

    # power 0: the tables on the assignment
    a = E + V[29] + [ti * E[15] for ti in t]
    for l, (rule, col, w) in enumerate(cfg['lanes']):
        a.append(t[rule] * free_lane(cfg, l, V, z, e, G1[HEADER + 1]) if rule < 40 else 0)
    term(0, 'tables', dot(lam, a), rows(ones))
    claim[0] = at(sc[:7], alpha)
    # powers 1 to 4: the children's wiring and key claims
    erJ = [eq_table(ms[64 * J:64 * J + 11]) for J in (0, 1)]
    for J in (0, 1):
        rho = ms[64 * J + 27]
        term(1 + J, 'wiring', f[J] * at(lam, rho), rows(erJ[J]))
        claim[1 + J] = f[J] * at(sc[7 + 7 * J:14 + 7 * J], alpha)
        term(3 + J, 'key', f[J] * at(bstar, rho), rows(erJ[J]))
        claim[3 + J] = f[J] * ms[64 * J + 29]
    # power 5: the links
    lane = lambda s, first, count, exp, w: term(5, ('lane', s), E[s], ((i, w * e[exp + 2 * (i - first)]) for i in range(first, first + count)))
    listed = lambda j, exp, w: w * dot(U[j], e[exp:exp + 256])

    def words(j, first, exp, w, last=256):  # 256 words of a bit column, four rows each
        term(5, ('bits', j), at(V[j], 2) * UNIT, ((first + i, w * e[exp + i // 4] * 2**(64 * (i % 4))) for i in range(4 * last)))

    def digest(j, half, exp, w):
        for h in (0, 1):
            term(5, ('pre', j, h), dot(bstar[32 * h:], e[:32]) * dot(V[j][32 * h:], e[:32]), ((1024 * half + i, -w * e[exp]) for i in range(1024)))
    for s in (0, 1):
        lane(12 + s, 0, 1024, s, 1)
        lane(12 + s, 1024, 64, 2560 + s, 1)
    for J in (0, 1):
        o, P = 1024 * J, 18 + 2 * J
        if not mb:
            claim[5] += listed(2 * J, o, f[J]) + listed(2 * J + 1, o, 256 * f[J])                        # REC
        words(P + 1, 0, o + 256, -lamJ[J])                                                             # Y
        term(5, ('z', J), dot(z[J], e), ((i, -f[J] * e[o + 512] * w) for i, w in rows(erJ[J])))         # EVAL
        for h, stride in ((0, 4), (1, 9)):                                                             # Z
            y = powers(pow(ms[64 * J + 30], stride, p), 136)
            term(5, ('zeta', h), dot(V[29][32 * h:], e[:32]), ((zeta_row(J, j), -e[o + 576 + 32 * h] * y[j]) for j in range(136)))
        for i in range(4):                                                                             # PRE
            digest(P + i // 2, i % 2, o + 704 + 64 * i, lamJ[J])
        m = [0 if i in (48, 49) else 1 if (J, i) == (0, 32) else ms[64 * J + i] for i in range(64)]
        claim[5] += dot(m, e[o + 960:])                                                                # MSG
        term(5, ('zz', J), dot(z[J], z[J]), ((i, -e[o + 1008]) for i in range(n)))                      # NORM
        for i, (col, first, exp) in enumerate(((P, 0, 0), (P, 1024, 256), (P + 1, 1024, 768))):        # PLINK
            words(col, first, 2048 * (J + 1) + exp, lamJ[J])
            claim[5] += listed(4 + 3 * J + i, 2048 * (J + 1) + exp, lamJ[J])
        exp, w, FL, M = 2048 * (J + 1) + 1024, f[J] * (1 - k['U%d' % J]), k['FL'], k['M%d' % J]        # SLINK
        for s in (0, 1):
            if not mb:
                lane(6 * J + 2 + s, 1280, 128, exp + s, w * (1 - FL + M))
                lane(6 * J + 2 + s, 1408, 128, exp + 256 + s, w * (1 - M))
            elif J == 0:
                lane(2 + s, 1280, 256, exp + s, f[0])
        if not mb:
            claim[5] += listed(22 + 2 * J, exp, w * (1 - FL)) + listed(23 + 2 * J, exp, w * M) + listed(23 + 2 * J, exp + 256, w * (1 - M))
        top = sum(V[j][u] for j in (P, P + 1) for u in (62, 63))                                       # CANON
        term(5, ('top', J), top, ((i, lamJ[J] * e[2688]) for i in range(3, n, 4)))
    if mb:
        claim[5] += listed(0, 0, f[0]) + listed(1, 0, 256 * f[0]) + sum(listed(DIGITS[i], 0, 16**i) for i in (1, 3, 4, 5))
        claim[5] += listed(26, 3072, 1) + listed(27, 3328, 1)
    setcol = lambda power, c, y, w: [term(power, ('set', c, s), byte(22 + c, s), ((i, w * v) for i, v in rows(powers(y, 2 * n)[s::2]))) for s in (0, 1)]
    for i, (point, c) in enumerate(OPENINGS):                                                          # OPEN
        setcol(5, c, ms[POINT[point]], -nb * e[640 + i])
    for h in (0, 1):
        digest(28, h, 2560 + 64 * h, lamN)                                                             # NPRE
        words(28, 1024 * h, 5632 + 256 * h, lamN)                                                      # NLINK
        claim[5] += listed(26 + h, 5632 + 256 * h, lamN)
    term(5, 'sign', V[28][62], ((i, -lamN * e[5632 + i // 4] * 2**255 * UNIT) for i in range(3, n, 4)))
    term(5, 'top N', V[28][62] * (62 - sum(V[28][:62])) + V[28][63], ((i, lamN * e[2688]) for i in range(3, n, 4)))
    # power 6: the shortness test
    width = 56 if mb else 36
    term(6, 'Y', at(V[30][:width - 1], 2) - 2**(width - 1) * V[30][width - 1], rows(e[:n]))
    if mb:
        term(6, 'mk', hexa(MK), ((i, -e[i]) for i in range(n - 1)))
        term(6, 'z0', dot(z[0], e), ((i, -e[64 * (i % 2)] * zeta[i >> 1 & 31] * zeta[32 + (i >> 6)]) for i in range(n)))
    else:
        for J in (0, 1):
            term(6, ('z', J), dot(z[J], e), ((i, -e[64 * (i % 4)] * zeta[i >> 2 & 31] * zeta[32 + 16 * J + (i >> 7)]) for i in range(n)))
    # powers 7 to 9 and 13 to 19: values of the sets at eta
    for i in range(3):
        for c, power, sent in ((0, 7 + i, 21 + i), (1, 13 + i, 25 + i)):
            w = 1 if i == 2 else nb
            setcol(power, 2 * i + c, eta, w)
            claim[power] = w * sc[sent]
    for i, (c, s) in enumerate(((0, 0), (0, 1), (2, 0), (2, 1))):
        term(16 + i, 'half', byte(22 + c, s), ((j, nb * e[j]) for j in range(n)))
        claim[16 + i] = nb * sc[28 + i]
    # power 10: bits
    bit = sum(e[128 * j + 2 * u] * V[c][u] * (V[c][u] - 1) for j, c in enumerate((18, 19, 20, 21, 28, 29, 30)) for u in range(64 if c < 30 else width))
    term(10, 'bits', bit, rows(powers(tau2, n)))
    # powers 11 and 12: the masks
    half = pow(2, -1, p)
    for s in (0, 1):
        term(11, ('gm', s), E[20 + s], ((1984 + 4 * b + i, pow(x[b], 2 * i + 1 + s, p) - half) for b in range(15) for i in range(3)))
    claim[11] = gx
    term(12, 'a0', E[14], rows(ones))
    term(12, 'a1', E[20] + er[-1] * E[21], [(n - 1, 1)])
    claim[12] = sc[24]
    return (sum(gp[i] * c for i, c in claim.items()) % p,
            lambda: sum(gp[key[0]] * dot(er, w) * form[key] for key, w in W.items()) % p)


zeta_row = lambda J, j: 512 + 128 * J + j if j < 128 else 768 + 8 * J + j - 128


def free_lane(cfg, l, V, z, e, ph):
    rule, col, w = cfg['lanes'][l]
    if not (cfg['stock'] and 0 <= l - cfg['k0'] < 6):
        return dot(w, V[18 + col if col < 4 else 24 + col])
    X, x0, k = V[18] + V[20] + V[28][:17], V[19] + V[21] + V[28][17:34], z[0] + z[1] + V[28][34:51]  # Appendix D, the Keccak step
    w, X1 = 1 + ph * (e[24] - 1), dot(X[:144], e)
    return (2 * dot(X, e) - dot(x0, e) + 4 * dot(k, e) - 2 * w * (V[28][55] + w * dot(V[28][51:55], e[::24])), X1, e[1] * X1,
            ph * e[48] * X[47] + (1 - ph) * e[120] * X[119], e[128] * dot(V[29][:17], e), at(X[:144], 2))[l - cfg['k0']] % p


def set_identities(ms, sc, eta, tau):
    k = {c: ms[place(i)] for i, c in enumerate(COEF)}
    L0, R0, O0 = sc[21:24]
    hi = lambda i, w, v: w * sc[21 + i] + (1 - w + v * pow(eta, 4096, p)) * sc[25 + i]
    L1, R1, O1 = hi(0, k['wL'], k['vL']), hi(1, k['wR'], k['vR']), hi(2, k['wO'], k['wO'])
    u0, v0, u1, v1 = sc[28:32]
    sel = lambda s, y: 1 + k[s] * (y - 1)
    P0, P1 = at([k['P0%d' % i] for i in range(4)], eta), at([k['P1%d' % i] for i in range(7)], eta)
    E0 = k['O0'] * O0 + k['R0O0'] * R0 * O0 + k['O1'] * O1 + P0 * sel('sL0', L0) * sel('sR0', R0) + k['N'] * (P0 * (v0 * v0 - 1) - u0 * u0)
    E1 = k['tO1'] * O1 + k['tR1O1'] * R1 * O1 + k['tO0O1'] * O0 * O1 + k['tL0'] * L0 + P1 * sel('sL1', L1) * sel('sR1', R1)
    E2 = k['K1'] * O1 - k['N'] * (u1 * u1 - 5 * P0 * v1 * v1)
    return E0 + tau * E1 + tau * tau * E2, k['k2'] * (O0 - 1)


def child(cfg, J, lanes, X, Q, wires, bits, perm, ma, u0, out):
    """What the constraints of slot J say when its flag is 1. Returns early if the child's mb is not a bit."""
    o, SM = 1024 * J, 132 + len(cfg['lanes'])
    read = lambda c, e: lanes[6 * J + 2 * c + (e & 1)][e >> 1]
    G1, G3 = [read(e >> 12, e & 4095) for e in range(8192)], [read(2, e) for e in range(4096)]
    O0 = 64 * K + SM + 64
    out['PIN'] += G1[4086:4094] + G1[8032:8040] + G3[O0 + 320:O0 + 328]
    listed = G1[:4086] + G1[MOVED:MOVED + 10] + G1[4096:MSG]
    U = [listed[256 * j:256 * j + 256] for j in range(30)] + [X[o + 256:o + 512]]
    V, lam, bstar = [G3[64 * j:64 * j + 64] for j in range(K)], G3[64 * K:64 * K + SM], G3[64 * K + SM:O0]
    ms, sg, t = G1[MSG:MSG + 128], G1[SHIFT:SHIFT + 54], G1[SELECT:SELECT + 40]
    mb = ms[42]
    out['MODE'].append(mb * (1 - mb))
    out['TB'] += [x * x - x for x in t]
    out['TS'].append(sum(t) - (1 - mb))
    if mb > 1:
        return False
    pre = lambda J, i: pack(X[1024 * J + 704 + 64 * i:][:64])
    sp = Sponge(cfg['start'][5 * ma:5 * ma + 5], perm)
    sp.s[0] += u0
    sp.absorb(pre(J, 0)), sp.absorb(pre(J, 1))
    if J == 0:
        sp.absorb_if(ma, pre(1, 0), pre(1, 1))
    h = [sp.squeeze() for _ in range(35)]
    low, high = lambda i: at(Q[i][:62], 2), lambda i: at(Q[i][62:], 2)
    for e in range(33, -1, -1):
        z = [zeta_row(J, 4 * e + i) for i in range(4)]
        out['ZBITS'].append((at([low(i) for i in z], 2**62) + 2**248 * at([high(i) for i in z[:3]], 4)) * UNIT - h[e])
    last = at([high(zeta_row(J, 4 * e + 3)) for e in range(34)], 4) + 2**68 * at([low(784 + 3 * J + i) for i in range(3)], 2**62)
    out['ZBITS'].append(last * UNIT - h[34])
    sp.absorb(pre(J, 2))
    eta, tau, gamma = [(sp.squeeze() + s) % p for s in sg[:3]]
    sc = [next(wires) for _ in range(32)]
    f = (ms[31], ms[95])
    claim, x = sumcheck(sp, (gamma**2 * f[0] * ms[28] + gamma**3 * f[1] * ms[92]) % p, 6, 15, wires, sg[3:], lambda b: [sc[21 + b] if b < 11 else 0])
    sp.absorb(sc[:21])
    alpha, g, tau2 = [(sp.squeeze() + s) % p for s in sg[18:21]]
    ex, tp = eq_table(x), powers(tau, 2**15)
    tp = tp[:2**14] + [(1 - mb) * y for y in tp[2**14:]]
    closing = dot(ex, tp) * (sc[0]**5 + sc[1] * sc[2] - sc[3]) + gamma * dot(ex, [tp[i & ~31] for i in range(2**15)]) * (sc[4] * sc[5] - sc[6])
    for I in (0, 1):
        closing += gamma**(2 + I) * f[I] * eq(ms[64 * I + 11:64 * I + 26], x) * at(sc[7 + 7 * I:14 + 7 * I], ms[64 * I + 26])
    data = lambda r: row_summand(cfg, G1, U, V, lam, bstar, sc, (claim - closing) % p, r, x, eta, alpha, g, tau2, X[o + 576:o + 640])
    final, r = sumcheck(sp, data([0] * 11)[0], 3, 11, wires, sg[21:])
    if J == 0:
        sp.absorb_if(ma, pre(1, 3))
    sp.absorb(pre(J, 3) + [next(wires)])
    rho, c, weight = (sp.squeeze() + sg[32]) % p, [], []
    for w in range(21):
        d = []
        for _ in range(96):  # from the top digit down
            b = [next(bits) for _ in range(4 if cfg['cap'] else 3)]
            d.append(b[0] + b[1] - b[2] - b[3] if cfg['cap'] else b[0] + 2 * b[1] + b[2] - 2)
            weight.append(b[0] + b[2] + 3 * (b[1] + b[3]) if cfg['cap'] else 0)
        weight[-96:] = weight[-96:][::-1]
        c += d[::-1]
        b = [next(bits) for _ in range(32)]
        word = at([y + 2 for y in d[::-1]], 5) + 5**96 * (at(b[:31], 2) + (T5 - 2**31) * b[31])
        out['CBITS'].append(word * UNIT - sp.squeeze() - sg[33 + w])
    if cfg['cap']:
        for j in range(K):
            out['LC'].append(sum(weight[64 * j:64 * j + 64]) + at([next(bits) for _ in range(8)], 2) - CAP)
    out['FIN2'].append(final - data(r)[1]())
    app, one = set_identities(ms, sc, eta, tau)
    out['ONE'].append(one)
    ch = [slots(c[64 * j:64 * j + 64]) for j in range(K)]
    out['FOLDU'] += [G3[O0 + s] + sum(ch[j][s & 63] * U[j][s] for j in range(K)) - X[o + s] for s in range(256)]
    vh, v0, vo = [slots(v) for v in V], slots(G3[O0 + 256:O0 + 320]), slots(X[o + 512:o + 576])
    out['group'] += [app] + [v0[s] + sum(ch[j][s] * vh[j][s] for j in range(K)) - vo[s] for s in range(64)]
    out['OUT'] += [a - b for a, b in zip(X[o + 960:], r + x + [alpha, rho, at(lam, rho), at(bstar, rho), eta])]
    return True


def check(cfg, free, lanes, Q, slot, got, perm, honest):
    X = [lanes[12 + (e & 1)][e >> 1] for e in range(2176)]
    is_wire = lambda r, l: 12 <= l < 28 and l != 15 and not (l < 14 and 2 * r + (l & 1) < 2176)
    wires, bits = iter([v for r, l, v in free if is_wire(r, l)]), iter([v for r, l, v in free if 28 <= l < 92])
    want, mb, f = [defaultdict(list), defaultdict(list)], X[1002], (X[991], X[2015])
    u0, *_ = [next(wires) for _ in range(5)]
    word = lambda J, e: lanes[6 * J + 2 + (e & 1)][(e - 4096) >> 1]
    for J in (0, 1):
        out = want[J]
        out['FLAG'].append(f[J] * f[J] - f[J])
        if f[J] != 1 or not child(cfg, J, lanes, X, Q, wires, bits, perm, mb * (1 - J), u0 * J, out):
            [next(perm.listed) for _ in range(72 if J else 81)]  # nothing more is claimed of this slot
            [next(wires) for _ in range(156)], [next(bits) for _ in range(21 * 416 + 8 * K if cfg['cap'] else 21 * 320)]
        out['VK'].append(f[J] * X[1000] - word(J, MSG + 40))
        b = [next(wires) for _ in range(43)]
        out['NUR'] += [y * y - y for y in b] + [at(b[:42], 2) + 2**37 * b[42] - X[1024 * J + 1008]]
    up, st = want[1], [X[998]] + [f[J] * word(J, MSG + 38) for J in (0, 1)]
    header = X[2016:2032]
    want[0]['ID'] = [mb * (header[i] - word(0, HEADER + i)) for i in range(16)] + [mb * (st[0] - st[1]), mb * (1 - f[0]), mb * word(0, MSG + 42)]
    up['U0'].append(u0)
    if not cfg['ranked']:
        up['CNT'] += [st[0]] + [y - at([next(bits) for _ in range(40)], 2) for y in (st[0], st[0] - st[1], st[0] - st[2])]
    up['T1'] += [v - X[992] if r == 0 else 1 for r, l, v in free if l == 15]
    XG, XP, XI, XO = cfg['xg'], cfg['xp'], cfg['xi'], cfg['xo']
    source = list(f) + [word(J, HEADER + i) for J in (0, 1) for i in range(16)] + st + X[640:652] + pack(X[2048:2112]) + pack(X[2112:2176]) + [0] * 42
    source += [at(Q[790 + i], 2) for i in range(10)] + [at([next(bits) for _ in range(16)], 2) if cfg['use'][123 + i] else 0 for i in range(48)]
    for j in range(cfg['nsp']):
        source += perm(slot[XP + 5 * j:XP + 5 * j + 5], slot[XP + 320 + j])
    up['TI'] += [slot[XI + 2 * k] * y - slot[XI + 2 * k + 1] for k, y in enumerate(source) if cfg['use'][k]]
    cells = [2016 + i for i in range(16)] + [991, 2015] + [960 + i for i in POINT] + [960 + place(k) % 64 + 1024 * (place(k) // 64) for k in range(35)]
    up['TO'] += [X[e] - slot[XO + i] for i, e in enumerate(cells)]
    up['rule'] += [slot[3 * i] * slot[3 * i + 1] - slot[3 * i + 2] for i in range(cfg['nsr'])]
    up['group'] += [dot(slot[XG + 65 * i:][:32], slot[XG + 65 * i + 32:]) - slot[XG + 65 * i + 64] for i in range(cfg['nsg'])]
    if cfg['stock']:
        up['rule'] += slot[XO + 64:XO + 180]
        want[0]['rule'] += slot[XO + 180:XO + 1984]
    bad = [] if next(wires, None) is None and next(bits, None) is None else ['a free variable is left over']
    bad += ['a permutation differs'] * (perm.bad > 0 or next(perm.listed, None) is not None)
    count = 0
    for J in (0, 1):
        got[J]['FOLDU'] = [0] * 256
        present = 'FIN2' in want[J]
        for name in sorted(set(want[J]) | (set(got[J]) if present else set())):
            a, b = [y % p for y in want[J][name]], got[J][name]
            if name == 'group' and not present:
                b = b[len(b) - len(a):]
            if len(a) != len(b) or any(y != z and y + z != p for y, z in zip(a, b)):
                bad.append(f'{name} in half {J}')
            elif honest and any(a) and not (mb and J):
                bad.append(f'{name} in half {J} is not 0')
            count += len(a)
    return count, bad


def main():
    lines = (l.split() for l in sys.stdin)
    value = lambda s: int(s, 16) * UNIT % p
    block = lambda m: [value(next(lines)[0]) for _ in range(int(m))]
    cfg, failed, cases = {'lanes': []}, 0, 0
    for l in lines:
        if l[0] == 'config':
            cfg.update(zip('stock cap ranked nxl kid k0 nsp nsr nsg xg xp xi xo nxe ni'.split(), map(int, l[1:])))
        elif l[0] == 'start':
            cfg['start'] = block(l[1])
        elif l[0] in ('luse', 'use'):
            cfg[l[0]] = list(map(int, l[1:]))
        elif l[0] == 'lane':
            cfg['lanes'].append((int(l[1]), int(l[2]), block(next(lines)[1])))
        elif l[0] == 'case':
            honest, name, lanes, got = int(l[1]), ' '.join(l[2:]), [], [defaultdict(list), defaultdict(list)]
        elif l[0] == 'permutations':
            x = block(l[1])
            perm = Permutations([x[i:i + 11] for i in range(0, len(x), 11)], honest)
        elif l[0] == 'free':
            free = [(int(a), int(b), value(c)) for a, b, c in (next(lines) for _ in range(int(l[1])))]
        elif l[0] == 'column':
            lanes.append(block(l[1]))
        elif l[0] == 'q':
            q = block(l[1])
            Q = {512 + i: q[64 * i:64 * i + 64] for i in range(288)}
        elif l[0] == 'slots':
            slot = block(l[1])
        elif l[0] in ('row', 'group'):
            got[int(l[1])]['group' if l[0] == 'group' else 'rule' if l[2] == '-1' else LABELS[int(l[2])]].append(value(l[3]))
        elif l[0] == 'end':
            count, bad = check(cfg, free, lanes, Q, slot, got, perm, honest)
            failed, cases = failed + bool(bad), cases + 1
            print('ok  ' if not bad else 'FAIL', f'{name}: {count} equations', *bad, flush=True)
    sys.exit(failed != 0 if cases else 'no case was read')


main()
