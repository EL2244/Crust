"""Numbers of Graupel's key generation and resharing (specs/graupel-keygen.md, proofs/graupel-keygen.md).

Run: python3 keygen.py
Each block names the table or lemma that prints its numbers. Exponents of upper bounds are rounded up, and widths down.
"""
import importlib.util
import math
from fractions import Fraction as Fr
from itertools import combinations
from pathlib import Path

import numpy as np
from mpmath import mp, mpf, log, sqrt, exp, pi, cosh, cos, quad, inf

mp.dps = 60
two = lambda x: mpf(2) ** mpf(str(x))
lg = lambda x: float(log(x) / log(2))
up = lambda x, d=2: f"2^{math.ceil(lg(x) * 10 ** d) / 10 ** d:.{d}f}"
down = lambda x, d: f"{math.floor(x * 10 ** d) / 10 ** d:.{d}f}"
PM, q = 16476570255361, 8380417
CHAIN = [232798721, 234572801, 232207361, 231024641, 236346881, 236938241, 230039041, 378470401, 378273281, 1001566721,
         268477441, 269660161, 1002355201, 95208961, 94026241, 1000975361, 536166401, 537349121, 266506241, 19909121,
         20697601, 21091841, 16360961, 21880321, 14784001, 24640001, 24837121, 13009921, 47308801]
SPECIAL = [935925761, 931392001, 939079681, 939671041, 929420801]
Q = math.prod(CHAIN[:6])
delta = lambda s: 2 * sum(exp(-2 * pi ** 2 * s * s * k * k) for k in range(1, 6))
ratio = lambda s: 2 * delta(s) / (1 - delta(s))          # an upper bound on ln((1 + delta)/(1 - delta))
trits = lambda p: next(k for k in range(30) if 3 ** k >= p)

print("== Counts (specification, Tables 2 to 6)")
LONG, SEED = 51, 3
XI = 2 * 61440 + 15360 + 5 * 960 + 5 * 15360 + 2816 + 128
MASKS = (LONG + SEED) * 512 + 1024
claims = [next(c for c in range(1, 20) if Fr(p, 2) ** c >= 2 ** 133) for p in CHAIN + SPECIAL]
d_row = [c * trits(p) for c, p in zip(claims, CHAIN + SPECIAL)]
D_ROW, D_T, D_SH = sum(d_row), 6 * trits(q), sum(10 * trits(p) for p in CHAIN[:6])
DIG = D_ROW + D_T + D_SH
BARE = MASKS + 1024 + DIG + 128
print(f"secrets {XI}; projection masks {MASKS}; claims {sum(claims)} + 6 + 60; digit sums {D_ROW} + {D_T} + {D_SH} = {DIG}")
print(f"claims at each prime {claims}")
print(f"bare masks {BARE}; masks of the long row {XI + 2 + BARE}; checked forms {2 + 1024 + DIG}; dealt values {15360 + 60}")
print(f"P has {lg(PM):.2f} bits, P mod 3 = {PM % 3}; Q has {lg(Q):.2f} bits; q0 q1 q2 has {lg(math.prod(CHAIN[:3])):.2f} bits")
gw = [1, 6]
while len(gw) < 30:
    gw.append(7 * gw[-1] - gw[-2])


def chain(i, *last):
    """Deviation of a chain of table draws with the first i weights and then the last ones, and ln of its excess over the ideal Gaussian."""
    ws = gw[:i] + list(last)
    s, cost = mpf('13.2'), len(ws) * two(-104.05)
    for c in ws[1:]:
        t = sqrt(s * s + (c * mpf('13.2')) ** 2)
        cost += ratio(s * mpf('13.2') / t)
        s = t
    return s, cost


DRAWS = {"mask on a secret": (XI, chain(12, 5018819977)), "mask on a digit": (DIG, chain(12, 5018819977)),
         "rounding of Gamma, times 2^54": (128, chain(19, 650 * 2 ** 43)),
         "projection mask, long": (LONG * 512, chain(3, 60, 6)), "projection mask, seed": (SEED * 512, chain(5, 4218)),
         "tie, low limb": (512, chain(6, 6962)), "tie, high limb": (512, chain(5, 6747)),
         "m2": (512, chain(9, 5764803)), "m3": (512, chain(10, 49407927)),
         "seed error": (SEED * 61440, chain(2, 22, 8)), "row error": (LONG * 61440, (sqrt(mpf('25.92')), two(-106.08)))}
for name, (n, (s, c)) in DRAWS.items():
    print(f"{name}: {n} values, deviation {float(s):.7g} = 2^{lg(s):.4f}")
dev = lambda name: DRAWS[name][1][0]
SG = DRAWS["rounding of Gamma, times 2^54"][1][0] / 2 ** 54
F_SAMP = sum(n * c for n, (s, c) in DRAWS.values())
print(f"rounding of Gamma has deviation {float(SG):.6f}; samplers cost the factor exp({up(F_SAMP)})")

print("== The program's layout on the engine (proof, Lemma 1; specification, section 4 and Table 6)")
spec = importlib.util.spec_from_file_location("layouts", Path(__file__).resolve().parent.parent / "moulin" / "engine_layouts.py")
lay = importlib.util.module_from_spec(spec)
spec.loader.exec_module(lay)
out, v = lay.Layout(8 * lay.N), 0
out.stack_wd = [3] * 8
for name, count, width in (("long", 1, XI + 2 + BARE), ("coins", 16, 3)):
    out.lay((name,), count, width, list(range(v, v + count * lay.per(width, 3))))
    v += count * lay.per(width, 3)
SIGNS, SQUARES = 2 * 61440 + 2 * 15360 + 2 * 4800 + 264, 121856 + 61440 + 127 + 132 + 234 + 156
n_c, pairs, free = lay.finish(out, [3] * ((v + lay.N - 1) // lay.N), [(5 * 30464 + 1408, "plain"), (5632, "trit"), (3 * 61440, "sign")], 0, SIGNS + SQUARES, 0)
n_p = len(pairs)
n_o = 3 * (lay.per(XI + 2 + BARE, 3) - 1) + 3 * 61440 + 2 * 5632 + 2 * (5 * 30464 + 1408) + SQUARES + 6 + 2 + XI + 2
print(f"{n_c} ciphertexts, {n_p} pairs, largest row sum {lay.row_sum(n_c, pairs)}, no pair twice: {len(set(pairs)) == n_p}; {n_o} values open from round 4 on")
TABLE = 268738592 - 32
for t, n in ((3, 5), (7, 10), (17, 25), (67, 100), (128, 128)):
    engine = 233472 * n_c + 2048 * (40 + (15 * n).bit_length()) * n_p + (44 * n_o + 7) // 8 + 52224 + 483328 + 278528 + 139264 + 45696 + 110208 + 157696 + 3584 + 170752 + 661120 + 39424
    late = (44 * (XI + 2 + BARE + 48 + 1024 + DIG) + 7) // 8 + 60 * 4 + 1568 * (n - 1) + 10 * 32 * (n - 1) + 2000
    extra = TABLE + 1536 * 23 // 8 + (n - t) * 15420 * 21 + 512 * (LONG * 16 + SEED * 22 + 38) // 8
    print(f"{t} of {n}: each party sends {(engine + late) / 1e6:.1f} MB, an uploader {(engine + late + extra) / 1e6:.1f} MB; in a resharing to the same sizes an old party sends {((n - t + 1) * 323400 + 1568 * n + 32 * t + 32 * n + 64) / 1e6:.2f} MB")

print("== The key bit (specification, section 4)")
C1, C2, K = 171500, 82261899999, 5280
k = Fr(1250 * C1, 49)
top = 49 * (Fr(C2) - k * k / 1250) / C1 + 2 * k
print(f"on the line the key test's left side is at most {float(top):.4f}, against {K * K}")
A_LO, A_HI = 257177, 507959
print(f"no wrap up to a_0 = {A_HI}: {(C1 * A_HI + 63.5 * A_HI ** 2) / PM:.5f} P; the bit gives a_0 <= {C2 // C1}")


def autocorrelation(a):
    f = np.fft.rfft(np.concatenate([a, np.zeros_like(a)], axis=-1))
    c = np.rint(np.fft.irfft(f * np.conj(f), 512)).astype(np.int64)
    return np.stack([c[..., j] - (c[..., 256 + j] if j else 0) for j in range(128)], axis=-1).sum(axis=-2)


rng, fails = np.random.default_rng(20261203), [0, 0]
for _ in range(50):
    A = autocorrelation(rng.integers(-4, 5, size=(2000, 5, 256))) + 36 * autocorrelation(rng.integers(-4, 5, size=(2000, 6, 256)))
    a0, rest = A[:, 0].astype(float), (A[:, 1:].astype(float) ** 2).sum(axis=1)
    fails[0] += int((49 * a0 + 2 * np.sqrt(1250 * rest) > K * K).sum())
    fails[1] += int((C1 * a0 + rest > C2).sum())
print(f"of 100,000 drawn keys, {fails[0]} fail the key test and {fails[1]} the key bit")

print("== Lemma 2 (openings) and Lemma 4 (checks)")
E_MAC = 2 * mpf(PM) ** -3 + 512 * mpf(PM) ** -12
print(f"2 P^-3 + 512 P^-12 <= {up(E_MAC)}; 3 P^-12 <= {up(3 * mpf(PM) ** -12)}; the seed of A is within {up(two(256) / mpf(PM) ** 10)} of uniform")
E_PROJ = exp(220) * mpf('0.54109') ** 512
E_CLAIM = max((mpf(2) / p) ** c for p, c in zip(CHAIN + SPECIAL, claims))
print(f"projection {up(E_PROJ)}; claims on rows {up(E_CLAIM)}, on t {up(mpf(q) ** -6)}, on shares {up(mpf(min(CHAIN[:6])) ** -10)}; sum {up(E_PROJ + E_CLAIM)}")
G0 = (A_LO + C2 // C1) // 2
GAMMA0 = mpf(17365 * 223 * 31483 * 123) * mpf(769) ** 8 / (20480 * (17365 * 223 + 31483 * 123) * mpf(197256 * q) ** 2)
W0, W1 = int(mp.nint(2 ** 24 * 49 * GAMMA0)), int(mp.nint(2 ** 24 * 2 * GAMMA0))
MG = int(mp.nint(mpf(W0) * G0 / 2 ** 24)) - 207 * G0
print(f"W = ({W0}, {W1}); g0 = {G0}; the constant in u is {MG}")
L1 = 61440 * 491521 + 15360 + 4800 + 76800 * 3840 + 11264 + 1351 * 905216 + MG
room = lg(mpf(PM) / 2) - lg(L1 + sqrt(MASKS) * two(31.5) + sqrt(128) * two(34.5) + sqrt(183 * two(70) * 128))
print(f"l1 norm of the secrets <= {up(L1, 3)}; masks <= {up(sqrt(MASKS) * two(31.5))}; room under P/2 at T = 128: {room:.2f} bit")
tie_int = two(24) * (sqrt(128) * MG + two(34.5)) + (two(24) * 207 + W0) * 905216 * sqrt(128)
print(f"the tie's integer vector has norm <= {up(tie_int)}; largest bound {up(two(37.5), 1)}, four times it lies under each modulus: {4 * two(37.5) < PM}")

print("== Appendix A (tails)")
form = lambda tr, nu, bound: exp(-(tr / (2 * nu)) * (bound / (tr / 2) - 1 - log(bound / (tr / 2))))
T_SK = 30720 * 64 * min(exp(1920 * (cosh(t) - 1) - t * mpf('643.8') * cos(pi / 64)) for t in [mpf(i) / 1000 for i in range(250, 420)])
print(f"an embedding of sk above 643.8: {up(T_SK)}; then the norm of sk^2 squared is under {float(385 * mpf('643.8') ** 2 * 61440 / PM):.3f} P")
p = mpf(730) / 960
T_G = 5 * exp(-960 * (p * log(2 * p) + (1 - p) * log(2 * (1 - p))))
steps = [(128, 4800 * 60, 1232, 419000), (768, 4800 * 10, 616, 126000), (1280, 4800 * 6, 616, 106000), (7680, 4800, 488, 61000)]
T_PROD = sum(n * form(mpf(tr), mpf(nm), mpf(b)) for n, tr, nm, b in steps) + form(mpf(273 * 256 * 5 * 729), mpf(712000), mpf(17500) ** 2)
print(f"a lock secret above norm 27: {up(T_G)}; the products above 17,500: {up(T_PROD)}")
sq = [x * x for x in range(-4, 5)]
mgf = lambda t: 1280 * log(sum(exp(t * v) for v in sq) / 9) + 1536 * log(sum(exp(36 * t * v) for v in sq) / 9)
grid = [mpf(i) * mpf('4e-6') for i in range(100, 1000)]
T_A = min(exp(mgf(t) - t * (A_HI + 1)) for t in grid), min(exp(mgf(-t) + t * (A_LO - 1)) for t in grid)
print(f"a_0 above {A_HI}: {up(T_A[0])}; below {A_LO}: {up(T_A[1])}")


def matrix_tail(n, bound):
    u = sqrt(mpf(n) / 2) + 16
    best = mpf(1)
    for kk in range(50, 1600, 50):
        peak = (-u + sqrt(u * u + 4 * (kk - mpf(1) / 2) * 1)) / 2
        m = u ** (2 * kk) + quad(lambda t: 2 * kk * (u + t) ** (2 * kk - 1) * exp(-t * t), [0, peak / 2, peak, 2 * peak + 5, 4 * peak + 40])
        best = min(best, min(n, 512) * m / mpf(bound) ** (2 * kk))
    return best


B_M, B_E, B_G = mpf('149.74'), mpf('205.28'), mpf(38)
T_PI = [matrix_tail(MASKS, B_M), matrix_tail(61440, B_E), matrix_tail(128, B_G)]
print("norm of Pi above 149.74, 205.28, 38:", ", ".join(up(x) for x in T_PI))
chi = lambda n, u: exp(-(mpf(n) / 2) * (u - 1 - log(u)))
U128, U512 = mpf('3.9'), mpf('2.2')
print(f"a Gaussian vector above sqrt(3.9 * 128) deviations: {up(chi(128, U128))}; above sqrt(2.2 * 512): {up(chi(512, U512))}")
E_TAIL = T_SK + T_G + T_PROD + sum(T_A) + sum(T_PI) + chi(128, U128)
E_CHK = E_MAC + E_PROJ + E_CLAIM + E_TAIL
print(f"all tails {up(E_TAIL)}; eps_chk <= {up(E_CHK)}")

print("== Lemma 5 (posterior and split)")
SN = dev("mask on a digit")
mu = B_M ** 2 / dev("m2") ** 2 + 16 * D_ROW * MASKS / SN ** 2
post = lambda s, t: (s ** -2 + B_E ** 2 * (t ** -2 + mu)) ** mpf('-0.5')
d_l, d_s = post(dev("row error"), dev("projection mask, long")), post(dev("seed error"), dev("projection mask, seed"))
d_u, H = d_s / mpf('62.745'), mpf('3.2')
width = lambda d, h: h * sqrt(d * d - h * h) / d
d_lo, d_hi = [(dev(x) ** -2 + mu) ** mpf('-0.5') for x in ("tie, low limb", "tie, high limb")]
h_lo, h_hi = sqrt(d_lo ** 2 - 16), sqrt(d_hi ** 2 - 16)
ST = sqrt(h_lo ** 2 + 2 ** 32 * h_hi ** 2)
nl, ns = LONG * 61440, SEED * 61440
parts = [nl * ratio(width(d_l, H)), ns * (ratio(width(d_u, H)) + ratio(d_u)), nl * ratio(sqrt(d_l ** 2 - H * H)) + ns * ratio(sqrt(d_u ** 2 - H * H)),
         512 * (ratio(width(d_lo, h_lo)) + ratio(width(d_hi, h_hi)) + 2 * ratio(4) + ratio(h_lo * h_hi / ST)), D_ROW * ratio(SN * sqrt(15) / 16)]
print(f"mu <= {up(mu)}; d = {down(d_l, 4)} (long), {down(d_s, 2)} (seed; {down(d_u, 4)} on u), {int(d_lo)} and {int(d_hi)} (limbs)")
print(f"w = {down(width(d_l, H), 4)}, {down(width(d_u, H), 4)}; rests {down(sqrt(d_l ** 2 - H * H), 4)}, {down(sqrt(d_u ** 2 - H * H), 4)}; the tie's fresh noise 2^{lg(ST):.3f}")
print("ln of the factors: long", up(parts[0]), "seed", up(parts[1]), "sequential sampler", up(parts[2]), "limbs", up(parts[3]))
F_SP = sum(parts) + F_SAMP
print(f"ln F_sp <= {up(F_SP)}; the sampler takes about 2^{lg(mpf(nl + ns) * MASKS ** 2):.1f} operations")

print("== Lemma 6 (shifts)")
dA, AG = max(G0 - A_LO, C2 // C1 - G0), C2 - C1 * A_LO
EPS = SG * sqrt(128 * U128) + sqrt(128) / 2
w0, w1 = mpf(W0) / 2 ** 24, mpf(W1) / 2 ** 24
m_sk, m_ok, m_g = 61440 + sqrt(61440) * 15000, 15360, 5 * 729 + sqrt(76800) * 17500
m_a, m_s = dA + sqrt(127 * AG), 11264
m_G = w0 * dA + w1 * sqrt(127 * AG) + sqrt(128) * (EPS + sqrt(128) / 2) + 1
classes = [(sum(d_row[:3]), m_sk + m_ok + m_g + m_s + m_a + m_G), (sum(d_row[3:6]), m_sk + m_ok + m_g + m_s + m_G),
           (sum(d_row[6:8]), m_sk + m_s), (sum(d_row[8:]), m_sk + m_ok)]
nu2 = ((49 * GAMMA0 - w0) * dA) ** 2 + (2 * GAMMA0 - w1) ** 2 * AG
u2 = (sqrt(((w0 - 207) * dA) ** 2 + (w1 - 8) ** 2 * AG) + EPS + sqrt(128) / 2 + 1) ** 2
items = {"masked secrets": (61440 + 15000 ** 2 + 15360 + 5 * 729 + 17500 ** 2 + 2816 * 16 + (C2 // C1) ** 2 + AG) / (2 * SN ** 2),
         "centre of Gamma": nu2 / (2 * SG ** 2), "tie": (2 ** 24 * B_G) ** 2 * nu2 / (2 * ST ** 2), "K3": B_G ** 2 * u2 / (2 * dev("m3") ** 2),
         "digit sums on rows": sum(n * m * m for n, m in classes) / (2 * SN ** 2 * 15 / 16),
         "digit sums on t and shares": (D_T * m_s ** 2 + D_SH * m_ok ** 2) / (2 * SN ** 2)}
for (n, m) in classes:
    print(f"{n} digit sums move by at most {float(m):.3e}")
for name, x in items.items():
    print(f"{name}: {up(x)}")
SH = sum(items.values()) + two(-60)
best = min(range(100, 3000), key=lambda a: (a - 1) * SH / log(2) + mpf(128) / a)
print(f"sum <= {up(SH)}; best order at 2^-128 is {best}; at 640 the factor is {float(640 * SH / log(2)):.3f} bit and the power costs {128 / 640:.2f} bit")

print("== Lemma 7 (the rounding of Gamma)")
kap = two(48) / ST ** 2
d_g, h_g = (SG ** -2 + B_G ** 2 * kap) ** mpf('-0.5'), chain(19, 611 * 2 ** 43)[0] / 2 ** 55
F_G = 128 * (ratio(width(d_g, h_g)) + 2 * ratio(d_g) + ratio(sqrt(d_g ** 2 - h_g ** 2)))
cut = 128 * 2 * sum(exp(-(mpf(28) + j) ** 2 / (2 * h_g ** 2)) for j in range(40)) / (sqrt(2 * pi) * h_g * (1 - delta(h_g)))
centre = SG ** 2 * (B_G ** 2 * kap * SG * sqrt(128 * U128) + B_G * 2 ** 24 * sqrt(512 * U512) / ST)
soft = sqrt(SG ** 2 - h_g ** 2) * sqrt(128 * U128)
drift = two(13.5) + EPS
total = drift + sqrt(128) / 2 + sqrt(((49 * GAMMA0 - w0) * G0) ** 2) + centre + soft
print(f"posterior width {down(d_g, 4)}, hard part {float(h_g):.5f}, w = {down(width(d_g, h_g), 4)}, ln factor {up(F_G)}")
print(f"cut at 28: {up(cut)}; eps_Gamma <= {up(cut + 2 * chi(128, U128) + chi(512, U512))}")
print(f"tested drift {float(drift):.1f}; posterior centre {float(centre):.1f}; soft part {float(soft):.1f}; total offset {float(total):.1f} < 11,900")
print(f"with all advantages zero, one key generation and an ideal term of 2^-130.9: {up(two(-130.7) + E_CHK + (exp(640 * SH) * two(-130.9)) ** (1 - mpf(1) / 640) + (cut * 2) ** (1 - mpf(1) / 640))}")

print("== Lemmas 8 and 9, Theorem 3 (resharing)")
wst, arg = Fr(0), None
for size in (2, 3, 4):
    for s in combinations(range(2, 65), size):
        m = math.lcm(*s)
        if m > 64 and all(math.lcm(*(s[:i] + s[i + 1:])) <= 64 for i in range(size)):
            x = Fr(math.prod(n * -(-256 // n) for n in s), m * 256 ** size)
            if x > wst:
                wst, arg = x, s
print(f"the largest bound over minimal sets of denominators is {wst}, at {arg}; one far entry gives 4/256")
B1 = max(wst, Fr(4, 256))
print(f"forty tests: {up((mpf(B1.numerator) / B1.denominator) ** 40 + 127 * two(-320))}")
print(f"honest value <= {up(128 * sqrt(46080) * sqrt(3) * 42200, 3)}; 2^92 + 64 * 42,200 < 2^92.01: {two(92) + 64 * 42200 < two(92.01)}")
print(f"bad halves: {up((27 * mpf(19712) ** mpf('1.5') * two(276.03) / mpf(Q) ** 2) ** 15360 * 2, 0)}; all three halves vanish at a point: {up(sum(15360 * mpf(p) ** -3 for p in CHAIN[:6]), 1)}")
BL = chain(26, 542 * 2 ** 61)[0]
print(f"blinds have deviation {float(BL / two(74)):.6f} * 2^74; the lists of 2^22 resharings cost {up(8192 * 40 * two(22) * (128 * sqrt(46080) * sqrt(3) * 42200 / BL) ** 2 / 2)} at order 8192")
print(f"a key file has {64 + 8 + 2082 + 64 + 3309} bytes")
