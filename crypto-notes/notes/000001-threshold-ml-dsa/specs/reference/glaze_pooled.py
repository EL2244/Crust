"""Rows, Design and forms of Glaze with a pooled pick, written from specs/glaze-pooled-pick.md. Scripts of code/calc import it.

Products and constants come from glaze_centred.py and glaze_joined.py, and the table of forms from the script that the text names.
"""
import os, re
from math import isqrt
import mpmath as mp
import glaze_centred as C
import glaze_joined as J
from glaze_centred import q, FM, le
from glaze_joined import mul, ms, LN2W

HERE = os.path.dirname(os.path.abspath(__file__))
# ---- section 1
P = 524243 * 2**53 + 1; U = (P - 1) // 2**16; UNIT = U // 2; G = (P - 1) // 2**7; E = (P - 1) // 2**49
square = lambda y: pow(y, (P - 1) // 2, P) == 1

# ---- section 2: rows, read from Tables 1 and 3 of the text
TEXT = open(HERE + '/../glaze-pooled-pick.md').read(); TABLE = {}
for c in (l.split('|')[1:-1] for l in TEXT.split('\n') if re.match(r'\| \d+ \|', l)):
    n, v = int(c[0]), lambda cells: [int(x.replace(',', '')) for x in cells]
    if n < 10 or n > 20: TABLE[n] = [round(float(x) * (1000 if i else 1)) for i, x in enumerate(re.findall(r'[\d.]+', c[1]))] + v(c[2].split(' of ') + c[3:])
    else: TABLE[n] = TABLE[n - 10][:10] + v(c[1:])
RADICES = {8: (8,), 16: (4, 4), 32: (6, 6), 64: (8, 8), 128: (5, 5, 6)}
circle = lambda m, s: (m * P * 2**(s + 1) // LN2W + 1) >> 1
CX, CV, CZ = 25987052716151763, 396530955752, circle(3, 123)
ST, CELL = (P * 2**176 // LN2W) * 2**28 // CX, (q - 1) // 2**11
variances = lambda r: [(r.dev1**2, r.T)] + [(12 * d * d - r.T * CELL**2, 12 * r.T) for d in (45000, r.dev2)]  # var1, var0 and var2 of G3 and C2
class Row:
    def __init__(r, number):
        r.fm, r.w1, r.w2, r.T, r.N, r.dev1, r.dev2, r.reserve, r.mean, r.K, r.R, a0, a1, a2, r.alpha, r.A4, r.L = (TABLE[number] + [0])[:17]
        r.number, r.size, r.fast, r.n0 = number, r.T, 10 < number < 20, 14 + (number % 10 == 7); r.k, r.l, r.tau, r.beta, r.omega, r.hb = FM[r.fm][:6]
        r.A0, r.A1, r.A2 = ((a * (P - 1) // (4 * r.R)) >> s for a, s in ((a0, 20), (a1, 32), (a2, 47))) if not r.L else (a0 << 46, a1 << 32, a2 << 15)
        r.V0, r.S0, r.C0 = r.tau * r.T * r.mean, (r.T + 2) * UNIT, (r.n0 * P + 32) // 64 - circle(9 * r.T, 93)
        r.record = b''.join(le(v, 8) for v in (number, r.fm, r.w1, r.w2, r.T, r.N, 11, r.dev1, r.dev2, 45000, r.reserve, r.mean, r.K, r.R, r.n0, a0, a1, a2, r.alpha, r.A4, r.L))
# ---- section 3: the check of a key
mp.mp.dps = 60; turn = lambda bits: [int(mp.nint(2**(bits + 1) * mp.cospi(mp.mpf(i) / 256))) for i in range(512)]
C40, C16 = turn(40), turn(16)
At = lambda a, j, c=C40: sum(a[t] * c[(2 * j + 1) * t % 512] for t in range(1, 128))
Back = lambda v, t: (sum(v[j] * C40[(2 * j + 1) * t % 512] for j in range(128)) + 2**71) >> 72
def design(r, rest, scale):
    """Gives Gamma, kappa and both verdicts."""
    v1, v0, v2 = map(C.less, variances(r)); a = [mul(p, C.adjoint(p)) for p in rest]
    x = [J.down(sum(C.quot(int(sum(p[t] for p in ps)) * v[1] << 96, v[0] * scale**2) for ps, v in ((a[:r.l], v1), (a[r.l:r.l + 1], v0), (a[r.l + 1:], v2))), 45) for t in range(128)]
    m, up = r.mean << 24, lambda a, b: -(-a // b); over, floor = up(10**4 << 40, 10**4 - r.reserve), max(up(25600 << 27, r.reserve), up(31 * m, 1000))
    target = [max((x[0] + (At(x, j) >> 40)) * over >> 40, floor) + 2**10 for j in range(128)]; goal, low, high = 128 * (m - (82 << 24)), 0, 2**42
    while high - low > 1: mid = (low + high) // 2; low, high = (mid, high) if sum(max(t, mid) for t in target) <= goal else (low, mid)
    Gm = [r.mean] + [Back([max(t, low) for t in target], t) for t in range(1, 128)]; made = [m + (At(Gm, j) >> 16) for j in range(128)]
    roots = [isqrt(max(v, 0) << 53) for v in made]; ka = [Back(roots, t) for t in range(128)]
    # The clauses on the key, from section 2 of glaze-pooled-proof.md.
    M0 = r.mean; full = ka + [0] + [-v for v in ka[:0:-1]]; sq = C.mul(full, full); bottom = up(3 * M0 << 16, 100); e = (54 * M0 << 16) // 10 - bottom + 1
    L = max(2, up((e - 1).bit_length(), 15)); most = 2**(15 * L - 15) - 1 + (e - 2**(15 * L - 15)) // 32767 * 32767
    clauses = (0 <= ka[0] - isqrt((81 * M0 << 29) // 100) - 1 < 2**30 and all(-2**29 <= v < 2**29 for v in ka[1:]) and all(-2**25 <= s - (v << 29) < 2**25 for s, v in zip(sq, Gm))
               and all(-2**17 <= v < 2**17 for v in Gm[1:]) and 0 <= 4 * M0**2 // 25 - 2 * sum(v * v for v in Gm[1:]) < 2**30
               and all(0 <= (M0 << 16) + At(Gm, j, C16) - bottom <= most for j in range(128)) and sum(map(abs, full)) <= isqrt(25 * M0 << 29))
    return Gm, ka, sum(target) <= goal, all(t <= v <= 54 * m // 10 - 2**10 for t, v in zip(target, made)) and clauses

# ---- section 5: forms, as a constant and the weights of the bits
ROWS = [[int(v) for v in x.split(',')] for x in open(HERE + '/../../code/calc/variants/pooled_pick_tables.py').read().split('2 ** 53 + 1: """')[1].split('"""')[0].split()]
def F(tau, bits=7):
    t, u, w = 1, 1, []
    for i in range(5): w, t, u = (w + [u], t + u, u) if tau >> i & 1 else (w + [t], t, t + u)
    return [ROWS[tau][0]] + (w + ROWS[tau][1:])[:bits]
