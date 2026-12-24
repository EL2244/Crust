"""Figures of Rime in one round: the conditions on the rows of suites 10 and 13, the costs and the counts.

Run: python3 one_round.py   (about a minute)

Each group of checks has a control, which is the same check on a spoiled input and must fail.
"""
import sys
from math import comb, lcm, isqrt

import numpy as np
from mpmath import mp, mpf, exp, log, sqrt, erfc, pi, sin, cos, binomial

mp.prec = 300
q, TAU, N1, N2 = 8380417, 60, 1792, 2048
QS, QC = mpf(2)**64, mpf(2)**68
ES, D0 = (1 + mpf(2)**-110) / (1 - mpf(2)**-110), mpf(2)**-58
lg = lambda x: float(log(x, 2))
Phi = lambda x: erfc(-x / sqrt(2)) / 2
phi = lambda x: exp(-x * x / 2) / sqrt(2 * pi)
theta = lambda v: 2 * sum(exp(-2 * pi**2 * v * x * x) for x in range(1, 30))

# T N vp1 vp2 K V hid lnMZ nom lam off nb | filter vx1 vx2 vc1 vc2 bases | the chosen sigma'
STAMPED = """\
2 2 261 112 8 93600000 19070 1570000000 1820000 83600 1583000 4 | 2800 2660000000 49500000 55500 1020 7 7 9 | 50 5.6
2 3 261 112 9 93200000 19180 7114000000 9097000 87500 1641000 6 | 2800 2750000000 51400000 56000 1040 7 7 9 | 49 5.6
2 4 277 112 9 102000000 18960 8019000000 10950000 87300 1655000 6 | 2800 2510000000 43400000 51000 871 7 7 9 | 46 5.2
2 5 295 112 10 101000000 19180 8702000000 12840000 91100 1656000 6 | 2800 2620000000 47000000 52200 923 7 7 9 | 46 5.3
3 3 261 112 13 73800000 18870 1389000000 1820000 46600 1583000 4 | 2800 1600000000 23500000 59700 882 5 5 5 5 | 44 5.8
3 4 311 112 17 77300000 19190 7094000000 11050000 51600 1645000 6 | 2800 1630000000 24300000 57500 863 5 5 5 5 | 42 5.6
3 5 295 112 22 79700000 19530 77440000000 139400000 57700 1666000 8 | 2800 1680000000 26100000 55900 876 5 5 5 5 | 40 5.5
4 4 261 112 25 60100000 20120 1253000000 1820000 49100 1583000 4 | 2800 1350000000 22700000 56400 953 3 3 3 5 5 | 41 5.6
4 5 295 112 33 73400000 19780 7526000000 12840000 28500 1662000 6 | 2800 924000000 11700000 62400 787 3 3 3 3 3 3 | 44 5.1"""
PLAIN = """\
2 2 261 112 6 127079525 18957 1734544019 1820000 99159 1459618 4 | 2048 965922633 26831194 17589 484 7 9 9 | 38 5.89
2 3 261 112 6 145547650 19110 8626108532 9097000 85692 1573913 6 | 2048 1120572410 17508954 23480 380 7 7 9 | 38 5.89
2 4 277 112 7 131618574 19214 9059401214 10960000 104020 1579156 6 | 2048 978667521 27185219 17602 484 7 9 9 | 38 5.89
2 5 295 112 7 148281719 19297 10407526118 12840000 89834 1579156 6 | 2048 1164528110 18195762 23843 385 7 7 9 | 38 5.89
2 6 311 112 8 133605194 19395 10639847360 14730000 108076 1584399 6 | 2048 1022313081 28397595 17900 492 7 9 9 | 38 5.89
2 7 325 112 8 141548374 19473 11636227548 16620000 93727 1584504 6 | 2048 894938943 24859425 18215 501 7 7 9 | 38 5.89
2 8 277 112 9 134328032 19539 11904085719 18270000 112779 1581253 6 | 2048 1083045298 30084601 18298 504 7 9 9 | 38 5.89
3 3 261 112 11 81248826 19710 1408399650 1820000 122439 1460038 4 | 2048 1598398870 24974992 25636 413 7 9 9 | 38 5.89
3 4 311 112 15 82168445 20012 7319170673 11050000 137672 1585447 6 | 2048 1762729829 27542663 26556 428 7 9 9 | 38 5.89
3 5 295 112 20 81845302 20280 78242118235 139400000 155805 1586811 8 | 2048 1968199337 30753124 27839 448 7 9 9 | 38 5.89
4 4 261 112 17 71668357 20336 1343925031 1820000 56615 1485833 4 | 2048 567681091 15768929 19884 548 5 5 5 5 | 38 5.89
4 5 295 112 28 79631170 20813 7850282818 12840000 69487 1591739 6 | 2048 910538360 14227172 28312 455 5 5 5 5 | 38 5.89"""


class Row:
    def __init__(self, line):
        a, b, c = (part.split() for part in line.split("|"))
        self.T, self.N, self.vp1, self.vp2, self.K, self.V, _, self.lnMZ, self.nom, self.lam, self.off, self.nb = map(int, a)
        self.filter, *rest = map(int, b)
        self.vx, self.vc, self.bases, self.part = rest[0:2], rest[2:4], rest[4:], [mpf(x) for x in c]
        self.m, self.L = 8 * len(self.bases), lcm(*range(1, min(self.T, self.N - self.T + 1) + 1))
        self.Z, self.product = 64 * self.L**2 * self.V, int(np.prod(self.bases))
        self.lnM, self.numax = mpf(self.lnMZ) / self.Z, sqrt(mpf(self.off + 1) * 2 * self.nom / 2**20 / self.Z)
        self.name = f"{self.T} of {self.N}"


ROWS = {10: [Row(x) for x in STAMPED.splitlines()], 13: [Row(x) for x in PLAIN.splitlines()]}
failed = []


def check(name, holds, control):
    if not holds or control:
        failed.append(name)
    return "ok" if holds and not control else "FAIL"


def lam_plus(lam, k, bases):
    return (sqrt(lam + mpf(k) * (3.5 * k + 3) / 2**11) + sqrt(mpf(k * 8 * sum(b * b for b in bases)) / 2**15))**2


def costs(nu, lnM, zeta, a):
    """The clipped mass and the costs of a flag and of a release."""
    M, m, s = exp(lnM), nu * nu / 2 - lnM, nu / sqrt(1 - zeta)
    plus = s * phi(m / s) + m * Phi(m / s)
    G = (exp(-a * m + a * a * s * s / 2) * Phi(m / s - a * s) - Phi(m / s) + a * plus) / M
    clip = ES * (plus + M * D0)
    flag = 3 * mpf(2)**-110 + ES * clip
    return clip, a * a * flag**2 / (2 * (M - 1)) * exp(a * flag * max(1, 1 / (M - 1))), \
        exp(2 * a * clip) * ES * M * (G + a * a * D0**2 * M * exp(nu * nu) / 2)


def cost_of_rejection(r, a, spoil=1):
    """Lambda of the ideal rejection, or None if one of its conditions fails."""
    lnM = r.lnM * spoil
    clip, flag, rel = costs(r.numax, lnM, mpf(941**2) / r.V, a)
    if clip > 0.5 or 256 * r.T * rel > lnM:
        return None
    return QS * r.K * (max(h * exp(256 * h * h * rel - h * lnM) for h in range(1, r.T + 1)) * rel + r.T * flag)


def comb_bound(v, p, product, cell):
    """The opening sampler's bound on the chance that one coordinate falls into a cell of the given size."""
    E = exp(-2 * pi**2 * v / p**2)
    wave = sum(E**(j * j) * abs(sin(pi * j * cell / p)) / (cell * sin(pi * j / p)) for j in range(1, 4)) + E**16 / (1 - E**9)
    return mpf(cell) / (p * product) * (1 + 2 * wave) / (1 - theta(v))


def trials(r, h, scale=1):
    """log2 of the mean number of trials of the opening sampler: for ordinary cells, and for the worst cells."""
    v, p = h * (r.V + r.vx[1]) * scale, q // r.product
    rates = [mpf(cell) / q / comb_bound(v, p, r.product, cell) for cell in (2**13, 1)]
    return -N2 * lg(rates[0]), -N2 * lg(min(rates))


def rows():
    for suite, table in ROWS.items():
        print(f"suite {suite}: size | m | M | nu_max | lam+/lam | sigma_a | sigma_0 | log2 trials | Lambda at a = 16, 32 | best a, bits at 2^-192"
              " | Lambda_s | log2 |e| | kB before, after")
        for r in table:
            top = {256 // b * b for b in r.bases}
            ranges = r.T < r.K <= r.m <= 256 and all(b % 2 for b in r.bases) and len(top) == 1 and r.lam < 2**19 and r.nb <= 11 \
                and 2**30 <= r.Z <= 2**46 and r.V >= 6 * 10**7 and min(r.vx) > 10**6 and 61 + 22.6 * r.filter**0.5 <= 2**20
            lp, wa, w0, widths = lam_plus(r.lam, r.K, r.bases), [], [], True
            for vx, vc, s in zip(r.vx, r.vc, r.part):
                rest = vc - s * s
                a2 = 1 / (1 / rest + lp / (vx - 10))
                z2 = (a2 + sqrt(a2 * a2 - 16 * a2)) / 2
                widths &= rest * s * s >= 4 * vc and z2 * (a2 - z2) >= 4 * a2 * (1 - mpf(2)**-200) and z2 >= 4
                wa.append(sqrt(a2)), w0.append(sqrt(z2))
            tr = [max(trials(r, h)[i] for h in range(1, r.T + 1)) for i in (0, 1)]
            lam = {a: cost_of_rejection(r, a) for a in (2**(k / 4) for k in range(8, 44))}
            bits = {a: float(x / a / log(2)) + 192 / (a * 255 / 256) for a, x in lam.items() if x is not None}
            best = min(bits, key=bits.get)
            lam_s = (QC * (2 * r.K + r.m) + 1) * (3840 * mpf(2)**-92.43 + mpf(2)**-118.1) + QS * r.K * comb(r.T, 2) * N1 * mpf(2)**-105.1
            e = 2 * r.L * TAU * 2**r.nb * 13 * (N1 * sqrt(32 * r.V) + 8 * N2 * sqrt(r.V)) + (r.off + 1) * r.nom / 2**20 + r.lnMZ
            before, after = 128 + 2560 * r.K + 4608 * r.m + 48 * (suite == 10), 5152 * r.K / exp(r.lnM)
            holds = ranges and widths and tr[1] <= 2.41 and lam[16.0] is not None and lam[16.0] <= 27 and lam_s < 0.02 and lg(e) < 50
            spoiled = cost_of_rejection(r, 16.0, mpf("0.9"))
            control = (spoiled is not None and spoiled <= 27) or trials(r, 1, mpf(1) / 5)[1] <= 5
            print(f"  {r.name} | {r.m} | {float(exp(r.lnM)):.4f} | {float(r.numax):.4f} | {float(lp / r.lam):.4f} | {float(wa[0]):.2f} {float(wa[1]):.2f}"
                  f" | {float(w0[0]):.2f} {float(w0[1]):.2f} | {tr[0]:.2f} {tr[1]:.2f} | {float(lam[16.0]):.1f} {float(lam[32.0]):.1f} | {best:.0f} {bits[best]:.1f}"
                  f" | {float(lam_s):.4f} | {lg(e):.1f} | {before / 1000:.0f} {float(after) / 1000:.0f} at most | {check(f'{suite} {r.name}', holds, control)}")


def matrices():
    Y = binomial(N1, 80) * mpf(2)**80
    phase = (np.arange(q, dtype=np.int64) * 2**16 + q // 2) // q % 2**16
    count = np.bincount(phase, minlength=2**16)
    run = np.cumsum(np.concatenate([count, count]))
    widest = int(max(run[4096:4096 + 2**16] - run[:2**16]))
    frac = mpf(2 * widest - 1) / q
    moves, none = lg(Y**2 * binomial(N2, 8) * frac**(8 * 210 - 8)), lg(Y**2 * frac**(8 * 210))
    print(f"offsets: log2 |Y| = {lg(Y):.2f}; an input has mass 2^{lg(2**12 / Y):.2f}; an interval holds at most {widest} values;"
          f" a matrix fails to separate with 2^{moves:.0f} (four moves), 2^{none:.0f} (none):",
          check("separation", widest == 523777 and moves < -3800 and 320**128 < q**47 and lg(2**12 / Y) < -535, 320**128 < q**46))
    k = mpf(6 * 10**7) / (2 * 941**2)
    print(f"smoothing at Sigma/2: power {float(k):.2f}, threshold 2^-12, failure 2^{12 - 401.4:.1f}:", check("very good", 12 * k >= 400 and 18 * k >= 600, 11 * k >= 400))
    t4, t9 = theta(4), theta(9)
    print(f"convolution: theta(4) = 2^{lg(t4):.2f}, a vector 2^{lg(3840 * 4.01 * t4):.2f}, with the hint's normalisers 2^{lg(3840 * 6.02 * t4):.2f};"
          f" theta(9) = 2^{lg(t9):.2f}, a vector 2^{lg(3840 * 2.01 * t9):.2f}:",
          check("convolution", lg(3840 * 4.01 * t4) < -98.5 and lg(3840 * 6.02 * t4) < -98 and lg(3840 * 2.01 * t9) < -238, lg(3840 * 4.01 * theta(3.9)) < -98.5))


def tail(n, p, below):
    return sum(binomial(n, k) * p**k * (1 - p)**(n - k) for k in range(max(0, below - 400), below)) * (1 + mpf(2)**-20)


def counts():
    short = max(lg(tail(280 * r.m, mpf(256 // r.bases[0] * r.bases[0]) / 256, 256 * r.m)) for t in ROWS.values() for r in t)
    fresh = lg(tail(403, mpf(1713) / 2048, 80))
    print(f"short streams: digits 2^{short:.0f}, offsets 2^{fresh:.0f}:",
          check("streams", short < -760 and fresh < -583, lg(tail(264 * 24, mpf(252) / 256, 256 * 24)) < -200))
    # Bernstein: more than 1.01 mu + c successes; Chernoff: fewer than n successes at mean 1.02 n + c. Least exponent over mu or n.
    grid = [mpf(2)**(k / mpf(8)) for k in range(0, 1800)]
    upper = lambda c: min((x / 100 + c)**2 / (2 * (x + (x / 100 + c) / 3)) for x in grid) / log(2)
    lower = lambda c: min((x / 50 + c)**2 / (2 * (x * 51 / 50 + c)) for x in grid) / log(2)
    print(f"caps: passing contents 2^-{float(upper(2**13)):.0f}, loops 2^-{float(lower(mpf(2)**18 / 17 * 0.999)):.0f}, opening trials 2^-{float(lower(mpf(2)**15)):.0f}:",
          check("caps", upper(2**13) > 200 and lower(mpf(2)**18 / 17 * 0.999) > 800 and lower(mpf(2)**15) > 1800, upper(2**12) > 200))
    for suite, w, nc in ((10, 8, 1), (13, 17, 16)):
        for lq in (128, 190, 216):
            Q, worst = mpf(2)**lq, {}
            for r in ROWS[suite]:
                passing = mpf("1.01") * Q / 2**w + 2**13
                J, na = passing + QC, min(r.K * passing, Q)
                loops = mpf("1.02") * (nc + 1) * na + 2**18
                terms = dict(J=J, factor=2 * mp.e * r.m * J * 2**12, eps2=na * (Q + nc * na) * mpf(2)**-535, eps4=loops * mpf(2)**-535,
                             matrix=(mp.e * J * 2**12 + 2 * QC + 3) * mpf(2)**-388,
                             col=(QC + 2) * (r.m * mpf(2)**-96 + r.K * mpf(2)**-236 + r.K * J * mpf(2)**-396))
                worst = {k: max(v, worst.get(k, 0)) for k, v in terms.items()}
            print(f"suite {suite}, Q_h = 2^{lq}: " + ", ".join(f"{k} 2^{lg(v):.1f}" for k, v in worst.items()))


CS = np.array([int(mp.nint(2**14 * cos(pi * e / 256))) for e in range(512)], np.int64)
AT = np.arange(256).reshape(-1, 1) * (2 * np.arange(128) + 1)


def narrow(d, lam):
    """Narrow of the specification, on all 128 roots at once."""
    K = len(d)
    re, im = ((d @ CS[(AT + turn) % 512]).transpose(2, 0, 1) for turn in (0, 384))
    dot = lambda x, y: np.einsum("sia,sla->sil", x, y)
    A, B = (2**28 * lam * np.eye(K, dtype=np.int64) - dot(re, re) - dot(im, im)) >> 17, (dot(re, im) - dot(im, re)) >> 17
    for p in range(K):
        g, x, y = A[:, p, p:p + 1], A[:, p, p + 1:], B[:, p, p + 1:]
        rest = np.diagonal(A, axis1=1, axis2=2)[:, p + 1:]
        if (g <= 0).any() or (rest <= 0).any() or (np.maximum(abs(x), abs(y)) > 2**11 * lam).any() or (x * x + y * y > g * rest).any():
            return False
        a, b = ((x << 30) // g)[:, :, None], (-(y << 30) // g)[:, :, None]
        A[:, p + 1:, p + 1:] -= (a * x[:, None, :] - b * y[:, None, :]) >> 30
        B[:, p + 1:, p + 1:] -= (a * y[:, None, :] + b * x[:, None, :]) >> 30
    return True


def narrow_test():
    """For random digits, find the least lam at which Narrow holds, and compare with the spectral norm in floating point."""
    rng, roots = np.random.default_rng(1), np.exp(1j * np.pi * AT / 256)
    print("Narrow: suite, size | rate on 60 draws | largest (norm - least lam that passes), allowed")
    for suite, table in ROWS.items():
        for r in (table[1], table[-1]):
            base = np.array(r.bases * 8).reshape(1, -1, 1)
            passed, excess, allowed = 0, -1e9, float(lam_plus(r.lam, r.K, r.bases)) - r.lam
            for trial in range(60):
                d = rng.integers(0, base, (r.K, r.m, 256)) - base // 2
                passed += narrow(d, r.lam)
                if trial < 6:
                    u = (d @ roots).transpose(2, 0, 1)
                    norm = np.linalg.eigvalsh(u @ u.conj().transpose(0, 2, 1)).max()
                    lo, hi = int(norm) - 400, int(norm) + 400
                    while hi - lo > 1:
                        lo, hi = (lo, (lo + hi) // 2) if narrow(d, (lo + hi) // 2) else ((lo + hi) // 2, hi)
                    excess = max(excess, norm - hi)
                    check("narrow", norm <= lam_plus(hi, r.K, r.bases), narrow(d, int(norm) - 400))
            print(f"  {suite}, {r.name} | {passed / 60:.2f} | {excess:.1f}, {allowed:.0f}")


def opening_test():
    """The exact chance T(y) on all of Z_q at one row, against the bound; then a small exact model."""
    r = ROWS[10][1]
    p, v = q // r.product, r.V + r.vx[1]
    freq = np.fft.fftfreq(q)
    teeth = np.zeros(q)
    teeth[(np.arange(-(r.product // 2), r.product // 2 + 1) * p) % q] = 1 / r.product
    cell = np.zeros(q)
    cell[:2**13] = 1
    T = np.fft.ifft(np.fft.fft(teeth) * np.fft.fft(cell) * np.exp(-2 * np.pi**2 * v * freq**2)).real
    bound = float(comb_bound(v, p, r.product, 2**13))
    print(f"opening, 2 of 3: largest T / bound = {T.max() / bound:.8f}, least T / bound = {T.min() / bound:.4f}:",
          check("comb", T.max() <= bound * (1 + 1e-9), T.max() <= float(comb_bound(v * 1.1, p, r.product, 2**13))))
    # One row a, modulus 257, secret part r1 in Z^3, noise r2, digits in base 3 and 5, cells of 16 values.
    mod, a, digits = 257, (41, 113, 200), [x + 3 * y for x in (-1, 0, 1) for y in (-2, -1, 0, 1, 2)]

    def spread(s1, s2):
        image = np.zeros(mod)
        image[0] = 1
        for coef, s in [(x, s1) for x in a] + [(1, s2)]:
            one = np.zeros(mod)
            for x in range(-400, 401):
                one[coef * x % mod] += np.exp(-(x - 0.3)**2 / (2 * s * s))
            image = np.fft.ifft(np.fft.fft(image) * np.fft.fft(one / one.sum())).real
        mass = [sum(image[(c + 17 * d) % mod] for c in range(32, 48)) for d in digits]
        return max(mass) / min(mass) - 1
    print(f"small model: digits given the cell are uniform within 1 + {spread(6, 3):.1e}; control, a narrow nonce: 1 + {spread(0.4, 3):.1e}:",
          check("small model", spread(6, 3) < 1e-6, spread(0.4, 3) < 1e-2))


def pass_rate():
    """The rate at which one draw of a piece passes the key check at N = T, on 4,000 draws (in floating point)."""
    rng, support, roots = np.random.default_rng(2), np.arange(-12, 13), np.exp(1j * np.pi * np.arange(256) / 256)

    def rate(r, off):
        draw = lambda v, n: rng.choice(support, (4000, n, 256), p=np.exp(-support**2 * 128 / v) / np.exp(-support**2 * 128 / v).sum())
        s1, s2 = draw(r.vp1, 7), 4 * draw(r.vp2, 8)
        power = lambda s: (abs(np.fft.fft(s * roots))**2).sum(1)
        g = (np.fft.ifft(power(s1) + 2 * power(s2)) / roots).real
        inside = np.all([(s.min((1, 2)) >= -2**r.nb) & (s.max((1, 2)) < 2**r.nb) for s in (s1, s2)], 0)
        return (inside & (60 * g[:, 0] + 2 * np.sqrt(r.filter * (g[:, 1:128]**2).sum(1)) < off * r.nom / 2**20)).mean()
    for suite, least in ((10, 0.95), (13, 0.77)):
        found = {r.name: rate(r, r.off) for r in ROWS[suite] if r.T == r.N}
        print(f"pass rate, suite {suite}: " + ", ".join(f"{k}: {v:.3f}" for k, v in found.items()) + ":",
              check("pass rate", min(found.values()) > least, rate(ROWS[suite][0], 0.9 * ROWS[suite][0].off) > least))


if __name__ == "__main__":
    rows(), matrices(), counts(), narrow_test(), opening_test(), pass_rate()
    print("failed: " + ", ".join(failed) if failed else "all checks hold, and all controls fail")
    sys.exit(bool(failed))
