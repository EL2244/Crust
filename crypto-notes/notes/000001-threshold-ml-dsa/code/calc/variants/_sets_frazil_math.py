"""Tables, moments, the geometry of the test and the loss of Frazil, for any parameter set (proofs/other-sets-frazil.md).

Units: the step of a part is 1. A table lies on the integers, or, if it is odd, on the integers plus a half. The sums are those of
moulin_tables_constants.py, on 64-bit mantissas.
"""
import contextlib
import io
from fractions import Fraction
from functools import lru_cache
from math import ceil, exp, log, log2, prod, sqrt
from pathlib import Path

import numpy as np
from mpmath import exp as mexp
from mpmath import mp, mpf

HERE, q, LD = Path(__file__).resolve().parent, 8380417, np.longdouble
V = {"__file__": str(HERE / "moulin_variants_table.py"), "__name__": "variants"}
_text = (HERE / "moulin_variants_table.py").read_text().replace("range(4)", "range(IDX[0])")
V["IDX"] = [4]
with contextlib.redirect_stdout(io.StringIO()):
    exec(_text.split("full = table")[0], V)
    exec("def deal" + _text.split("def deal")[1].split("full = table")[0], V)
    exec("class Wire" + _text.split("class Wire")[1].split('print("\\n2. Circuits')[0], V)
mp.prec = 400
deal, back, cut = V["deal"], V["back"], V["cut"]
ld = lambda x: LD(float(x)) + LD(float(x - mpf(float(x))))
frac = lambda v: mpf(Fraction(v).numerator) / Fraction(v).denominator if isinstance(v, str) else mpf(v)
SMALL, LARGE = (31, 37, 41, 43, 47), (41, 43, 47, 53, 59)
DIGITS = {16: ((4, 27), (4, 31), (4, 35), (5, 40)), 32: ((4, 27), (4, 31), (4, 35), (4, 39)), 64: ((4, 25), (4, 29), (4, 33), (4, 37)), 128: ((4, 27), (5, 32), (5, 37))}


@lru_cache(None)
def rows_table(t, var, bits, idx, odd):
    """Masses of 2^bits magnitudes in units of 2^-(t + idx), rounded down and cut to the most leading bits that go to rows of 2^idx cells."""
    var, h = frac(var), mpf(odd) / 2
    norm = sum(mexp(-(x + h) ** 2 / (2 * var)) for x in range(-200, 201))
    m = [int((1 + (x > 0 or odd)) * mexp(-(x + h) ** 2 / (2 * var)) / norm * 2 ** (t + idx)) for x in range(2 ** bits)]
    m[0] += 2 ** (t + idx) - sum(m)
    lead = next((s for s in range(t + idx, 12, -1) if deal(cut(m, s), t, 2 ** idx)), None)
    return None if lead is None else (tuple(cut(m, lead)), t + idx, lead, odd)


gates = lambda t, bits, idx: t - 1 + 2 ** idx - idx - 1 + bits      # rows in one block


def support(tab):
    m, bits, _, odd = tab
    xs = [mpf(sg * (2 * x + odd)) / 2 for x in range(len(m)) if m[x] for sg in ((1, -1) if x or odd else (1,))]
    return xs, [mpf(m[int(abs(x))]) / (1 + (x != 0)) / 2 ** bits for x in xs]


def psi(tab, var, s, shifts, orders, reach=80, fine=8):
    """For each shift: E l - 1, psi at each order, and the largest term at the two ends of the sum."""
    xs, pm = support(tab)
    var, S = frac(var), ld(mpf(s))
    p, z = np.array([ld(v) for v in pm]), np.arange(-reach * fine, reach * fine + 1).astype(LD) / fine
    d = z[:, None] - np.array([float(x) for x in xs], dtype=LD)
    base = np.exp(-d * d / (2 * S))
    den = base @ p
    mass, out = den / (fine * np.sqrt(2 * ld(mp.pi) * S)), []
    for nu in shifts:
        th, N = [-(2 * x * nu + nu * nu) / (2 * var) for x in xs], ld(nu)
        y = (base * np.expm1(np.array([ld(v) for v in th]) + d * N / S - N * N / (2 * S))) @ p / den
        terms = {o: mass * np.where(abs(o * y) < 1e-3, o * (o - 1) / 2 * y * y * (1 + (o - 2) * y / 3 + (o * y) ** 2 / 10), np.expm1(o * np.log1p(y)) - o * y) for o in orders}
        out.append((float(sum(v * mexp(w) for v, w in zip(pm, th)) - 1), {o: float(x.sum()) for o, x in terms.items()}, max(float(x[[0, -1]].max()) for x in terms.values())))
    return out


def ratios(tab, var, s, step, orders, sizes, **k):
    """The largest |E l - 1| / nu^2 and psi / nu^2 over the sizes of an entry."""
    res = psi(tab, var, s, [mpf(x) / step for x in sizes], orders, **k)
    assert max(r[2] for r in res) < 2.0 ** -200
    return max(abs(r[0]) / x ** 2 for r, x in zip(res, sizes)), {o: max(r[1][o] / x ** 2 for r, x in zip(res, sizes)) for o in orders}


def coin(L, G, k0, less=0, more=0):
    """The largest relative error of Pr[E >= y] over all integers y up to (G - 1 - k0) cells."""
    low, cap, u = 22 - G.bit_length() + 1, G - 1 - k0, mpf(L) / 2 ** 22

    def masses(x, bits):
        m = [int(v / sum(x) * 2 ** bits + mpf(1) / 2) for v in x]
        return [2 ** bits - sum(m[1:])] + m[1:]
    at = low - sum(w for w, _ in DIGITS[G])
    t = (LD(2 ** at) - np.arange(2 ** at, dtype=LD)) / LD(2 ** at)
    for w, b in DIGITS[G]:
        m = masses([mexp(-u * 2 ** at * j) for j in range(2 ** w)], b - less + more + w)
        t, at = np.concatenate([(LD(sum(m[j + 1:])) + LD(m[j]) * t) / LD(sum(m)) for j in range(2 ** w)]), at + w
    r = mexp(-u * 2 ** low)
    top, rise = masses([r ** j * (1 - r) for j in range(cap)] + [r ** cap], 44 - less + more + cap.bit_length()), np.exp(np.arange(len(t), dtype=LD) * ld(u))
    return max([float(abs((LD(sum(top[j + 1:])) + LD(top[j]) * t) / LD(sum(top)) * rise * ld(r ** -j) - 1).max()) for j in range(cap)] + [abs(float(top[cap] / mpf(sum(top)) / r ** cap - 1))])


def walk(primes, p2, G, count=40000):
    """arc / G - v / M_0 over v, as shares of the circle, at a level of 0.123 circles."""
    M0 = prod(primes)
    v = np.random.default_rng(5).integers(0, M0, count)
    d = sum((2 * p2 * (v % p * pow(M0 // p, -1, p) % p) + p) // (2 * p) for p in primes) % p2
    return (np.ceil(G * ((d + 2.5) / p2 + 0.123)) / G - v / M0 - 0.123 + 0.25) % 1 - 0.25


def lack_of(B, top, up, far, edge=2.0 ** -14):
    s = np.geomspace(2, 40 / B, 4000)
    over = exp(((s - 1) * np.log(s - 1) - s * np.log(s) + s * (s - 1) * B * B / 2 - (s - 1) * (top - edge)).min())
    return over + exp(-(top + up - edge - B * B / 2) ** 2 / (2 * B * B)) + exp(-(far + B * B / 2) ** 2 / (2 * B * B))


def lost(p0, lack, eps_t, off, x, o, level, Q=2.0 ** 65):
    e = eps_t + off + 2 * lack + 2.0 ** -100
    return Q * 1.01 * p0 * (2 * x / o + lack + o * e * e * (1 + p0 / (2 - 2 * p0))) / log(2) + level / o


def geometry(S, row, n0, P, cap, hoeff, p2=None, level=None):
    """Steps, circle, margin, ends, lack, the error of hidden roundings and the mean pass of a row among n0 seeds."""
    two, (v1, v2), G, k0, p2 = row["form"] == 2, row["v"], row["G"], row["k0"], p2 or row.get("p")
    d2 = row["k"] * q / 2 ** (row["n"] - row["w"])
    d1, primes, edge = d2 * row["rho"] / 2 ** row["w"], SMALL if n0 < 2 ** 15 else LARGE, 2.0 ** -14
    B, L, M0 = row["nu"] / (sqrt(v1) * d1), 2 ** row["n"] / (v1 * d1), prod(primes)
    W2, W1, top, w = S.TAU + S.TAU ** 2 + 4 * cap, 2 * S.TAU + 1 + 2 * sqrt(127 * cap), (level or row["level"]) * B, L / G
    eta = L * (hoeff * sqrt(n0 * (2.0 ** -44 + two * W2 / M0 ** 2)) + (ceil(W1 / 2) / M0 if two else (S.TAU + 2) // 2 * (n0 + 1) / P))
    far = (G - 2 - k0) * w - top - 2 * eta - (5 * L / p2 if two else 0) - edge
    hid = ((L / 2 ** 22) ** 2 + W2 * (L / M0) ** 2) / 8 if two else S.TAU / 2 * L / P + (L / 2 ** 22) ** 2 / 8
    gap = walk(primes, p2, G) if two else (np.arange(1000) + 0.5) / 1000 / G
    assert not two or (gap.min() >= -1e-12 and gap.max() <= 1 / G + 5 / p2 and L * (W1 / M0 + 2.0 ** -22) < edge / 2)
    return dict(B=B, L=L, top=top, eta=eta, far=far, wrap=-(far - B * B / 2) ** 2 / (2 * B * B) / log(2), lack=lack_of(B, top, k0 * w, far), hid=1.01 * hid, p0=exp(-top),
                mean=exp(-top - eta) * float(np.exp(-L * gap).mean()), d1=d1, d2=d2, W2=W2, W1=W1)


def xi(S, row, parts, o, mean=True):
    """Bounds on |N - 1| and on the sum of psi for each admitted c, and on Xi: in the mean over c, or for each c."""
    rho, nu, cap = row["rho"], row["nu"], row["caps"][0] / row["weights"][0]
    off, most = 1.01 * nu * nu * max(parts[0][0], parts[1][0] / rho), nu * nu * max(parts[0][1][o], parts[1][1][o] / rho)
    avg = S.TAU * max(parts[0][1][o] * X + parts[1][1][o] * (cap - X) / rho for X in (0, S.ETA ** 2 * 256 * S.L))
    return off, most, (avg if mean else most) + (1.01 * o * off + most) ** 2 + 1.03 * o * off * off


def both(S, row, orders, sizes, **k):
    d2 = mpf(row["k"]) * q / 2 ** (row["n"] - row["w"])
    steps, out = (d2 * row["weights"][1] / row["weights"][0] / 2 ** row["w"], d2), []
    for i in (0, 1):
        var = row["var"][i]
        out.append(ratios(rows_table(row["t"][i], var, row["m"][i], row["idx"][i], row["odd"]), var, str(row["s"][i]), steps[i], orders, sizes, **k))
    return out


TW = np.exp(1j * np.pi * np.arange(256) / 256)
auto = lambda x: np.rint((np.fft.ifft((abs(np.fft.fft(x * TW)) ** 2).sum(-2)) * TW.conj()).real)


def correlations(S, rng, count=40000):
    """The first 128 coefficients of the sums of s s^* over the first and over the second part, for stock keys."""
    return [np.concatenate([auto(rng.integers(-S.ETA, S.ETA + 1, (4000, n, 256)))[:, :128] for _ in range(count // 4000)]) for n in (S.L, S.K)]
