"""The nonce table, the test and the loss of Serac (proofs/serac.md).

Run:  python3 moulin_cores_table.py   (about two minutes)

Units: the step of the nonce is 1. A coordinate x has the table p, the test weighs it by exp(theta), and a hidden real Gaussian of
variance s is added. l is the ratio of this density to that of the same table with no shift, and psi = E (l^a - 1 - a (l - 1)).
Integrals are sums at the step 1/8 on integers of 1,500 bits. An entry of c s1 is an integer of size at most 196, and the table is
even, so section 3 runs over all shifts that can occur.
"""
import sys
from math import ceil, exp, expm1, log, log2, sqrt

import numpy as np
from mpmath import mp, mpf
from mpmath import exp as mexp

mp.prec = 1600
q, SIG2, NU, TESTS, ONE, bad = 8380417, 9, 843, 2.0 ** 65, 1 << 1500, []
P, SHORT, STEP, REACH = 330 * 2 ** 17 * q + 1, 15 * 2 ** 17 * q + 1, 8, 72
fix = lambda x: int(x * ONE)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def alias(masses, t):
    """Thresholds of t bits and aliases for masses in units of 2^-t over the number of cells, and the masses that they give."""
    n, full = list(masses), 1 << t
    small, large, keep, to = [j for j, x in enumerate(n) if x < full], [j for j, x in enumerate(n) if x >= full], [full] * len(n), list(range(len(n)))
    while small:
        a, b = small.pop(), large.pop()
        keep[a], to[a], n[b] = n[a], b, n[b] - (full - n[a])
        (small if n[b] < full else large).append(b)
    back = list(keep)
    for j in range(len(n)):
        back[to[j]] += full - keep[j]
    return keep, to, back


def table(t, var=SIG2):
    """Masses of the 32 magnitudes in units of 2^-(t + 5), rounded down, with the remainder at 0."""
    norm = sum(mexp(-mpf(x * x) / (2 * var)) for x in range(-200, 201))
    m = [int((1 + (x > 0)) * mexp(-mpf(x * x) / (2 * var)) / norm * 2 ** (t + 5)) for x in range(32)]
    rest = 2 ** (t + 5) - sum(m)
    m[0] += rest
    return m, rest / 2 ** (t + 5)


def moments(m, t, s, shifts, orders):
    """For each shift: E l - 1, and psi at each order."""
    xs, zs = np.arange(-31, 32), np.arange(-REACH * STEP, REACH * STEP + 1)
    p = [mpf(m[abs(x)]) / (1 + (x != 0)) / 2 ** (t + 5) for x in xs]
    at = zs[:, None] - STEP * xs[None, :] + (REACH + 31) * STEP
    far = (REACH + 31) * STEP
    plain = [fix(mexp(-(mpf(i) / STEP) ** 2 / (2 * s))) for i in range(-far, far + 1)]
    base, scale, out = np.array(plain, dtype=object)[at].dot(np.array([fix(v) for v in p], dtype=object)), STEP * mp.sqrt(2 * mp.pi * s) * ONE * ONE, []
    mass = np.array([float(b / scale) for b in base])
    for nu in shifts:
        w, moved = [v * mexp(-(2 * int(x) * nu + nu * nu) / (2 * SIG2)) for v, x in zip(p, xs)], []
        ratio, g = fix(mexp(nu / (STEP * s))), fix(mexp(-far * nu / (STEP * s) - nu * nu / (2 * s)))
        for v in plain:      # the density at u - nu is that at u times exp(u nu / s - nu^2 / 2s)
            moved.append(v * g >> 1500)
            g = g * ratio >> 1500
        y = np.array([(a - b) / b for a, b in zip(np.array(moved, dtype=object)[at].dot(np.array([fix(v) for v in w], dtype=object)), base)])
        near = lambda o: o * (o - 1) / 2 * y * y * (1 + (o - 2) * y / 3 + (o * y) ** 2 / 10)
        out.append((float(sum(w) - 1), {o: float(mass @ np.where(abs(o * y) < 1e-3, near(o), np.expm1(np.minimum(o * np.log1p(y), 600)) - o * y)) for o in orders}))
    return out


def coin(u, bits=47):
    """The largest relative error of a tail of the capped geometric coin: ten tables of 16 and a cap bit, at 'bits' compared bits."""
    worst = mpf(0)
    for g in range(10):
        w = [mexp(-u * j * 16 ** g) for j in range(16)]
        n = [int(x / sum(w) * 2 ** (bits + 4) + 0.5) for x in w]
        n[0] += 2 ** (bits + 4) - sum(n)
        assert alias(n, bits)[2] == n
        worst += max(abs(a / mpf(2) ** (bits + 4) * sum(w) / x - 1) for a, x in zip(n, w))
    return float(worst + mpf(2) ** -(bits + 1) / min(mexp(-u * 2 ** 40), 1 - mexp(-u * 2 ** 40)))


def lack(B, level, cell, edge=2.0 ** -16):
    """Chernoff's bounds on E (e^theta - e^(level - edge))_+ and on E e^theta beyond each end of the range, and the chance below the far end."""
    s, top = np.geomspace(2, 40 / B, 4000), level - edge
    over = ((s - 1) * np.log(s - 1) - s * np.log(s) + s * (s - 1) * B * B / 2 - (s - 1) * top).min()
    end, far = top + cell * 63 / 64, 30 * cell - level - edge
    return (exp(over), exp(-(end - B * B / 2) ** 2 / (2 * B * B)), exp(-(far + B * B / 2) ** 2 / (2 * B * B))), far, -(far - B * B / 2) ** 2 / (2 * B * B) / log(2)


def prime(n):
    return all(pow(a, n - 1, n) == 1 for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37))


print("1. The key test: caps on Gamma_0 and on the sum of Gamma_d^2, with 49 a + 2 sqrt(1700 b) <= %d^2" % NU)
rng, tw = np.random.default_rng(1), np.exp(1j * np.pi * np.arange(256) / 256)
G = (np.fft.ifft((abs(np.fft.fft(rng.integers(-4, 5, (40000, 5, 256)) * tw)) ** 2).sum(1)) * tw.conj()).real
g0, g2 = G[:, 0], (G[:, 1:128] ** 2).sum(1)
room = lambda a: int(((NU * NU - 49 * a) / 2) ** 2 / 1700)
rate, a = max((float(((g0 <= a + 0.5) & (g2 <= room(a) + 0.5)).mean()), a) for a in range(8800, 9400, 25))
check(f"a = {a:,}, b = {room(a):,}: {rate:.3f} of stock keys pass, which costs {-log2(rate):.3f} bit", rate > 0.97)

check(f"P = 330 2^17 q + 1 has {log2(P):.2f} bits and passes twelve Fermat tests", prime(P))
ORDERS, rows = sorted({round(2 ** (i / 4)) for i in range(4, 41)}), {}      # 2 to 1,024, the range of the theorem
print("\n2. Rows at the level 9.05 B: k | step | g | B | circle, nats and over B | level | log2 lambda_0, with its three parts | far end, log2 of the chance below it | mean and largest pass")
print("   | log2 of the error of a tail of E, of eps_t, of the known offset; eps_t with the prime 15 2^17 q + 1 and 45 bits")
for k in (320, 384, 480):
    step, unit = k * q / 2 ** 17, mpf(2 ** 17) / (SIG2 * mpf(k) * q / 2 ** 17) / 2 ** 41
    B, L = NU / (3 * step), 2 ** 17 / (SIG2 * step)
    (parts, far, wrap), known = lack(B, 9.05 * B, L / 64), 5200300 * L / 2 ** 41 + 49 * 5200301 * L / P
    rows[k] = dict(step=step, lack=sum(parts), top=exp(-9.05 * B + 2.0 ** -16), eps={x: coin(unit, bits) + L / 2 ** 42 + 24.5 * L / x for x, bits in ((P, 47), (SHORT, 45))})
    print(f"   {k} | {step:.0f} | {330 * 2 ** 16 // k:,} | {B:.5f} | {L:.4f}, {L / B:.1f} | {9.05 * B:.4f} | {log2(sum(parts)):.1f}: " + ", ".join("%.1f" % log2(x) for x in parts) + f" | {far / B:.1f} B, {wrap:.0f}"
          f" | {exp(-9.05 * B) * -expm1(-L / 64) / (L / 64):.3f}, {rows[k]['top']:.3f} | {log2(coin(unit)):.1f}, {log2(rows[k]['eps'][P]):.1f}, {log2(known):.1f}; {log2(rows[k]['eps'][SHORT]):.1f}")
    assert 330 * 2 ** 16 % k == 0 and known < 2.0 ** -16


def sums(row, res, shifts):
    """Xi by order and |N - 1|, for all shifts of norm at most NU: the largest value over nu^2, times NU^2."""
    size = (NU / row["step"]) ** 2
    off = size * max(abs(r[0]) / float(nu) ** 2 for r, nu in zip(res, shifts))
    return {o: expm1(min(size * max(r[1][o] / float(nu) ** 2 for r, nu in zip(res, shifts)), 50)) * (1 + 2 * o * off) + (o * off) ** 2 for o in res[0][1]}, off


def loss(row, xi, off, level, modulus=P):
    """Bits lost at an advantage of 2^-level and the best order, at 1.01 (2 Xi / a + lambda_0 + a eps^2 (1 + p / 2(1 - p))) for a test."""
    e, p = row["eps"][modulus] + off + row["lack"], row["top"]
    return min((TESTS * 1.01 * (2 * xi[o] / o + row["lack"] + o * e * e * (1 + p / (2 - 2 * p))) / log(2) + level / o, o) for o in xi)


print("\n3. The main case, 60 compared bits and s = 1.7, over all shifts 1 to 196: k | log2 Xi at the orders 2 and 1,024 | x with Xi <= a^2 2^-x for 2 <= a <= 1,024 | log2 |N - 1| | bits lost at 2^-128, 2^-192")
print("   psi / a(a - 1) grows with a where l > 1 and falls where l < 1, so it is at most its value at 1,024 plus that at 2")
m, rest = table(60)
check(f"the alias rule returns the masses; the remainder at 0 is 2^{log2(rest):.1f}, and the last magnitude with mass is {max(j for j in range(32) if m[j])}", alias(m, 60)[2] == m)
for k, row in rows.items():
    shifts = [mpf(x) / row["step"] for x in range(1, 197)]
    xi, off = sums(row, moments(m, 60, mpf("1.7"), shifts, (2, 1024)), shifts)
    x = -log2(xi[1024] / (1024 * 1023) + xi[2] / 2)
    a, b = (loss(row, {o: o * o * 2.0 ** -x for o in range(64, 1025, 64)}, off, level) for level in (128, 192))
    check(f"{k} | {log2(xi[2]):.1f}, {log2(xi[1024]):.1f} | {x:.1f} | {log2(off):.1f} | {a[0]:.2f} (order {a[1]}), {b[0]:.2f} ({b[1]})", b[0] < 0.4)
print("\n4. Other choices at k = 320, on five shifts: t, s | bits lost at 2^-128 and 2^-192 (order); with the short prime and 45 bits")
shifts, found = [mpf(x) / rows[320]["step"] for x in (12, 49, 98, 147, 196)], {}
for t, s, var in ((52, "1.7", 9), (56, "1.7", 9), (58, "1.7", 9), (60, "1.7", 9), (62, "1.7", 9), (60, "1.3", 9), (60, "1.5", 9), (60, "1.6", 9), (60, "1.8", 9), (60, "1.7", mpf("9.0001"))):
    xi = sums(rows[320], moments(table(t, var)[0], t, mpf(s), shifts, ORDERS), shifts)
    found[t, s, var == 9] = x = [loss(rows[320], *xi, level, modulus) for modulus in (P, SHORT) for level in (128, 192)]
    print(f"   {t}, {s}" + ("" if var == 9 else ", a table at the variance 9.0001") + " | %.3g (%d), %.3g (%d); %.3g (%d), %.3g (%d)" % tuple(v for y in x for v in y), flush=True)
check("controls: at 2^-192 a hidden variance of 1.3, 52 compared bits and a table at another variance lose over ten times the %.2f bit of the main case, and 56 bits do not" % found[60, "1.7", True][1][0],
      min(found[60, "1.3", True][1][0], found[52, "1.7", True][1][0], found[60, "1.7", False][1][0]) > 10 * found[60, "1.7", True][1][0] > found[56, "1.7", True][1][0])
sys.exit(1 if bad else 0)
