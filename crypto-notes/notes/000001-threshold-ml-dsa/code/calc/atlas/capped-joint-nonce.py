"""Numbers for proofs/atlas-estimates.md: what a cap on signatures saves the test on one number.

Run:  python3 capped-joint-nonce.py              prints the figures and checks them
      python3 capped-joint-nonce.py --controls   takes the larger parameter set, a cap of 2^45 and a life of 2^70; each check must then fail

The log-ratio theta is normal with mean -B^2/2 and deviation B = 0.0523 (the bound B of specs/moulin-signing.md, rounded up). The test is
exact up to theta = k B, so a pass takes M = exp(k B) nonces in the mean, and the mass E(e^theta - M)^+ / M is lost.
Moulin takes k = 9 for 2^60 attempts (proofs/moulin-rejection.md, section 2.3). The Renyi step charges the lost mass once for
each attempt, so a key with fewer attempts may lose more in each, at the same total. A signature takes 1.76 attempts at 17
signers (code/calc/moulin/rates.out), and a capped key takes fewer, in the ratio of M. A block of the nonce costs about chi^2 (section 9.4 of that file), so its distance chi
from a Gaussian may grow as the root of the attempts saved.
The standard's tests in secret, by the same rule: both boxes keep a margin m under the 196 of FIPS 204, an attempt passes with
chance (1 - m / (gamma1 - 196 + m))^1280 (1 - m / gamma2)^1536, and the mass beyond the margin is lost. This needs a test on the
low bits that reads w0 - c s2 over the integers. If it reads a value that wraps, a shift past the margin can pass across a cut,
and the bound gains this chance for each attempt. The last part keeps that term at 2^-64 in all on the low bits. The shift of a
coefficient is a sum of 49 values uniform on [-4, 4], which averages over keys and challenges.
"""
from fractions import Fraction

from mpmath import exp, findroot, log

from _plain_cut import CONTROLS, check, close, tail

B, CAP, ATTEMPTS = (0.0627, 2**45, 1.76) if CONTROLS else (0.0523, 2**30, 1.76)
lost = lambda k: tail(k - B / 2) / exp(k * B) - tail(k + B / 2)
total = 2**60 * lost(9)
rate = lambda x: ATTEMPTS * exp((x - 9) * B)                                  # attempts of a signature at k = x
k = findroot(lambda x: log(CAP * rate(x) * lost(x) / total), 6.5)
before, after = exp(9 * B), exp(k * B)
print(f"9 deviations: M = {float(before):.3f}, lost mass 2^{float(log(lost(9), 2)):.1f}")
print(f"capped key: {float(k):.2f} deviations, M = {float(after):.3f}, lost mass 2^{float(log(lost(k), 2)):.1f}, "
      f"{float(100 * (1 - after / before)):.1f}% fewer attempts")
others = []
for e in (20, 40):
    x = findroot(lambda x: log(2**e * rate(x) * lost(x) / total), 6.5)
    others.append(round(float(exp(x * B)), 2))
    print(f"cap 2^{e}: {float(x):.2f} deviations, M = {float(exp(x * B)):.3f}")
check("M is 1.60 at 9 deviations", round(float(before), 2) == 1.60)
check("a cap of 2^30 signatures needs 6.5 deviations", round(float(k), 1) == 6.5)
check("M falls to 1.40", round(float(after), 2) == 1.40)
check("that saves an eighth of the attempts", 0.12 <= 1 - after / before < 0.13)
check("the lost mass rises from 2^-70.7 to 2^-41.4", [round(float(log(lost(x), 2)), 1) for x in (9, k)] == [-70.7, -41.4])
check("caps of 2^20 and 2^40 give 1.32 and 1.47", others == [1.32, 1.47])
room = float(log(2**60 / (CAP * rate(k)), 2)) / 2
print(f"chi may grow 2^{room:.1f} times")
check("chi may grow over 2^14 times", 14 < room < 15)

shifts = {0: 1}
for _ in range(49):
    shifts = {x: sum(shifts.get(x - v, 0) for v in range(-4, 5)) for x in range(min(shifts) - 4, max(shifts) + 5)}
BOUND, GAMMA2 = 2**19 - 196, 261888
attempts = lambda m: 1 / ((1 - m / (BOUND + m)) ** 1280 * (1 - m / GAMMA2) ** 1536)
beyond = lambda m: float(sum(Fraction(n * (abs(x) - m), 9**49) for x, n in shifts.items() if abs(x) > m))
box_lost = lambda m: beyond(m) * (1280 / (2 * BOUND) + 1536 / (2 * (GAMMA2 - m))) / attempts(m)
lasting = next(m for m in range(40, 197) if 2**60 * box_lost(m) <= total)
capped = next(m for m in range(40, 197) if CAP * attempts(m) * box_lost(m) <= total)
print(f"the standard's tests: margin {lasting} and {attempts(lasting):.2f} attempts for 2^60 attempts, margin {capped} and "
      f"{attempts(capped):.2f} under the cap; {attempts(196):.2f} at 196")
check("the margin falls from 148 to 114, and the attempts from 3.4 to 2.6",
      (lasting, capped, round(attempts(lasting), 1), round(attempts(capped), 1)) == (148, 114, 3.4, 2.6))
check("for 2^64 attempts the rule gives 152, under the 160 that proofs/key-only.md proves with a test on the key",
      next(m for m in range(40, 197) if 2**(70 if CONTROLS else 64) * box_lost(m) <= total) == 152)
mixed = lambda first, second: 1 / ((1 - first / (BOUND + first)) ** 1280 * (1 - second / GAMMA2) ** 1536)
crossed = lambda m: beyond(m) * 1536 / (2 * (GAMMA2 - m))                     # for each attempt that passes
wrapping = []
for passes, first in ((2**60 / attempts(lasting), lasting), (CAP, capped)):
    second = next(m for m in range(40, 197) if passes * crossed(m) <= 2.0**-64)
    wrapping.append((second, mixed(first, second)))
print(f"a test on low bits that wraps: margin {wrapping[0][0]} and {wrapping[0][1]:.2f} attempts, then margin {wrapping[1][0]} and "
      f"{wrapping[1][1]:.2f} under the cap, {100 * (1 - wrapping[1][1] / wrapping[0][1]):.0f}% fewer")
check("with a wrap the margin on low bits falls from 184 to 168, and the attempts from 4.2 to 3.5",
      [(m, round(x, 1)) for m, x in wrapping] == [(184, 4.2), (168, 3.5)])
close()
