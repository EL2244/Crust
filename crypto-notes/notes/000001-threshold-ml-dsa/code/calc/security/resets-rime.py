# Figures and an exact toy for sections 2 and 3 of proofs/resets-rime.md.
# Command, from code/: python3 calc/security/resets-rime.py
# Part 1: the term for equal tokens under the hedge. Part 2: the flip with tags and no gates, row by row.
# Part 3: the step that arms one of two candidate sessions, counted exactly on a toy, with controls.
import runpy
import sys
from fractions import Fraction as F
from itertools import product
from math import exp, lcm, log2
from pathlib import Path

ROWS = runpy.run_path(str(Path(__file__).resolve().parent.parent / "rime" / "constants.py"))["ROWS"]

bad = []
def check(name, ok):
    print(f"{name}: {'ok' if ok else 'FAIL'}")
    if not ok: bad.append(name)

print("Part 1. The hedge, at Q_off = 2^92")
for lm in (0, 20, 68):
    new, uniform = 92 + lm - 257, log2(2.0**(92 + lm - 256) + 2.0**(3 * 92 - 512))
    print(f"m = 2^{lm}: bytes that never repeat 2^{new}, uniform bytes 2^{uniform:.1f}")
print(f"a birthday on 32-byte values among 2^68 Commits under each of 2^24 keys: 2^{24 + 2 * 68 - 1 - 256}")
print(f"with no seed in the hash, a collision on 32 bytes: 2^{256 // 2} calls, 2^{256 / 3:.1f} quantum queries")

def rho(M, h):
    return (M**h - 1 + (h - 1) * (M - 1)) / ((M - 1) * (M**h - h))

print()
print("Part 2. T of N: M; least M^h - h; rho and its h; bits more on SelfTargetMSIS; 1.51 (1 + rho); bytes of gates")
worst = {}
for name, text in ROWS.items():
    print(name)
    for line in text.split("\n")[1:-1]:
        T, N, K, V, lnMZ = map(int, line.split()[:5])
        L = lcm(*range(1, min(T, N - T + 1) + 1))
        M = exp(lnMZ / (64 * L * L * V))
        room = min(M**h - h for h in range(1, T + 1))
        if room <= 0:
            print(f"  {T} of {N}: {M:.4f}; {room:.3f}; the condition is not met")
            continue
        r, h = max((rho(M, h), h) for h in range(1, T + 1))
        bits = log2((1 + r) / (1 + 1 / (M - 1)))
        worst[name] = max(worst.get(name, (0, 0)), (bits, 1.51 * (1 + r)))
        print(f"  {T} of {N}: {M:.4f}; {room:.3f}; {r:.3f} at h = {h}; {bits:.2f}; {1.51 * (1 + r):.1f}; {48 * (T - 1)}")
first = next(iter(ROWS))
check("parameter sets 1 and 2: at most 1.6 bits more and a factor under 11.6", worst[first][0] < 1.6 and worst[first][1] < 11.6)

# The toy. The last image w is uniform in Z_3, and a summed response z meets w = z - c t - rest[k], so smoothing is exact.
# Candidate k has two inputs (mu[k], w + shift[k] + i). A value is a challenge in 0..2, and 0 fails the filter.
# The pick is the passing input with the larger value, the first at a tie. Two honest signers have coins of bias 1/M.
Q, T_IMG, H, J = 3, 1, 2, 2
def inputs(k, w, s): return [(s["mu"][k], (w + s["shift"][k] + i) % Q) for i in range(2)]
def pick(k, w, vals, s):
    xs = [(vals[x], -i, x) for i, x in enumerate(inputs(k, w, s)) if vals[x]]
    return max(xs)[2] if xs else None
def outcomes(s):
    for w in range(Q):
        xs = sorted({x for k in range(J) for x in inputs(k, w, s)})
        for v in product(range(3), repeat=len(xs)):
            yield w, dict(zip(xs, v)), F(1, Q * 3**len(xs))
coin = lambda b, M: (1 / M)**sum(b) * (1 - 1 / M)**(H - sum(b))
ONES = (1,) * H

def loop(k, s):
    """Masses of the kept pair (image, values) under the label k, from the steps of a simulated trial."""
    win, p1 = {}, sum(m for w, v, m in outcomes(s) if pick(k, w, v, s))
    for idx, c, z in product(range(2), range(3), range(Q)):
        w = (z - c * T_IMG - s["rest"][k]) % Q
        drawn = inputs(k, w, s)[idx]
        others = sorted({x for kk in range(J) for x in inputs(kk, w, s)} - {drawn})
        for v in product(range(3), repeat=len(others)):
            vals = dict(zip(others, v)); vals[drawn] = c
            if pick(k, w, vals, s) == drawn:
                key = (w, tuple(sorted(vals.items())))
                win[key] = win.get(key, 0) + F(1, 2 * 3 * Q * 3**len(others))
    total = sum(win.values())
    return lambda w, v: p1 * win.get((w, tuple(sorted(v.items()))), 0) / total

def compare(s, M, plain_coins=False, both=False):
    """The largest gap between the two games, over each outcome, each candidate that completes and each vector of coins,
    and the largest ratio of the flip."""
    p, loops, gap, ratio = (1 / M)**H, [loop(k, s) for k in range(J)], F(0), F(0)
    for w, v, m in outcomes(s):
        picks = [pick(k, w, v, s) for k in range(J)]
        armed_at = [p * (loops[k](w, v) if picks[k] else m) for k in range(J)]   # the mass of (outcome, label k)
        zero = (1 - J * p) * m                                              # the mass of (outcome, label 0)
        gap = max(gap, abs(sum(armed_at) + zero - m))
        for k in range(J):
            if not picks[k]: continue
            armed = sum(armed_at) if both else armed_at[k]
            rest = sum(armed_at) + zero - armed
            for b in product((0, 1), repeat=H):
                if plain_coins: sim = rest * coin(b, M) + (armed if b == ONES else 0)
                else: sim = armed if b == ONES else rest * coin(b, M) / (1 - p)
                gap = max(gap, abs(sim - m * coin(b, M)))
            # the flip at the input picks[k], when k completes and signer 1 never answers
            b = (1,) * (H - 1) + (0,)
            given = coin(b, M) / (1 - p)
            src = armed_at[k] + sum(armed_at[kk] * given for kk in range(J) if kk != k and picks[kk] == picks[k])
            ratio = max(ratio, src / (zero * given))
    return gap, ratio

print()
print("Part 3. Two candidates, two honest signers, M = 8/5; the gap between the games and the ratio of the flip")
M = F(8, 5)
cases = {"other messages": dict(mu=(0, 1), shift=(0, 0), rest=(0, 1)),
         "equal inputs, other tokens": dict(mu=(0, 0), shift=(0, 0), rest=(0, 1)),
         "one shared input": dict(mu=(0, 0), shift=(0, 1), rest=(0, 0))}
for name, s in cases.items():
    gap, ratio = compare(s, M)
    print(f"{name}: gap {gap}, ratio {float(ratio):.4f}, rho {float(rho(M, H)):.4f}")
    check("  no gap, and the ratio within rho", gap == 0 and ratio <= rho(M, H))
check("rho is reached on equal inputs", compare(cases["equal inputs, other tokens"], M)[1] == rho(M, H))
g1, g2 = compare(cases["other messages"], M, plain_coins=True)[0], compare(cases["other messages"], M, both=True)[0]
print(f"controls: plain coins beside another label leave a gap of {float(g1):.5f}, and one label for both candidates {float(g2):.5f}")
check("both controls are seen", g1 > 0 and g2 > 0)
print("failed: " + ", ".join(bad) if bad else "all checks hold")
sys.exit(bool(bad))
