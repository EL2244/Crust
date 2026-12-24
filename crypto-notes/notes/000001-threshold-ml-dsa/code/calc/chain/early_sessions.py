"""The rate of the test, and the factor of early sessions, for the group key on every block (proofs/group-key.md, Theorem 1; specs/group-key.md, section 1).
Run: python3 calc/chain/early_sessions.py   (from code/; a second).
p_0(v) is the chance that the test accepts at an opened value v, and a forgery on an unreleased attempt is useful with chance 1 - p_0(v) (proofs/moulin-signing.md, Lemma 9).
Controls: with all admitted cells the same sums give the rates that the signing layer prints for its own sets."""
import sys
from math import ceil, exp, expm1, sqrt

q = 8380417
P = 240 * q * 2**13 + 1
J, OMEGA, CELL = 2**31, 3 * 2**42, 2**37
ENDS = [min(CELL * j, P) for j in range(121)]
good = True


def check(name, ok):
    global good
    good &= ok
    print("ok  " if ok else "FAIL", name)


def rates(var, B, kept=None):
    """Largest and mean p_0(v) over a uniform v. The admitted cells change only at the cuts, and between two cuts p_0 falls as exp(-v/U)."""
    U = 6 * var
    c = (expm1(J / U) * U / J) ** 4 * -expm1(-J / U) * U / J / -expm1(-OMEGA / U)
    lo, hi = ceil(9 * B * U) + 4 * J, OMEGA - ceil(16.8 * B * U)
    cuts = sorted({(x + w + d) % P for x in ENDS for w in (lo, hi) for d in (-1, 0)} | {0})
    top = mean = 0.0
    least = 120
    for a, b in zip(cuts, cuts[1:] + [P]):
        cells = sorted(((a - ENDS[j + 1] + 1) % P, ENDS[j + 1] - ENDS[j]) for j in range(120) if lo <= (a - ENDS[j + 1] + 1) % P <= (a - ENDS[j]) % P < hi)
        least = min(least, len(cells))
        p = c * sum(exp(-x / U) * -expm1(-w / U) for x, w in cells[:kept])
        top, mean = max(top, p), mean + p * -expm1(-(b - a) / U) * U / P
    return top, mean, least


for name, B, top, mean in (("small set", 0.0522628, 0.6064, 0.591), ("lopsided key, up to 32 signers", 0.04283114, 0.666, 0.6488)):
    t, m, _ = rates(472433829120, B)
    check("control, %s, all cells: largest %.4f, mean %.4f, against %g and %g" % (name, t, m, top, mean), top - 0.002 < t < top + 0.0001 and abs(m - mean) < 0.0005)

var = 477308375200  # the nonce on lines, 18 directions
B = ceil(1e6 * sqrt(4 * (49 * 16 * 205062 + 2 * sqrt(1250 * 256 * 2441406250)) / var)) / 1e6  # from the caps of the lopsided key at the scales (4, 20)
check("B = %.6f" % B, B == 0.042612)
top, mean, least = rates(var, B, 60)
check("at least %d cells are admitted, and 60 are kept" % least, least >= 60)
check("largest p_0(v) %.4f, so the factor 1/(1 - p_0) is %.3f, under 2.85" % (top, 1 / (1 - top)), 1 / (1 - top) < 2.85)
print("the test accepts %.4f of attempts, %.2f attempts for a pass" % (mean, 1 / mean))
print("K attempts all fail the test:", ", ".join("K = %d: %.3f" % (k, (1 - mean) ** k) for k in (1, 2, 3)))
sys.exit(0 if good else 1)
