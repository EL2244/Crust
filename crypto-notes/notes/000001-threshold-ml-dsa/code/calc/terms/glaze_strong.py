"""Closing arithmetic for proofs/glaze-strong.md, glaze-vole.md, glaze-vole-steps.md and graupel.md.

Run: python3 glaze_strong.py (needs mpmath)
Prices, losses and fixed work are read from outputs in calc/margins and calc/variants. All other inputs are constants of the page that a line names.
Each line gives the value as a power of two, or in bits, beside the figure of the page, and the script stops if a figure is not met.
Controls: four planted changes must miss their figure.
"""
import re
from pathlib import Path

from mpmath import binomial, ceil, exp, floor, log, mp, mpf

mp.prec = 700
two = mpf(2)
lg = lambda x: log(x, 2)
pw = lambda s: two**mpf(s)
CALC = Path(__file__).resolve().parent.parent


def read(name, pattern):
    """The numbers that a pattern finds in a stored output."""
    return [mpf(x) for x in re.search(pattern, (CALC / name).read_text(), re.M).groups()]


def under(label, value, figure):
    print(f"   {label}: 2^{float(lg(value)):.2f}, under 2^{figure}")
    assert value < pw(figure), label


def near(label, bits, figure, how=None):
    """bits gives figure when rounded to its digits: to the nearest, or by how (floor or ceil)."""
    scale = 10 ** len(figure.partition(".")[2])
    got = (how or (lambda x: floor(x + mpf(1) / 2)))(bits * scale)
    print(f"   {label}: {float(bits):.2f}, printed {figure}")
    assert got == round(float(figure) * scale), label


print("1. glaze-strong.md, section 6: the least bound of reading A at Q_a = 2^72, in gates")
loss30, loss64 = read("variants/glaze_strong.out", r"^3\. Bits of reading A.*: [\d.]+, ([\d.]+), ([\d.]+);")
work, loss = read("margins/fixed_work.out", r"^   Glaze \| mlwe-glaze ([\d.]+) ([\d.]+) ")
st, = read("margins/tables.out", r"^\| ML-DSA-65, SelfTargetMSIS \|(?: [\d.]+ \|){5} ([\d.]+) ")
assert work == 18 + 72 + 18  # 2^18 Q_a calls at 2^18 gates
print(f"   read: work 2^{float(work):.1f} gates, loss of the weak form {float(loss):.1f}, price of SelfTargetMSIS {float(st):.1f}")
near("log2 at Q_s = 2^30, rounded up", work + loss + loss30 - st, "-71", ceil)
near("log2 at Q_s = 2^64, rounded up", work + loss + loss64 - st, "-37", ceil)

P = 240 * 2**13 * 8380417 + 1
K = mpf(P)**5
QA, QP, QB, QC, QRUN = two**72, two**40, two**62, two**82, two**64  # caps of glaze.md (Counts) and glaze-vole.md (Ideal stores)

print("2. glaze-vole.md, Lemma P7: the abort of Game 5")
under("digests at the ends of walks, 25 signers", 3 * 25**2 * QA, "83")
under("late preimages, for each query", 3 * 25**2 * QA * two**-512, "-429")
abort = lambda qh: qh * two**-513 + two**-429
under("the abort for each query, at Q_h = 2^220", abort(two**220), "-292")
under("with two searches at 2^-256", abort(two**220) + 2 * two**-256, "-254")
print(f"   Q_h P^-5 at Q_h = 2^220: 2^{float(lg(two**220 / K)):.2f}, over 1")
assert two**220 > K

print("3. glaze-vole.md, sizes at the caps (Lemmas P5 and P7, Theorem 2)")
fixed = {"Q_p 2^-125": QP * two**-125, "Q_b 2^-159": QB * two**-159, "19 Q_p Q_a P^-5": 19 * QP * QA / K, "Q_b^2 2^-257": QB**2 * two**-257,
         "256 Q_p 2^-220": 256 * QP * two**-220, "Q_c 2^-256": QC * two**-256, "Q_p^2 2^-256": QP**2 * two**-256, "Q_a 2^-370": QA * two**-370}
print("   terms with no Q_h: " + ", ".join(f"{k} = 2^{float(lg(v)):.2f}" for k, v in fixed.items()))
assert [float(lg(fixed[k])) for k in ("Q_p 2^-125", "Q_b 2^-159", "Q_b^2 2^-257")] == [-85, -97, -133]
assert list(fixed.values()) == sorted(fixed.values(), reverse=True)
under("19 Q_p Q_a P^-5", fixed["19 Q_p Q_a P^-5"], "-103.2")
under("their sum", sum(fixed.values()), "-84.9")
near("log2 of Q_run 2^-130.7", lg(QRUN * pw("-130.7")), "-66.7")
near("log2 of Q_p 2^-249.8", lg(QP * pw("-249.8")), "-209.8")
near("log2 of P^-5", -lg(K), "-219.5")
ot, = read("margins/quoted.out", r"^\| Base OT's key \|(?:[^|]*\|){5} ([\d.]+) ")
base, = read("margins/glaze_lasting_terms.out", r"ML-DSA-65's MLWE instance \(([\d.]+);")
print(f"   read: the base transfers' key {float(ot):.2f} and ML-DSA-65's MLWE {float(base):.2f}, in gates")
near("bits of the key over ML-DSA-65, rounded down", ot - base, "75.9", floor)
near("bits lost on each MLWE term", lg(256 * QP), "48")
near("bits left on rung 3, rounded down", ot - base - lg(256 * QP), "27.9", floor)
near("bits lost by both terms on one instance", lg(2 * 256 * QP), "49")
under("hash calls for the sets I_s", mpf(12 * 136 * 2**12), "23")

print("4. glaze-vole-steps.md, section 6: values of F_P read from a hash (sizes from steps 2 and 3 of glaze-vole.md)")
n = 122849
batch = 5 * 136 * 4096 + 5 * 4 * n + 3 * n + 5 * 2 * 136 + 2 * 136  # leaves, weights, map, pads of the last level, places and values of the noise
start = 2 * 220 * 821 + 5 * 816 + 821 + 5  # columns, weights, the prover's values, Delta
print(f"   a batch reads {batch:,} values and a start {start:,}")
under("values of a batch", mpf(batch), "22.5")
under("values of a start", mpf(start), "18.5")
off = lambda size: P / two**(8 * size)
under("distance from uniform of 29 bytes modulo at most P", off(29), "-188")
under("the step to exact values, for a batch", batch * off(29), "-165")
own = {batch: 4 * n / K, start: binomial(220, 2) / K}  # Lemmas P3 and P2 (a)
under("2^-165 with the larger error of Lemmas P3 and P2 (a)", two**-165 + max(own.values()), "-159")
tries = lambda t: max(c * (1 - P / two**44)**t + e for c, e in own.items())
print(f"   a word of 44 bits is rejected with chance 2^{float(lg(1 - P / two**44)):.2f}")
under("all of 46 tries rejected for some value, with that error", tries(46), "-159")

print("5. graupel.md, section 3: the bound of Theorem 1 with its fixed terms, eps_E = 2^-130.9, p_key = 0.9924")
EPS = pw("-130.9")


def bound(qh, mlwe=0, st=0, rows=0, lock=0, seed=0, eps=EPS):
    y = two**-199 + pw("0.0001") / mpf("0.9924") * (mlwe + pw("1.21") * st)
    z = rows + 5 * lock + 60 * seed + qh * (two**-256 + two**-316) + qh**2 * two**-513 + pw("-256.9")
    z += (1 + two**-178) * (pw("0.115") * y**(mpf(449) / 450) + pw("-136.7"))
    return eps + qh**2 * two**-511 + pw("-250.9") + (exp(pw("-5.42")) * z)**(1 - mpf(1) / 4096)


print(f"   no advantage and no query: 2^{float(lg(bound(0))):.2f}, over 2^-130.9")
assert bound(0) > EPS
for e in (0, 64, 100):
    near(f"bits lost on MLWE at 2^-128, Q_h = 2^{e}", lg(bound(two**e, mlwe=two**-128)) + 128, "0.61")
rise = max(bound(two**64, **{k: two**-192}) / bound(0) - 1 for k in ("mlwe", "st", "rows", "lock", "seed"))
under("share by which one advantage of 2^-192 at Q_h = 2^64 raises that bound", rise, "-50")

for name, met in [("30 signers in the walks", 3 * 30**2 * QA < two**83), ("28 bytes for a value", batch * off(28) < two**-165),
                  ("45 tries", tries(45) < two**-159), ("no eps_E gives 0.61", abs(lg(bound(1, mlwe=two**-128, eps=0)) + 128 - mpf("0.61")) < 0.005)]:
    assert not met, name
    print("control misses its figure, as it must:", name)
