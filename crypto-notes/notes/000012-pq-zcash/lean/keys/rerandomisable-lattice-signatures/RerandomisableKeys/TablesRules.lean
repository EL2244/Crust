import Mathlib
/-! The integer rules of Appendix B. Division rounds down, so / 2 ^ k is the shift. -/
namespace EitherOrderSigning.ManyMessageSet.Tables
def horner (f : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: l => c - horner f l * f / 2 ^ 32
def coef : List ℕ := [2 ^ 31, 1488522228, 515882323, 119192779, 20649271, 2851416, 316243, 23239]
/-- the exponential ex -/
def ex2 (e : ℕ) : ℕ := horner (2 ^ 6 * (e % 2 ^ 26)) coef / 2 ^ min (e / 2 ^ 26) 31

/-- weight of a coefficient of y0, out of 2 ^ 32 -/
def wt0 (j : ℤ) : ℕ := if -32 ≤ j ∧ j ≤ 31 then
  [1008713145, 848223203, 504356534, 212055801, 63044567, 13253488, 1970143, 207086, 15392, 809, 31].getD j.natAbs 1 else 0
def mx (x : ℕ) : ℕ := if x < 32 then [1786460909, 1438538982, 751114272, 254300168, 55826903, 7946881, 733511, 43901, 1704, 43].getD x 1 else 0
def nxv (x v : ℕ) : ℕ := min (ex2 (5 * v * (v + 2 ^ 14 * x) / 2 ^ 4) / 2 ^ 13 + 2) (2 ^ 18)
def cellWt (t : ℕ) : ℕ := mx (t / 2 ^ 13) * nxv (t / 2 ^ 13) (t % 2 ^ 13)
/-- weight of a coefficient ±(2 ^ 13 x + v) of y1 or y2 -/
def wt1 (j : ℤ) : ℕ := cellWt j.natAbs

def rV (V4 : ℤ) : ℤ := 2 ^ 57 / V4
def iE (V4 : ℤ) : ℤ := Int.sqrt (60647851967 * V4)
/-- c, from V >> 4 and a >> 4 -/
def ctr (V4 a4 : ℤ) : ℤ := (a4 * (rV V4 / 2) + 2 ^ 55) / 2 ^ 56
def tm (V4 a' u : ℤ) : ℤ := ex2 (min (V4 * u ^ 2 + 2 * a' * u + (a' ^ 2 / 2 ^ 20 * rV V4 / 2 ^ 37 + 2)) (2 ^ 31 - 1)).toNat * iE V4 / 2 ^ 31
/-- 2 ^ 32 h(u - c) -/
def fwd (V4 a' u : ℤ) : ℤ := 4278571057 * tm V4 a' u / 2 ^ 31 + 256
def side (V4 a' u : ℤ) : ℤ := if u ≠ 0 ∧ |u| ≤ 8 then max (tm V4 a' u - 128) 0 else 0
/-- 2 ^ 32 K(u - c) -/
def bwd (V4 a' u : ℤ) : ℤ := if u = 0 then 2 ^ 32 - ∑ v ∈ Finset.Icc (-8) 8, side V4 a' v else side V4 a' u
/-- The centre of a line. V and a are integers in the scheme; the rules are read for real values, with floors for the shifts.
    The device fails if |a| ≥ 2 ^ 35. Here the centre is then the nearest integer, and `far` shows that the weight w is 0. -/
noncomputable def centre (V a : ℝ) : ℤ := if |a| < 2 ^ 35 then ctr ⌊V / 16⌋ ⌊a / 16⌋ else round (a / V)
noncomputable def fwdAt (V a : ℝ) (j : ℤ) : ℤ := fwd ⌊V / 16⌋ ⌊(a - centre V a * V) / 16⌋ (j + centre V a)
noncomputable def bwdAt (V a : ℝ) (j : ℤ) : ℤ := bwd ⌊V / 16⌋ ⌊(a - centre V a * V) / 16⌋ (j + centre V a)
/-- the constant of the exact test -/
def testConst : ℕ := 0xe696a513bb6dd5d9e13aba032886c73bf08cf7180c6d630d * 2 ^ (207528 - 192)
end EitherOrderSigning.ManyMessageSet.Tables
