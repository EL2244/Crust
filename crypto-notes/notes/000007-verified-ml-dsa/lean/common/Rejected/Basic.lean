import Rejected.Statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Div
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination
open Finset Real
namespace Rejected
noncomputable section
open Classical

section
variable {q : ℕ} [NeZero q]

theorem w_zero (a : ℝ) : w a (0 : ZMod q) = 1 := by simp [w]

theorem sin_abs_nonneg (x : ZMod q) : 0 ≤ sin (π * (|x.valMinAbs| : ℤ) / q) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h1 : x.valMinAbs.natAbs ≤ q := le_trans (ZMod.natAbs_valMinAbs_le x) (Nat.div_le_self _ _)
  have h2 : ((|x.valMinAbs| : ℤ) : ℝ) ≤ q := by
    have : |x.valMinAbs| ≤ (q : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast h1
    exact_mod_cast this
  have h3 : (0 : ℝ) ≤ ((|x.valMinAbs| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg _
  apply sin_nonneg_of_nonneg_of_le_pi
  · exact div_nonneg (mul_nonneg pi_pos.le h3) hq.le
  · rw [div_le_iff₀ hq]; exact mul_le_mul_of_nonneg_left h2 pi_pos.le

theorem w_nonneg {a : ℝ} (ha : 0 < a) (x : ZMod q) : 0 ≤ w a x := by
  unfold w; split_ifs
  · exact zero_le_one
  · exact le_min zero_le_one (div_nonneg zero_le_one (mul_nonneg ha.le (sin_abs_nonneg x)))

theorem w_le_one (a : ℝ) (x : ZMod q) : w a x ≤ 1 := by
  unfold w; split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem w_neg (a : ℝ) (x : ZMod q) : w a (-x) = w a x := by
  unfold w
  have : |(-x).valMinAbs| = |x.valMinAbs| := by
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs, ZMod.natAbs_valMinAbs_neg]
  simp only [neg_eq_zero, this]

/-- The image in Z_q of an integer interval. -/
def ival (q : ℕ) (lo hi : ℤ) : Finset (ZMod q) := (Icc lo hi).image (fun t : ℤ => (t : ZMod q))
def IsIval (s : Finset (ZMod q)) : Prop := ∃ lo hi, s = ival q lo hi
end

theorem q_val : q = 8380417 := rfl

/-! Ideals of R_q in NTT coordinates. -/
def zeta : Zq := 1753
def root (s : Fin 256) : Zq := zeta ^ (2 * s.val + 1)
/-- The negacyclic sequence with NTT coordinates d. -/
def synth (d : Poly) (t : ℕ) : Zq := ∑ s, d s * root s ^ t
def suppIn (T : Finset (Fin 256)) : Finset Poly := univ.filter fun d => ∀ s, s ∉ T → d s = 0
/-- S_a of the ideal whose free positions are T. -/
def Ssum (a : ℝ) (T : Finset (Fin 256)) : ℝ := ∑ d ∈ suppIn T, ∏ i : Fin 256, w a (synth d i)

end
end Rejected
