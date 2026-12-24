import Graupel.Keygen.Whole.Proof.Laws.TailProducts
import Graupel.Keygen.Whole.Witness.BitsKey
import Graupel.Keygen.Whole.Witness.BitsNorm
/-! # Key generation: both bits are 1 with chance 1/10 or more -/
noncomputable section
namespace Graupel.Keygen.Whole
open Classical Finset Common
open Moulin (Fp)
open scoped ENNReal
namespace BitRate

theorem bit_eq_one {κ : Made} {b : Fin 2} (h0 : 0 ≤ κ.tested b) (h1 : κ.tested b ≤ cap b) : κ.bit b = 1 := by
  have small : (cap b : ℤ) < Checks.P' := (by decide +kernel : ∀ b, (cap b : ℤ) < Checks.P') b
  have v : ((κ.tested b : Fp).val : ℤ) = κ.tested b := (ZMod.val_intCast _).trans (Int.emod_eq_of_lt h0 (h1.trans_lt small))
  exact if_pos (by rw [← v] at h1; exact_mod_cast h1)
theorem bits_eq_one (κ : Made) (h0 : ¬ 15000 ^ 2 < normValue κ.sk) (h1 : ¬ 82261899999 < keyValue κ.s) : κ.bit = 1 := by
  refine funext (Fin.forall_fin_two.2 ⟨bit_eq_one ?_ ?_, bit_eq_one ?_ ?_⟩)
  · rw [Products.tested_zero]; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  · rw [Products.tested_zero]; exact not_lt.1 h0
  · rw [KeyTail.tested_one]; exact add_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  · rw [KeyTail.tested_one]; exact not_lt.1 h1
theorem le_not {α : Type} {p : PMF α} {E : α → Prop} {a b : ℝ≥0∞} (h : mean p (fun x => ind (E x)) ≤ a) (ha : a ≠ ⊤)
    (sum : a + b = 1) : b ≤ mean p fun x => ind (¬ E x) :=
  (ENNReal.add_le_add_iff_left ha).1 (sum.trans_le ((mean_ind_add_not p E).ge.trans (add_le_add h le_rfl)))
end BitRate
open BitRate

/-- The norm bit is 1 with chance 1/5 or more, the key bit with chance 1/2 or more, and they read independent secrets. -/
theorem Control.bits_tenth : (1 / 10 : ℝ≥0∞) ≤ mean Made.law (fun κ => ind (κ.bit = 1)) := by
  have norm := le_not (b := 1 / 5) norm_fails (by finiteness)
    (by rw [ENNReal.div_add_div_same]; norm_num [ENNReal.div_self])
  have key := le_not (b := 1 / 2) key_fails (by finiteness) (ENNReal.add_halves 1)
  refine le_trans ?_ (mean_ind_mono _ fun κ _ (h : _ ∧ _) => bits_eq_one κ h.1 h.2)
  rw [Products.mean_made]
  simp only [ind_and, mean_mul, mean_const, mean_mul_const]
  refine le_trans (le_of_eq ?_) (mul_le_mul' norm key)
  rw [one_div, one_div, one_div, ← ENNReal.mul_inv (by simp) (by simp)]
  norm_num
theorem Control.bits_often : (1 / 60 : ℝ≥0∞) ≤ mean Made.law (fun κ => ind (κ.bit = 1)) :=
  le_trans (ENNReal.div_le_div_left (by norm_num) 1) Control.bits_tenth
end Graupel.Keygen.Whole
