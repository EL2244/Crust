import Graupel.Adaptive.Keygen.Proof.Back.Plan
import Graupel.Keygen.Whole.Proof.Laws.All
import Graupel.Keygen.Whole.Witness.BitsRate
/-! # The way back: the tails of the dummy secrets -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back
open Classical Finset Common
open Graupel.Keygen.Whole (Made)
open Graupel.Keygen.Whole.BitRate
open scoped ENNReal

def KeyBit (s : Pair) : Prop := (⟨0, 0, 0, s⟩ : Made).bit 1 = 1
/-- The chance that the key bit is 1. -/
def keyRate : ℝ≥0∞ := Stock.key.toOuterMeasure {s | KeyBit s}
theorem keyBit_iff (κ : Made) : KeyBit κ.s ↔ κ.bit 1 = 1 := by
  unfold KeyBit Made.bit; rw [Keygen.Whole.KeyTail.tested_one, Keygen.Whole.KeyTail.tested_one]
theorem scale {α : Type} (p : PMF α) (c : ℝ≥0∞) (g : α → ℝ≥0∞) : c * mean p g = mean p fun a => c * g a := by
  unfold mean; rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun a => mul_left_comm ..
theorem half_le : 1 / 2 ≤ keyRate := by
  have e := mul_mean_given Stock.key KeyBit fun _ => 1
  rw [mean_const, mul_one] at e
  refine (le_not (b := 1 / 2) key_fails (by finiteness) (ENNReal.add_halves 1)).trans (le_of_le_of_eq (mean_mono _ fun s _ => ?_) e.symm)
  by_cases h : 82261899999 < keyValue s
  · simp [ind, h]
  · have : KeyBit s := by
      refine bit_eq_one ?_ ?_ <;> rw [Keygen.Whole.KeyTail.tested_one]
      exacts [add_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _), not_lt.1 h]
    simp [ind, this, h]
/-- The dummy secrets are the engine's secrets, given that the key bit is 1. -/
theorem dummies_eq (ψ : Made → ℝ≥0∞) : keyRate * mean dummies ψ = mean Made.law fun κ => if κ.bit 1 = 1 then ψ κ else 0 := by
  simp only [dummies, Made.law, mean_bind', mean_pure']
  iterate 3 refine (scale ..).trans (congrArg _ (funext fun _ => ?_))
  exact (mul_mean_given Stock.key KeyBit _).trans (congrArg _ (funext fun s => if_congr (keyBit_iff ⟨_, _, _, s⟩) rfl rfl))
theorem tails : Tails := by
  have top : keyRate ≠ ⊤ := event_ne_top _ _
  have pos : keyRate ≠ 0 := (lt_of_lt_of_le (by norm_num) half_le).ne'
  refine ⟨?_, fun φ => (ENNReal.mul_le_mul_iff_right pos top).1 ?_⟩
  · have a := (mul_le_mul_left half_le _).trans ((dummies_eq fun κ => ind (κ.bit 0 = 1 ∧ ¬ (κ.bit = 1 ∧ Keygen.Whole.Bounded κ.value))).trans_le
      ((mean_mono _ fun κ _ => ?_).trans Keygen.Whole.all_tails))
    · rw [one_div, ENNReal.inv_mul_le_iff two_ne_zero ENNReal.ofNat_ne_top, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two] at a
      refine a.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [← Real.rpow_one_add' zero_le_two (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    · split_ifs with k
      · refine ind_mono fun ⟨n, bad⟩ => ?_
        have all : κ.bit = 1 := funext (Fin.forall_fin_two.2 ⟨n, k⟩)
        exact ⟨all, fun good => bad ⟨all, good.1⟩⟩
      · exact zero_le
  · rw [dummies_eq]
    have less : Made.law.toOuterMeasure {κ | κ.bit = 1} ≤ keyRate := by
      have e := mul_mean_given Made.law (·.bit = 1) fun _ => 1
      have e' := dummies_eq fun _ => 1
      rw [mean_const, mul_one] at e e'
      refine e.trans_le (le_of_le_of_eq (mean_mono _ fun κ _ => ?_) e'.symm)
      split_ifs with a b
      exacts [le_rfl, (b (congrFun a 1)).elim, zero_le, le_rfl]
    refine le_trans (mean_mono _ fun κ _ => ?_) ((mul_mean_given Made.law (·.bit = 1) φ).ge.trans (mul_le_mul_left less _))
    by_cases a : κ.bit = 1 <;> split_ifs <;> simp_all [ind]
end Graupel.Adaptive.Keygen.Back
