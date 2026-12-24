import Ml87.Glaze.Centred.Game.Proof.Fixed.Plan
import Ml87.Glaze.Centred.Game.Proof.Figures.Tables
-- A copy of `Glaze.Centred.Game.Proof.Fixed.EndsApart` at the constants of ML-DSA-87.
/-! # The ends of the shells keep away from the steps of the rounding -/
noncomputable section
namespace Glaze.Game.Fixed
open Real Qty
open Pingo.Scores (tail)
open Pingo.Scores.Proof

/-- The test that places an end above or below the middle of its two integers. -/
def Aside (s : ℕ) : Prop := let a : ℚ := (Qty.below s + 129 / 256) / 1024; let b : ℚ := (Qty.below s + 127 / 256) / 1024
  2 ≤ b ∧ a ≤ 64 ∧ 0 ≤ rest s ∧ (rest s * odds 128 * 1.2533143 * expHi (a ^ 2 / 2) < Pingo.Scores.Proof.poly a 128 ∨
    Pingo.Scores.Proof.poly b 128 + odds 128 ≤ rest s * odds 128 * 1.253314 * expLo (b ^ 2 / 2))
instance (s : ℕ) : Decidable (Aside s) := by unfold Aside; infer_instance

theorem aside : ∀ s < 63, Aside (s + 1) := by decide +kernel

theorem lowest_aside : 2⁻¹ ^ 78 < 1 - tail 257 ((9725 + 127 / 256) / 1024 : ℚ) := by
  have o : (0 : ℝ) < odds 128 := Rat.cast_pos.2 (odds_pos _)
  generalize hb : ((9725 + 127 / 256) / 1024 : ℚ) = b
  have d : 2⁻¹ ^ 78 * (odds 128 * 1.2533143) * expHi (b ^ 2 / 2) < lowerSum b 0 12 256 := by subst hb; decide +kernel
  have b0 : 0 ≤ b := by subst hb; norm_num
  have d := (Rat.cast_lt (K := ℝ)).2 d
  have f := le_expHi (x := b ^ 2 / 2) (by positivity) (by subst hb; norm_num)
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat, Rat.cast_ofScientific] at d
  rw [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] at f
  rw [tail_lower (Rat.cast_nonneg.2 b0), lt_div_iff₀ (by positivity)]
  refine lt_of_lt_of_le ?_ (lowerPart_mem b0 12 256 (by subst hb; norm_num)).1
  rw [neg_div, exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (exp_pos _)]
  refine lt_of_le_of_lt ?_ d
  gcongr; exact root_mem.2

theorem endsApart : EndsApart := fun s h k => by
  have key : 1 - levelAt s < tail 257 ((Qty.below s + 129 / 256) / 1024 : ℚ) ∨
      tail 257 ((Qty.below s + 127 / 256) / 1024 : ℚ) ≤ 1 - levelAt s := by
    rcases s with _ | s
    · have l := lowest_aside
      rw [levelAt, if_pos rfl, show ((Qty.below 0 : ℕ) : ℚ) = 9725 from rfl]
      exact .inr (by linarith)
    · obtain ⟨a, b, c, d⟩ := aside s (by omega)
      have le : ((Qty.below (s + 1) + 127 / 256) / 1024 : ℚ) ≤ (Qty.below (s + 1) + 129 / 256) / 1024 := by gcongr; norm_num
      rw [← rest_cast s.succ_ne_zero]
      exact d.imp (lt_tail (a.trans le) b c) (tail_le a c)
  rw [← (Prem.end_spec s).2] at key
  obtain ⟨a, b⟩ := endAt_mem h
  have side : (Qty.below s : ℝ) + 129 / 256 ≤ 2 ^ 10 * endAt s ∨ 2 ^ 10 * endAt s ≤ Qty.below s + 127 / 256 := by
    refine key.imp (fun c => ?_) fun c => ?_
    · have := (tail_anti (n := 257) (by norm_num)).reflect_lt c
      push_cast at this; linarith
    · have := not_lt.1 fun l => (tail_lt (n := 257) (by norm_num) (by positivity) l).not_ge c.ge
      push_cast at this; linarith
  rw [le_abs]
  rcases lt_trichotomy k (Qty.below s) with c | rfl | c
  · have : (k : ℝ) + 1 ≤ Qty.below s := by exact_mod_cast c
    left; norm_num; linarith
  · rcases side with c | c
    · left; norm_num; linarith
    · right; norm_num; linarith
  · have : (Qty.below s : ℝ) + 1 ≤ k := by exact_mod_cast c
    right; norm_num; linarith

end Glaze.Game.Fixed
