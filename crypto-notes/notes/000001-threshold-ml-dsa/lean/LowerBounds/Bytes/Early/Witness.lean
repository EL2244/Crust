import LowerBounds.Bytes.Early.Proof
import LowerBounds.Bytes.Spectral.Witness.Standard
/-! # Witness and control

The standard's nonce and test on `z` give a game with an early view for each `J ≥ 1`, with no error and a rate above that of each
row. Without the factor `J` the bound is false. -/
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
noncomputable section
namespace LowerBounds.Bytes.Early.Witness
open Common Classical Finset Spectral Spectral.Witness
open scoped ENNReal

/-- The standard's attempt as a game. -/
def game (D : PMF Challenge) {J : ℝ≥0∞} (hJ : 1 ≤ J) : Game Challenge (Vec 5 ℤ) (Vec 5 ℤ) J where
  view := D
  act c := times c.1
  nonce _ := boxInt 5 (-524287) 1048575
  shown c u z := boxInt 5 (-524287) 1048575 (z - scale c.1 u) * ind (size z < 524288 - 196)
  passed c u z := boxInt 5 (-524287) 1048575 (z - scale c.1 u) * ind (size z < 524288 - 196)
  outs _ := within 5 524091
  passed_le _ _ _ := le_rfl
  shown_le _ _ _ := (mul_le_of_le_one_right' (ind_le_one _)).trans (le_mul_of_one_le_left' hJ)
  lands _ _ z h := by
    have e : size z < 524091 + 1 := by_contra fun e => h (mul_eq_zero_of_right _ (ind_neg e))
    exact mem_within.2 e

/-- The premises of all rows hold together, with 3,200 bytes. -/
theorem met (D : PMF Challenge) {J : ℝ≥0∞} (hJ : 1 ≤ J) : (∀ v, ∃ c ≠ 0, ∀ u, (game D hJ).act v u = scale c u) ∧
    (∀ v, #((game D hJ).outs v) ≤ 2 ^ (8 * 3200)) ∧ 3 / 5 ≤ (game D hJ).rate (boxInt 5 (-4) 8) ∧
    ∃ sim, (game D hJ).over (boxInt 5 (-4) 8) sim = 0 ∧ (game D hJ).under (boxInt 5 (-4) 8) sim = 0 := by
  have e : ∀ c, ∀ u ∈ (boxInt 5 (-4) 8).support, ∀ z, (game D hJ).shown c u z =
      boxInt 5 (-524287) 1048575 (z - 0) * ind (size z < 524288 - 196) := fun c u hu z =>
    (nonce_mass (shift_short c hu) z).trans (nonce_mass (size_zero.trans_le (Nat.zero_le _)) z).symm
  refine ⟨fun c => ⟨c.1, c.2.1, fun _ => rfl⟩, (standard_met D).2.1,
    le_mean _ fun c _ => le_mean _ fun u hu => (pass_rate (shift_short c hu)).trans_eq ?_,
    fun _ z => boxInt 5 (-524287) 1048575 (z - 0) * ind (size z < 524288 - 196), ?_, ?_⟩
  · rw [mean, ← (Equiv.subRight (scale c.1 u)).tsum_eq]
    simp only [Equiv.subRight_apply, sub_add_cancel]; rfl
  all_goals
    refine le_zero_iff.1 (mean_le _ fun c _ => mean_le _ fun u hu => le_of_eq (ENNReal.tsum_eq_zero.2 fun z => ?_))
    rw [e c u hu, tsub_self]

/-- At `J = 2`, with a key part and a nonce of one bit each, the response 1 always shows. -/
def doubled : Game Unit ℤ ℤ 2 where
  view := pure ()
  act _ := .id ℤ
  nonce _ := bit
  shown _ u z := ind (z = 1 ∧ (u = 0 ∨ u = 1))
  passed _ u z := ind (z = 1 ∧ (u = 0 ∨ u = 1))
  outs _ := {1}
  passed_le _ _ _ := le_rfl
  shown_le _ u z := by
    by_cases h : z = 1 ∧ (u = 0 ∨ u = 1)
    · obtain ⟨rfl, rfl | rfl⟩ := h <;> simp [bit_apply, ind, ENNReal.mul_inv_cancel]
    · exact (ind_neg h).trans_le zero_le
  lands _ _ z h := mem_singleton.2 (by_contra fun e => h (ind_neg fun h => e h.1))

/-- Control: this game always passes with one output and no error. The bound at `ν = 1` holds with equality, and fails with no `J`. -/
theorem factor_needed : (∀ v, #(doubled.outs v) ≤ 1 ∧ Function.Injective (doubled.act v)) ∧ doubled.rate bit = 1 ∧ doubled.over bit (fun _ z => ind (z = 1)) = 0 ∧
    doubled.under bit (fun _ z => ind (z = 1)) = 0 ∧ (2 : ℝ≥0∞) ^ 1 * ((1 : ℕ) * returns bit 1) * (1 + 0) ^ 1 = 1 ^ (2 * 1) ∧
    ¬ (1 : ℝ≥0∞) ^ (2 * 1) ≤ ((1 : ℕ) * returns bit 1) * (1 + 0) ^ 1 := by
  rw [returns_bit]
  refine ⟨fun _ => ⟨(card_singleton _).le, fun _ _ e => e⟩, ?_, ?_, ?_, by simp [ENNReal.mul_inv_cancel], by simp⟩
  · simp [Game.rate, doubled, mean_bit, ind, half]
  · simp [Game.over, doubled, mean_bit]
  · simp [Game.under, doubled, mean_bit]

end LowerBounds.Bytes.Early.Witness
