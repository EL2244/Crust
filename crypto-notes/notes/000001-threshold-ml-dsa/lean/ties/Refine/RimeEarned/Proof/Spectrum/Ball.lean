import Refine.RimeEarned.Proof.Spectrum.Words
/-! # Sizes that follow from the weight of a challenge -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
theorem co_eq (z : R) {i : ℕ} (h : i < 256) : co z i = z[i] := by rw [co, getElem!_pos]
theorem Ternary.ball {n z} (hz : Ternary n z) (hn : n ≤ 59) : Ball z := ⟨hz.1, hz.2 ▸ hn⟩
theorem Ball.le {z} (hz : Ball z) {i} (hi : i < 256) : |co z i| ≤ 1 := by rcases hz.1 i hi with e | e | e <;> simp [e]
theorem turn_le {z} (hz : Ball z) {i b} (hi : i < 256) (hb : b < 256) : |turn z i b| ≤ 1 := by
  unfold turn; split
  · exact hz.le (by omega)
  · rw [abs_neg]; exact hz.le (by omega)
/-- A sum against the challenge is at most 59 times the largest term. -/
theorem Ball.sum_le {z} (hz : Ball z) (f : ℕ → ℤ) {b : ℤ} (hf : ∀ a < 256, |f a| ≤ b) (s : Finset ℕ) (hs : s ⊆ range 256) :
    |∑ a ∈ s, co z a * f a| ≤ 59 * b := by
  have b0 : 0 ≤ b := (abs_nonneg _).trans (hf 0 (by norm_num))
  calc _ ≤ ∑ a ∈ s, |co z a * f a| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ range 256, |co z a * f a| := sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => abs_nonneg _
    _ ≤ ∑ a ∈ range 256, ((co z a).natAbs : ℤ) * b := sum_le_sum fun a ha => by
      rw [abs_mul, Int.natCast_natAbs]; exact mul_le_mul_of_nonneg_left (hf a (mem_range.1 ha)) (abs_nonneg _)
    _ ≤ 59 * b := by
      rw [← sum_mul, ← Nat.cast_sum]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hz.2) b0
theorem auto_le {z} (hz : Ball z) (j : ℕ) (hj : j < 256) : |auto z j| ≤ 59 :=
  hz.sum_le (b := 1) _ (fun _ ha => turn_le hz ha hj) _ subset_rfl
theorem auto_zero {n z} (hz : Ternary n z) : auto z 0 = n := by
  have : ∑ a ∈ range 256, ((co z a).natAbs : ℤ) = n := by rw [← Nat.cast_sum, hz.2]
  rw [auto, ← this]
  refine sum_congr rfl fun a ha => ?_
  rw [turn, if_pos (Nat.zero_le a), Nat.sub_zero]
  rcases hz.1 a (mem_range.1 ha) with e | e | e <;> simp [e]
end Refine.RimeEarned
