import LowerBounds.Reject.Masked.Counts.Witness.Favoured
/-! # Three premises of the counts cannot be dropped

In each case the test that always passes meets all other premises at every set of 17 among 25. -/
noncomputable section
namespace LowerBounds.Reject.Masked.Witness
open MeasureTheory Real Finset
open LowerBounds.Reject.Masked.Counts LowerBounds.Reject.Masked.Witness.Even
open LowerBounds.Reject.Gauss (width65 Hard)

namespace Controls
variable {M : ℕ} {D : Type} [MeasurableSpace D]

/-- The test that always passes. -/
def always (data : Measure D) (c : D → Fin 256 → ℤ) (a : Fin M → ℝ) (ρ₁ ρ₂ : ℝ) : Model 17 11 256 M D :=
  { idle 17 data c a ρ₁ ρ₂ with acc := fun _ _ _ => 1 }

theorem always_ok (data : Measure D) [IsProbabilityMeasure data] {c : D → Fin 256 → ℤ} (hm : Measurable c)
    (hc : ∀ d, IsChallenge (c d)) (a : Fin M → ℝ) (ρ₁ ρ₂ : ℝ) : (always data c a ρ₁ ρ₂).Ok 49 :=
  have h := idle_ok (T := 17) data hm hc a ρ₁ ρ₂
  ⟨h.1, h.2.1, measurable_const, fun _ _ _ => le_rfl, h.2.2.2.2⟩

theorem always_signs (data : Measure D) [IsProbabilityMeasure data] {c : D → Fin 256 → ℤ} (hm : Measurable c)
    (hc : ∀ d, IsChallenge (c d)) {a : Fin M → ℝ} (ψ : Sets 25 (17 - 1) → Fin M → ℝ) {ρ₁ ρ₂ : ℝ}
    (h : a ⬝ᵥ a * M * 256 * 17 * (1280 * 49 * ρ₁ ^ 2 / 124000 ^ 2 + 1536 * 49 * ρ₂ ^ 2 / 24500 ^ 2) / 2 ≤ 1 / 2 ^ 64)
    (S : Sets 25 17) : Signs a ψ ρ₁ ρ₂ S (always data c a ρ₁ ρ₂) ∧ (always data c a ρ₁ ρ₂).pass = 1 := by
  have hS := always_ok data hm hc a ρ₁ ρ₂
  refine ⟨⟨hS, rfl, rfl, fun _ => rfl, always_keyFree hS (fun _ _ _ => rfl) (miss_nonempty (by norm_num) S) ψ ?_⟩,
    pass_one hS fun _ _ _ => rfl⟩
  rw [show (always data c a ρ₁ ρ₂).base 49 = _ from Favoured.base_idle (T := 17) data c a ρ₁ ρ₂]
  exact_mod_cast h

end Controls
open Controls

/-- **Control: the proof must be key-free.** On a best sharing with a hard pair, a test meets all other premises of both
counts and always passes. -/
theorem control_shown (D : Type) [MeasurableSpace D] (data : Measure D) [IsProbabilityMeasure data] (c : D → Fin 256 → ℤ)
    (hm : Measurable c) (hc : ∀ d, IsChallenge (c d)) :
    ∃ (M : ℕ) (a : Fin M → ℝ) (ψ : Sets 25 (17 - 1) → Fin M → ℝ) (P : Model 17 11 256 M D),
      Sharing a ψ ∧ Best ψ ∧ Hard 1.41 6.3 ∧ P.Ok 49 ∧ P.key = a ∧ P.width = width65 ∧
        (∀ r, P.spread r = if r.val < 5 then 6.3 else 1.41) ∧ P.pass = 1 := by
  obtain ⟨M, a, ψ, ha, hb⟩ := exists_best 25 17 (by norm_num) (by norm_num)
  have hS := always_ok data hm hc a 6.3 1.41
  exact ⟨M, a, ψ, _, ha, hb, Gauss.hard_vertex, hS, rfl, rfl, fun _ => rfl, pass_one hS fun _ _ _ => rfl⟩

/-- **Control: the deviations must be hard.** On a best sharing with small deviations, a test meets all other premises of
both counts at every set and always passes. -/
theorem control_narrow (D : Type) [MeasurableSpace D] (data : Measure D) [IsProbabilityMeasure data] (c : D → Fin 256 → ℤ)
    (hm : Measurable c) (hc : ∀ d, IsChallenge (c d)) :
    ∃ (M : ℕ) (a : Fin M → ℝ) (ψ : Sets 25 (17 - 1) → Fin M → ℝ) (ρ : ℝ) (P : Model 17 11 256 M D),
      Sharing a ψ ∧ Best ψ ∧ 0 < ρ ∧ ∀ S, Signs a ψ ρ ρ S P ∧ P.pass = 1 := by
  obtain ⟨M, a, ψ, ha, hb⟩ := exists_best 25 17 (by norm_num) (by norm_num)
  have h0 : 0 ≤ a ⬝ᵥ a * M := mul_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _) (Nat.cast_nonneg _)
  refine ⟨M, a, ψ, 1 / (2 ^ 32 * (a ⬝ᵥ a * M + 1)), _, ha, hb, by positivity, always_signs data hm hc ψ ?_⟩
  generalize a ⬝ᵥ a * M = x at h0 ⊢
  have h1 : x * (1 / (2 ^ 32 * (x + 1))) ^ 2 ≤ 1 / 2 ^ 64 := by
    rw [div_pow, one_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg x]
  generalize (1 / (2 ^ 32 * (x + 1)) : ℝ) ^ 2 = y at h1 ⊢
  nlinarith

/-- **Control: the vectors `ψ_J` must have length at most 1.** With longer vectors the key is narrower than the hard pair, and
a test meets all other premises of the count for all sharings and always passes. -/
theorem control_long (D : Type) [MeasurableSpace D] (data : Measure D) [IsProbabilityMeasure data] (c : D → Fin 256 → ℤ)
    (hm : Measurable c) (hc : ∀ d, IsChallenge (c d)) :
    ∃ (a : Fin 1 → ℝ) (ψ : Sets 25 (17 - 1) → Fin 1 → ℝ) (P : Model 17 11 256 1 D),
      (∀ J, a ⬝ᵥ ψ J = 1) ∧ Hard 1.41 6.3 ∧ ∀ S, Signs a ψ 6.3 1.41 S P ∧ P.pass = 1 :=
  ⟨fun _ => 1 / 2 ^ 50, fun _ _ => 2 ^ 50, _, fun _ => by simp [dotProduct], Gauss.hard_vertex,
    always_signs data hm hc _ (by norm_num [dotProduct])⟩

end LowerBounds.Reject.Masked.Witness
