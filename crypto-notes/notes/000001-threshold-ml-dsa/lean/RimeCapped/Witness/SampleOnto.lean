import Common.Tools.ChallengeLaw
/-! # Each challenge of weight 49 can be sampled -/
noncomputable section
namespace RimeCapped.Wit
open Classical Common

attribute [local irreducible] Ball sampleInBall Challenge.Suffices in
set_option linter.constructorNameAsVariable false in
theorem sample_onto {c : Fin 256 → ℤ} (hc : c ∈ Ball) : ∃ o, sampleInBall o = c := by
  by_contra h
  have e := mass_suffices hc
  simp only [ind_neg fun k : Challenge.Suffices _ ∧ _ => h ⟨_, k.2⟩, mean_const, zero_mul] at e
  have s : mean (unif Out) (fun o => ind (Challenge.Suffices o) + ind ¬ Challenge.Suffices o) = 1 := by
    rw [mean_congr _ (g' := fun _ => 1) fun o _ => by by_cases k : Challenge.Suffices o <;> simp [ind, k], mean_const]
  rw [mean_add, ← e, zero_add] at s
  exact absurd (s ▸ runs_out) (by simpa using one_lt_pow₀ (M₀ := ENNReal) ENNReal.one_lt_two (by norm_num : 400 ≠ 0))
end RimeCapped.Wit
