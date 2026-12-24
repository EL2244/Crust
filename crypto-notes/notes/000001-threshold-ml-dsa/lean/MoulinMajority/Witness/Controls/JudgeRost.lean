import MoulinMajority.Witness.Controls.JudgePlan
noncomputable section
namespace MoulinMajority.Ablation.Judge
open Classical Finset Moulin.Proof

theorem rost_on (n t ρ : ℕ) : (rost n t).members ρ = if ρ = 0 then univ else ∅ := by
  ext j; by_cases h : ρ = 0 <;> simp [Setup.members, rost, h, eq_comm]

theorem rosters : Rosters := by
  intro n t h3 htn _ hn
  refine ⟨⟨fun j => ⟨by simp, by have := j.isLt; have : (rost n t).n = n := rfl; simp; omega⟩, fun ρ => ⟨fun a _ b _ h => by simpa using h, by simp, ?_⟩⟩,
    by rw [rost_on]; rfl⟩
  rw [rost_on]; split_ifs
  · exact .inr ⟨h3, by simpa using htn, rfl⟩
  · exact .inl rfl
end MoulinMajority.Ablation.Judge
