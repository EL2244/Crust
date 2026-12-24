import MoulinHelped.Witness.Controls.JudgePlan
noncomputable section
namespace MoulinHelped.Ablation.Judge
open Classical Finset Moulin.Proof

theorem rostF_on (n t f ρ : ℕ) : (rostF n t f).members ρ = if ρ = 0 then univ else ∅ := by
  ext j; by_cases h : ρ = 0 <;> simp [Setup.members, rostF, h, eq_comm]

theorem rost_on (n t ρ : ℕ) : (rost n t).members ρ = if ρ = 0 then univ else ∅ := rostF_on n t _ ρ

theorem rostF_ok {n t f : ℕ} (hf : 1 ≤ f) (hft : f < t) (hn : max t (2 * f + 1) ≤ n) (h128 : n ≤ 128) :
    (rostF n t f).Ok ∧ (rostF n t f).members 0 = univ := by
  refine ⟨⟨fun j => ⟨by simp, by have := j.isLt; have : (rostF n t f).n = n := rfl; simp; omega⟩,
    fun ρ => ⟨fun a _ b _ h => by simpa using h, by simp, ?_⟩⟩, by rw [rostF_on]; rfl⟩
  rw [rostF_on]; split_ifs
  · exact .inr ⟨⟨hf, hft⟩, by simpa [Setup.minBatch] using hn, rfl⟩
  · exact .inl rfl

theorem rost_least {n t : ℕ} (ρ : ℕ) (ht : 1 ≤ t) : (rost n t).minBatch ρ = t := by simp only [Setup.minBatch]; omega

theorem rosters : Rosters := by
  intro n t h3 htn _ hn
  exact rostF_ok (by omega) (by omega) (max_le htn (by omega)) hn

end MoulinHelped.Ablation.Judge
