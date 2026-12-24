import Ml87.Glaze.Centred.Statement.List
-- A copy of `Glaze.Centred.Proof.Check.Table` at the constants of ML-DSA-87.
/-! # The table of rows and the weights -/
noncomputable section
namespace Glaze.Game.Centred
open Common Finset

/-- Each number names a row of the table. -/
theorem sized_mem {ρ : Row} (h : ρ ∈ rows) (r : ℕ) : ρ.sized ((ρ.find r).getD ρ.size) ∈ rows := by
  unfold Row.find
  cases e : rows.find? _ with
  | none => exact h
  | some σ =>
    have a := List.find?_some e
    have b := List.mem_of_find?_eq_some e
    rwa [(of_decide_eq_true a).2] at b
theorem weightsServe : WeightsServe := fun ρ h => by
  have a : ∀ ρ ∈ rows, ρ.T < ρ.N → ∃ w ∈ weights.lookup (ρ.T, ρ.N, ρ.T'), w.length = (ρ.pairs ρ.T').length := by decide +kernel
  refine ⟨a ρ h, fun L S i e u => ?_, fun S i => ?_⟩
  · show ρ.cut S i _ = ρ.cut S i e
    simp only [Row.cut]
    rw [sum_congr rfl fun G hG => by
      rw [Function.update_of_ne (ne_empty_of_mem (mem_filter.1 hG).2.1)]]
  · simp only [Row.cut, Pi.zero_apply, smul_zero, sum_const_zero, Prod.fst_zero, Prod.snd_zero, mul_zero]
    rfl
theorem tableFits : TableFits := by
  have a : ∀ ρ ∈ rows, ρ.find ρ.number = some ρ.size ∧ ρ.number < 123 ∧ ∃ r ∈ List.range 123, ∃ z ∈ ρ.find r, z.dev₀ ≠ 0 := by decide +kernel
  have b : ∀ ρ ∈ rows, ∀ σ ∈ rows, σ = ρ.sized σ.size → σ.T' = ρ.T' → (σ.dev₀ ≠ 0 ↔ ρ.dev₀ ≠ 0) → σ = ρ := by decide +kernel
  refine ⟨by decide +kernel, fun ρ h => (a ρ h).1, b, fun ρ h => ?_⟩
  obtain ⟨e, n, r, hr, z, hz, c⟩ := a ρ h
  exact ⟨⟨(List.range 123).filter fun r => (ρ.find r).isSome, []⟩, ⟨List.pairwise_lt_range.filter _, fun r m => (List.mem_filter.1 m).2,
    ⟨r, List.mem_filter.2 ⟨hr, Option.isSome_of_mem hz⟩, z, hz, c⟩, .nil, fun _ m => nomatch m⟩,
    List.mem_filter.2 ⟨List.mem_range.2 n, by rw [e]; rfl⟩⟩

end Glaze.Game.Centred
