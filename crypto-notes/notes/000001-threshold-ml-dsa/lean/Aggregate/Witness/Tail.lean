import Aggregate.Proof.Tail
/-! The term `wide` is not empty: a small member has wide trapdoors with positive probability. -/
noncomputable section
namespace Aggregate.Witness
open Finset Digest Digest.Family

/-- Degree 1, digits 0 and 1, step 3 and a remainder of up to 3. A secret of size 1 makes the noise too wide. -/
abbrev tiny : Params :=
  { n := 1, P := 7, rank := 1, width := 1, cols := 1, Λ := 3, bound := fun _ _ _ => 1, ρ := 3, ρ' := 0, ηK := 1, ηE := 0,
    limit := 1 }
theorem wide_pos : 0 < (familyDigest tiny Unit).wide (allNarrow tiny) := by
  classical
  let z : (Fin 1 → Secret tiny) × (Unit → Tail.Drawn tiny) := (fun _ _ _ _ => (true, false), fun _ _ => (0, fun _ _ i => i.elim0))
  have bad : ¬ allNarrow tiny (Tail.made z).1 (Tail.made z).2 := fun h => by
    obtain ⟨-, E, -, h⟩ := h () {()} (mem_singleton_self _) le_rfl
    have h := h 0 0 0 (by decide)
    have e : ∑ t, (∑ v, |(Tail.made (p := tiny) z).1 0 t v|) * (half tiny.ρ : ℤ) = 2 := by decide
    have : 0 ≤ ∑ i ∈ ({()} : Finset Unit), ∑ a, ∑ v, |E i 0 a (0 - v)| * (half (tiny.bound a 0 v) : ℤ) := by positivity
    rw [e] at h
    simp only [half] at h this
    omega
  refine lt_of_lt_of_eq (ENNReal.toReal_pos (fun h0 => ?_) ?_) (wide_eq (D := familyDigest tiny Unit) _).symm
  · have := ENNReal.tsum_eq_zero.1 h0 (Tail.made z)
    rw [ind_true bad, mul_one] at this
    exact (PMF.apply_eq_zero_iff _ _).1 this ((PMF.mem_support_map_iff _ _ _).2 ⟨z, @PMF.mem_support_uniformOfFintype _ (_) (_) _, rfl⟩)
  · refine ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans (ENNReal.tsum_le_tsum fun w => ?_)
      (PMF.tsum_coe (familyDigest tiny Unit).world).le)
    exact mul_le_of_le_one_right' (ind_le_one _)
end Aggregate.Witness
