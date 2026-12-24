import Refine.RimeOpen.Witness.Toy
/-! # The toy piece, coins and sizes at each line -/
namespace Rime.Tie.OpenTie.Witness
open Common Finset Rime.Open Rime.Lemmas.Sampler Rime.Tie.Witness Rime.Tie.Witness.Whole
attribute [local irreducible] gives floorOn gaussianSample
set_option maxHeartbeats 4000000 in
theorem pieces : ∀ ℓ ∈ lines, ∃ a b, ℓ.dist = .gauss a b ∧ gives (fun p => decide (352 ≤ p ∧ p < 5440)) (a, 256) (b, 256) 0 0 = true := by
  simp only [lines, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact ⟨_, _, rfl, by decide +kernel⟩
set_option maxHeartbeats 4000000 in
theorem verdicts : ∀ ℓ ∈ lines, ∀ P ∈ ℓ.places, 0 < P.Phi ∧ floorOn P P.lnMZ 0 blur 0 0 = .accept ∧ floorOn P P.lnMZ 0 blur P.Phi 0 = .accept ∧
    floorOn P P.lnMZ 0 blur 0 (2 ^ 64 - 1) = .mark ∧ floorOn P P.lnMZ 0 blur P.Phi (2 ^ 64 - 1) = .excuse := by
  simp only [lines, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel
theorem sizes : ∀ ℓ ∈ lines, ℓ.off + ℓ.tilt + 1176 ≤ 0 ∧ ℓ.places ≠ [] ∧ ∀ P ∈ ℓ.places, ((nonceAt P).2 : Fq).val / 2 ^ 13 = 1022 ∧
    (nonceAt P).1.natAbs ≤ (1058 * P.V).sqrt ∧ 4097 ≤ (529 * P.V / 16).sqrt + 2 ^ 12 ∧ (nonceAt P).1.natAbs < 10 ^ 5 ∧
    5 * ((nonceAt P).1 ^ 2 * 68456) ≤ (75264 * 1 * 32 * P.V : ℕ) ∧ (6 * (4097 ^ 2 * 68456) : ℤ) ≤ (90317 * 1 * (P.V + 5592406) : ℕ) := by
  decide +kernel
end Rime.Tie.OpenTie.Witness
