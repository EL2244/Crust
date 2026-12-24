import Refine.RimeOpen.Witness.Toy
/-! # The toy nonce at each place -/
namespace Rime.Tie.OpenTie.Witness
open Common Finset Rime.Open Rime.Lemmas.Sampler Rime.Tie.Witness Rime.Tie.Witness.Whole
attribute [local irreducible] gives floorOn gaussianSample
set_option maxHeartbeats 4000000 in
theorem nonces : ∀ ℓ ∈ lines, ∀ P ∈ ℓ.places, gives (fun p => decide (p < 5440) && (nonceByte (p / 8)).val.testBit (p % 8))
    (32 * P.V, 1) (P.V, 1) (nonceAt P).1 (nonceAt P).2 = true := by
  simp only [lines, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel
end Rime.Tie.OpenTie.Witness
