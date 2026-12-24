import GyreHelped.Engine.Proof.Deal.Points
/-! # The hand-off sums are those of the packed hand-off

A sum over the signers `S` is a sum over their numbers, and the weights of the senders at a lane are the hand-off's Lagrange
weights. -/
noncomputable section
namespace GyreHelped.Engine.Deal
open Classical Finset Function Common Polynomial
open scoped BigOperators

theorem handoffTie : HandoffTie := by
  intro M κ N T P h1 h2 S e H' w r
  refine ⟨fun a => ?_, fun t s => ?_⟩
  · unfold handoffSent Handoff.message
    rw [Equiv.sum_comp e (fun j : S => r a j), Finset.sum_coe_sort S (r a)]
  · unfold handoffHeld Handoff.signerShare Handoff.lagrange helperWeight
    rw [h1, h2]
    rfl

end GyreHelped.Engine.Deal
