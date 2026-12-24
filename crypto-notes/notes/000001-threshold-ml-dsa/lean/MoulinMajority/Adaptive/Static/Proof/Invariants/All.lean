-- Counterpart under static corruption: `MoulinMajority.Proof.Invariants.All`.
import MoulinMajority.Adaptive.Static.Proof.Invariants.Moves
import MoulinMajority.Adaptive.Static.Proof.Invariants.Passed
import MoulinMajority.Adaptive.Static.Proof.Invariants.Support
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games
theorem keeps : Keeps := fun _ _ hG _ => ⟨sane_empty, fun x _ _ hw ⟨μ, hμ⟩ => hμ ▸ sane_move hG hw μ x,
  fun _ μ x z r hr => support_moves μ x z r hr⟩
theorem passed : AllCommitted := passed_proof
end MoulinMajority.Adaptive
