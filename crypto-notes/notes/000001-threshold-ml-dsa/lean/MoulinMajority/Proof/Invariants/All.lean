import MoulinMajority.Proof.Invariants.Moves
import MoulinMajority.Proof.Invariants.Passed
import MoulinMajority.Proof.Invariants.Support
noncomputable section
namespace MoulinMajority
open Classical Finset Shared.Games
theorem keeps : Keeps := fun _ _ hG _ => ⟨sane_empty, fun x _ _ hw ⟨μ, hμ⟩ => hμ ▸ sane_move hG hw μ x,
  fun _ μ x z r hr => support_moves μ x z r hr⟩
theorem passed : AllCommitted := passed_proof
end MoulinMajority
