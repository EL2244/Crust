import Refine.Yedoma.Statement.Rounds
namespace Refine.Yedoma.Sign
open Aeneas Aeneas.Std Rust yedoma
theorem reduced_of (bits residues) : Reduced (Replies.of bits residues) := by
  intro m u l hl x hx
  obtain ⟨v, _, hv⟩ := Option.bind_eq_some_iff.1 hl
  unfold someUnder at hv
  split at hv
  · next h => cases hv; obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx; exact h.2 z hz
  · cases hv
theorem reduced_replies [X : Engine] (r : X.Run) : Reduced (replies r) := reduced_of _ _
theorem reduced_relayed [X : Engine] (c : X.Relay) : Reduced (relayed c) := reduced_of _ _
end Refine.Yedoma.Sign
