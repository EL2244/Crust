import Refine.Registry.Proof.Tree

/-! # The top theorem on the crate aggregate-registry -/

namespace Refine.Registry

theorem refines : Claim := ⟨hashes, commits, refuses⟩

end Refine.Registry
