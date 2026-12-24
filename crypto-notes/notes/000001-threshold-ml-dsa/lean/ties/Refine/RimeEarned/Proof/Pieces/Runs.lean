import Refine.RimeEarned.Proof.Pieces.Keygen.All
/-! # The claim on key generation -/
namespace Refine.RimeEarned.Pieces
theorem generates_all : Generates := fun _ C => ⟨_, Keygen.run_claims C⟩
end Refine.RimeEarned.Pieces
