import Refine.GlazeProof.Proof.Top
import Refine.GlazeProof.Proof.Makes
import Refine.GlazeProof.Proof.Sound
/-! # The tops of the tie of glaze-proof -/
namespace Refine.Glaze.Argument
theorem refines : Claim := ⟨verifies, digests, makes, refuses⟩
theorem sound : Sound := ⟨integers, forced, total, tight, paired, placed, onColumns, fewChallenges, fewRows⟩
end Refine.Glaze.Argument
