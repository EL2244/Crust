import Refine.GlazeLasting.Proof.Relation.Verify
import Refine.GlazeLasting.Proof.Relation.Checks
import Refine.GlazeLasting.Proof.Relation.Leaves
import Refine.GlazeLasting.Proof.Relation.Proves
import Refine.GlazeLasting.Proof.Relation.Fixes
import Refine.GlazeLasting.Proof.Strings
/-! # The claims on the merged block -/
namespace Refine.GlazeLasting.Relation

theorem leaves : LeavesClaim := Rel.leaves_claim
theorem verifies : VerifiesClaim := Rel.verifies
theorem proves : ProvesClaim := Prover.proves
theorem checks : ChecksClaim := Rel.checks
theorem fixes : FixesClaim := Prover.fixes
theorem placed : Placed := Rel.placed_claim
theorem claim : Claim := fun w => { leaves w, verifies w, proves w, checks w, fixes w with }

end Refine.GlazeLasting.Relation
