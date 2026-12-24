import Refine.SeedEngine.Proof.Link.Start
import Refine.SeedEngine.Proof.Link.Weigh
import Refine.SeedEngine.Proof.Link.Sums
import Refine.SeedEngine.Proof.Link.Prove
import Refine.SeedEngine.Proof.Link.Rows
import Refine.SeedEngine.Proof.Link.Gap
import Refine.SeedEngine.Proof.Link.Honest
/-! # The link between bits and residues -/
namespace Refine.SeedEngine.Batch.Proof

theorem linkStarts_holds : LinkStarts := Link.starts
theorem linkWeighs_holds : LinkWeighs := Link.weighs
theorem linkSums_holds : LinkSums := Link.sums
theorem linkSlack_holds : LinkSlack := Link.slacks
theorem linkProves_holds : LinkProves := Link.proves
theorem linkRows_holds : LinkRows := Link.rows
theorem linkGaps_holds : LinkGaps := Link.gaps
theorem linkModel_holds : LinkModel := Link.model
theorem linkHonest_holds : LinkHonest := Link.honest

end Refine.SeedEngine.Batch.Proof
