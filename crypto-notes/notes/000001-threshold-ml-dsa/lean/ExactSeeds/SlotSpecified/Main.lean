import ExactSeeds.SlotSpecified.Proof.Closed
import ExactSeeds.SlotSpecified.Proof.LongUse
import ExactSeeds.SlotSpecified.Proof.Moved
import ExactSeeds.SlotSpecified.Proof.MovedWritten
import ExactSeeds.SlotSpecified.Proof.Further
import ExactSeeds.SlotSpecified.Witness.Met
import ExactSeeds.SlotSpecified.Witness.Signs
import ExactSeeds.SlotSpecified.Witness.Wins
import ExactSeeds.SlotSpecified.Witness.Rows
/-! # The whole protocol on slots, on the engine as specified: the theorems -/
namespace ExactSeeds.SlotBatch.Joined.Specified

theorem counted : Counted := Proof.counted
theorem relayed : Relayed := Proof.relayed
theorem reduces : Reduces := Proof.reduces
theorem unforgeable : Unforgeable := Proof.unforgeable
theorem long : Long := Proof.long
theorem byUse : ByUse := Proof.byUse
theorem atDesign : AtDesign := Proof.atDesign
theorem written : Written := Proof.written_of reduces counted Proof.setupCalls
theorem deploys : Deploys := Proof.deploys
theorem deployed : Deployed := Proof.deployed_of unforgeable
theorem deployedAtDesign : DeployedAtDesign := Proof.deployedAtDesign_of atDesign
theorem approved : Approved := Proof.approved
theorem setUpAtSize : SetUpAtSize := Proof.setUpAtSize
theorem writtenAtDesign : WrittenAtDesign := Proof.writtenAtDesign
theorem writtenDeployed : WrittenDeployed := Proof.writtenDeployed
theorem factor : Factor := Proof.factor
theorem inherits : Inherits := Witness.inherits
theorem met : Met := Witness.met
theorem signs : Signs := Witness.signs
theorem issues : Issues := Witness.issues
theorem wins : Wins := Witness.wins
end ExactSeeds.SlotBatch.Joined.Specified
