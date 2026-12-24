import ExactSeeds.Specified.Proof.Closed
import ExactSeeds.Specified.Proof.LongUse
import ExactSeeds.Specified.Proof.Moved
import ExactSeeds.Specified.Proof.MovedWritten
import ExactSeeds.Specified.Proof.Further
import ExactSeeds.Specified.Witness.Met
import ExactSeeds.Specified.Witness.Signs
import ExactSeeds.Specified.Witness.Wins
import ExactSeeds.Specified.Witness.Rows
/-! # The whole protocol on the engine as specified: the theorems -/
namespace ExactSeeds.Joined.Specified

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
end ExactSeeds.Joined.Specified
