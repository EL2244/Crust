import ExactSeeds.Joined.Proof.Moved
import ExactSeeds.Joined.Proof.DesignWhole
import ExactSeeds.Joined.Proof.Signs
import ExactSeeds.Joined.Proof.Carries
import ExactSeeds.Joined.Proof.Size
import ExactSeeds.Joined.Proof.Approved
import ExactSeeds.Joined.Witness.SetupSigns
import ExactSeeds.Joined.Witness.BesideMet
import ExactSeeds.Joined.Proof.AtDesign
import ExactSeeds.Joined.Proof.Keys
import ExactSeeds.Joined.Proof.KeyCounts
import ExactSeeds.Joined.Proof.KeyCountsSize
import ExactSeeds.Joined.Witness.Suite
import ExactSeeds.Joined.Proof.Deploy
import ExactSeeds.Joined.Proof.Whole
import ExactSeeds.Joined.Proof.WholeCounts
import ExactSeeds.Joined.Proof.WholeCountsOne
import ExactSeeds.Joined.Proof.WholeCountsCalls
import ExactSeeds.Joined.Witness.Whole
import ExactSeeds.Joined.Proof.KeysApproved
import ExactSeeds.Joined.Proof.WrittenDesign
import ExactSeeds.Joined.Proof.Long
/-! # The claims on the signer with batches on the engine and runs on shares -/
namespace ExactSeeds.Joined

theorem reduces : Reduces := Proof.reduces
theorem counted : Counted := Proof.counted
theorem unforgeable : Unforgeable := Proof.unforgeable
theorem as_written : AsWritten := Proof.asWritten
theorem sizes : Size := Proof.size
theorem approved : Approved := Proof.approved
theorem signs : Signs := Proof.signs
theorem accepted : Accepted := Proof.accepted
theorem releases : Releases := Proof.releases
theorem can_sign : CanSign := Witness.canSign
theorem signs_beside : SignsBeside := Proof.signsBeside
theorem can_sign_beside : CanSignBeside := Witness.canSignBeside
theorem signs_carried : SignsCarried := Proof.signsCarried
theorem premises_met : PremisesMet := Witness.premisesMet
theorem at_design : AtDesign := Proof.atDesign_of as_written sizes
theorem keys_reduce : KeysReduce := Proof.keysReduce
theorem keys_counted : KeysCounted := Proof.keysCounted
theorem keys_unforgeable : KeysUnforgeable := Proof.keysUnforgeable_of keys_reduce
theorem approved_on : ApprovedOn := Proof.approvedOn
theorem keys_size : KeysSize := Proof.keysSize
theorem keys_met : KeysMet := Witness.keysMet
theorem deploys : Deploys := Proof.deploys
theorem deployed : Deployed := Proof.deployed_of unforgeable
theorem deployed_at_design : DeployedAtDesign := Proof.deployedAtDesign_of at_design
theorem whole_reduces : WholeReduces := Proof.wholeReduces
theorem whole_counted : WholeCounted := Proof.wholeCounted
theorem whole_unforgeable : WholeUnforgeable := Proof.wholeUnforgeable_of whole_reduces
theorem whole_as_written : WholeAsWritten := Proof.wholeAsWritten_of whole_reduces
theorem own_reads : OwnReads := Proof.ownReads
theorem solver_calls : SolverCalls := Proof.solverCalls
theorem whole_met : WholeMet := Witness.wholeMet
theorem name_draw : NameDraw := Proof.nameDraw
theorem same_draw : SameDraw := Proof.sameDraw
theorem written_unforgeable : WrittenUnforgeable := Proof.writtenUnforgeable
theorem written_standard : WrittenStandard := Proof.writtenStandard
theorem written_at_design : WrittenAtDesign := Proof.writtenAtDesign
theorem written_deployed : WrittenDeployed := Proof.writtenDeployed
theorem written_whole : WrittenWhole := Proof.writtenWhole
theorem whole_at_design : WholeAtDesign := Proof.wholeAtDesign_of whole_reduces whole_counted at_design keys_size
theorem long_labels : LongLabels := Proof.longLabels
theorem whole_long : WholeLong := Proof.wholeLong
theorem whole_cipher : WholeCipher := Proof.wholeCipher
theorem whole_deploys : WholeDeploys := Proof.wholeDeploys
theorem whole_deployed : WholeDeployed := Proof.wholeDeployed_of whole_unforgeable
theorem whole_deployed_at_design : WholeDeployedAtDesign := Proof.wholeDeployedAtDesign_of whole_at_design
end ExactSeeds.Joined
