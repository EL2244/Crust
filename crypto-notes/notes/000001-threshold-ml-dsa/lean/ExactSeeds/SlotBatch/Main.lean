import ExactSeeds.SlotBatch.Proof.ValuesLate
import ExactSeeds.SlotBatch.Proof.Prep.RealTop
import ExactSeeds.SlotBatch.Proof.Prep.GatesTop
import ExactSeeds.SlotBatch.Proof.Prep.Passes
import ExactSeeds.SlotBatch.Proof.Joined.Final
import ExactSeeds.SlotBatch.Proof.Joined.Size
import ExactSeeds.SlotBatch.Proof.Joined.AtDesign
import ExactSeeds.SlotBatch.Proof.Joined.Approved
import ExactSeeds.SlotBatch.Proof.Prep.Table
import ExactSeeds.SlotBatch.Proof.Prep.Stocked
import ExactSeeds.SlotBatch.Proof.Joined.Keys
import ExactSeeds.SlotBatch.Proof.Joined.KeyCounts
import ExactSeeds.SlotBatch.Proof.Joined.KeysApproved
import ExactSeeds.SlotBatch.Proof.Joined.Whole
import ExactSeeds.SlotBatch.Proof.Joined.WholeCounts
import ExactSeeds.SlotBatch.Proof.Joined.WholeCountsOne
import ExactSeeds.SlotBatch.Proof.Joined.WholeCountsCalls
import ExactSeeds.SlotBatch.Proof.Joined.DesignWhole
import ExactSeeds.SlotBatch.Proof.Joined.Admitted
import ExactSeeds.SlotBatch.Proof.Joined.Moved
import ExactSeeds.SlotBatch.Witness.JoinWhole
import ExactSeeds.SlotBatch.Proof.Prep.KeyHonest
import ExactSeeds.SlotBatch.Witness.JoinMet
import ExactSeeds.SlotBatch.Witness.JoinSigns
/-! # The exact signer on slots: layouts, batches, key generation and the whole protocol -/
namespace ExactSeeds.SlotBatch

theorem routes : Batch.Routes := Proof.routes
theorem hands : Batch.Hands := Proof.hands
theorem batchLaw : Batch.BatchLaw := Proof.batchLaw
theorem forward : Batch.Forward := Proof.forward
theorem realizes : Prep.Realizes := Prep.Proof.realizes
theorem pages : Prep.Pages := Prep.Proof.pages
theorem sized : Prep.Design.Sized := Prep.Gates.sized
theorem deals : Prep.Design.Deals := Prep.Proof.deals
theorem prepares : Prep.Design.Computed := Prep.Proof.computed
theorem matched : Prep.Design.Matched := Prep.Proof.matched
theorem realized : Prep.Design.Realized := Prep.Proof.realized
theorem sampled : Prep.Design.Sampled := Prep.Proof.sampled
theorem atSize : Prep.Design.AtSize := Prep.Proof.atSize
theorem passes : Prep.Design.Passes := Prep.Proof.passes
theorem outputs : Prep.Design.Outputs := Prep.Proof.outputs
theorem reduces : Joined.Reduces := Joined.Proof.reduces
theorem counted : Joined.Counted := Joined.Proof.counted
theorem unforgeable : Joined.Unforgeable := Joined.Proof.unforgeable
theorem asWritten : Joined.AsWritten := Joined.Proof.asWritten
theorem sizes : Joined.Size := Joined.Proof.size
theorem approved : Joined.Approved := Joined.Proof.approved
theorem atDesign : Joined.AtDesign := Joined.Proof.atDesign_of asWritten sizes
theorem sameValues : SameValues := Proof.sameValues
theorem anyLayout : AnyLayout := Proof.anyLayout
theorem relays : Relays := Proof.relays
theorem onSlots : OnSlots := Proof.onSlots
theorem sharings : Prep.Design.Sharings := Prep.Proof.sharings
theorem carriedMade : Prep.Design.Carried := Prep.Proof.carriedMade
theorem inSlots : Prep.Design.InSlots := Prep.Proof.inSlots
theorem oneSharing : Prep.Design.OneSharing := Prep.Proof.oneSharing
theorem stocked : Prep.Design.Stocked := Prep.Proof.stocked
theorem keySharings : Prep.Key.Design.Sharings := Prep.Proof.keySharings
theorem keysReduce : Joined.KeysReduce := Joined.Proof.keysReduce
theorem keysCounted : Joined.KeysCounted := Joined.Proof.keysCounted
theorem keysUnforgeable : Joined.KeysUnforgeable := Joined.Proof.keysUnforgeable_of keysReduce
theorem approvedOn : Joined.ApprovedOn := Joined.Proof.approvedOn
theorem wholeReduces : Joined.WholeReduces := Joined.Proof.wholeReduces
theorem wholeCounted : Joined.WholeCounted := Joined.Proof.wholeCounted
theorem wholeUnforgeable : Joined.WholeUnforgeable := Joined.Proof.wholeUnforgeable_of wholeReduces unforgeable
theorem wholeAsWritten : Joined.WholeAsWritten := Joined.Proof.wholeAsWritten_of wholeReduces asWritten
theorem ownReads : Joined.OwnReads := Joined.Proof.ownReads
theorem solverCalls : Joined.SolverCalls := Joined.Proof.solverCalls
theorem wholeAtDesign : Joined.WholeAtDesign := Joined.Proof.wholeAtDesign_of wholeReduces wholeCounted atDesign
theorem admitted : Joined.Admitted := Joined.Proof.admitted
theorem deploys : Joined.Deploys := Joined.Proof.deploys
theorem deployed : Joined.Deployed := Joined.Proof.deployed_of unforgeable
theorem deployedAtDesign : Joined.DeployedAtDesign := Joined.Proof.deployedAtDesign_of atDesign
theorem wholeDeploys : Joined.WholeDeploys := Joined.Proof.wholeDeploys
theorem wholeDeployed : Joined.WholeDeployed := Joined.Proof.wholeDeployed_of wholeUnforgeable
theorem wholeDeployedAtDesign : Joined.WholeDeployedAtDesign := Joined.Proof.wholeDeployedAtDesign_of wholeAtDesign
theorem setUpServes : Joined.SetUpServes := Joined.Witness.setUpServes
theorem keyMatched : Prep.Key.Design.Matched := Prep.Proof.keyMatched
theorem keyComputed : Prep.Key.Design.Computed := Prep.Proof.keyComputed
theorem keyExact : Prep.Key.Design.Exact := Prep.Proof.keyExact
theorem keyRealized : Prep.Key.Design.Realized := Prep.Proof.keyRealized
theorem keyAtSize : Prep.Key.Design.AtSize := Prep.Proof.keyAtSize
theorem keyPasses : Prep.Key.Design.Passes := Prep.Proof.keyPasses
theorem premisesMet : Joined.PremisesMet := Witness.Join.premisesMet
theorem keysMet : Joined.KeysMet := Witness.Join.keysMet
theorem wholeMet : Joined.WholeMet := Joined.Witness.wholeMet_of keysMet
theorem signs : Joined.Signs := Joined.Proof.signs
theorem accepted : Joined.Accepted := Joined.Proof.accepted
theorem releases : Joined.Releases := Joined.Proof.releases
theorem canSign : Joined.CanSign := Witness.Join.canSign
end ExactSeeds.SlotBatch
