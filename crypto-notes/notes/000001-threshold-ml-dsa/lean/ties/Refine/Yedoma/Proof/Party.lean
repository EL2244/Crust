import Refine.Yedoma.Proof.Party.Whole
import Refine.Yedoma.Proof.Party.Tied
import Refine.Yedoma.Proof.Party.Joins
import Refine.Yedoma.Proof.Party.Sealed
import Refine.Yedoma.Proof.Pool.Calls
import Refine.Yedoma.Proof.Pool.Model
import Refine.Yedoma.Proof.Orders
import Refine.Yedoma.Proof.Request
import Refine.Yedoma.Proof.Sets
import Refine.Yedoma.Proof.Profile
import Refine.Yedoma.Proof.Key
import Refine.Yedoma.Proof.Script
import Refine.Yedoma.Proof.Give
/-! # A holder -/
namespace Refine.Yedoma.Proof

theorem partyFollows_of (B : BatchFollows) : PartyFollows := PartyProof.follows_of fun w =>
  ⟨⟨w, poolReads_of onOrders, poolChanges_of onOrders, poolKeeps, onOrders, onRequests, onSets, onProfiles, onShares⟩, B, scriptFollows, giveFollows⟩
theorem partyReturns_of (B : BatchReturns) : PartyReturns := PartyProof.returns ⟨poolKeeps, B, scriptReturns, giveReturns⟩
theorem partyRuns_of (B : BatchFollows) (R : BatchReturns) : PartyRuns := PartyProof.runs (partyFollows_of B) (partyReturns_of R)
theorem startsAsModel : StartsAsModel := PartyProof.startsAsModel
theorem joinsAsModel : JoinsAsModel := PartyProof.joinsAsModel
theorem readable : Readable := PartyProof.readable
theorem heldAsModel_of (R : BatchReturns) : HeldAsModel := PartyProof.held (partyReturns_of R) poolKeeps scriptAsModel
theorem approvesOnMacs : ApprovesOnMacs := PartyProof.approvesOnMacs
theorem sealedHolder : SealedHolder := PartyProof.sealedHolder
theorem freshSalts : FreshSalts := PartyProof.freshSalts

end Refine.Yedoma.Proof
