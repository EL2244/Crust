import Refine.Yedoma.Proof.Party.Apart
import Refine.Yedoma.Main
/-! # The claim on the names of streams -/
namespace Refine.Yedoma.Apart
theorem streams : StreamsApart := PartyProof.apart (Proof.partyReturns_of Proof.batchReturns)
end Refine.Yedoma.Apart
