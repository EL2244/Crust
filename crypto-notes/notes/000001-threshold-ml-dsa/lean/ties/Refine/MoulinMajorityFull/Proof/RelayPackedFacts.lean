import Refine.MoulinMajorityFull.Proof.RelayRuns
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup}

theorem partyFor_four (s : St G) (h : Party G) (p : Proc G) (x : TaskOf) (hx : x.kind = 4) :
    s.partyFor h p false x = (s.stored.find? fun e => e.committee = x.committee ∧ e.called = x.keyShare ∧ e.host = h).map (·.party) := by
  simp [St.partyFor, hx]
end Refine.MoulinMajorityFull
