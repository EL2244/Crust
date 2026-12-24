import Refine.FrazilRobust.Statement.Safe
import Refine.FrazilRobust.Proof.Safe.Plans
import Refine.FrazilRobust.Proof.Safe.Served
import Refine.FrazilRobust.Proof.Safe.Starts
import Refine.FrazilRobust.Proof.Safe.Party.Letters.Reached
namespace Refine.FrazilRobust.Proof
open frazil_robust (Ext)
theorem accepts_holds [Ext] : Accepts := fun W _ _ _ hg ht hs h =>
  ⟨let ⟨_, _, e, _⟩ := laid W hg ht hs h; ⟨_, e⟩, fun h0 => let ⟨_, _, e, _⟩ := opened W hg ht hs h h0; ⟨_, e⟩⟩
theorem partyRuns_holds [Ext] : PartyRuns := Letters.partyRuns
theorem coordinatorRuns_holds [Ext] : CoordinatorRuns := Served.coordinatorRuns
theorem startsReturn_holds [Ext] : StartsReturn := startsReturn
end Refine.FrazilRobust.Proof
