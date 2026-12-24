import Enrol.Proof.Deal
import Enrol.Proof.Committees
import Enrol.Proof.Lost
import Enrol.Proof.Step
import Enrol.Proof.Reuse
import Enrol.Proof.Fork

/-! # Resharing by enrolled pads: the theorems -/

namespace Enrol.Main

open Enrol

theorem arrives : Arrives := Enrol.arrives
theorem arrivesOpen : ArrivesOpen := Enrol.arrivesOpen
theorem rebuilds : Rebuilds := Enrol.rebuilds
theorem polyPadsFix : PolyPadsFix := polyPadsFix_holds
theorem polyOneRunHides : PolyOneRunHides := polyOneRunHides_holds
theorem pairPadsHide : PairPadsHide := pairPadsHide_holds
theorem pairPadsSameLaw : PairPadsSameLaw := pairPadsSameLaw_holds
theorem lostShift : LostShift := lostShift_holds
theorem lostExact : LostExact := lostExact_holds
theorem lostHides : LostHides := lostHides_holds
theorem lostStep : LostStep := lostStep_holds
theorem chainHides : ChainHides := chainHides_holds
theorem oneDealerFixes : OneDealerFixes := oneDealerFixes_holds
theorem twoSourcesFix : TwoSourcesFix := twoSourcesFix_holds
theorem forkHides : ForkHides := forkHides_holds
theorem adaptiveHides : AdaptiveHides := adaptiveHides_holds

end Enrol.Main
