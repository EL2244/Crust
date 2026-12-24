import Refine.StatelessKeygen.Proof.Claim
import Refine.StatelessKeygen.Proof.Coord.Filed
import Refine.StatelessKeygen.Proof.Bodies
import Refine.StatelessKeygen.Proof.Honest
import Refine.StatelessKeygen.Proof.Irreducible
import Refine.StatelessKeygen.Proof.Once
import Refine.StatelessKeygen.Proof.Restart
import Refine.StatelessKeygen.Proof.RoundTrip
import Refine.StatelessKeygen.Proof.View
import Refine.StatelessKeygen.Witness
import Refine.StatelessKeygen.Witness.Loads
import Refine.StatelessKeygen.Witness.Own
import Refine.StatelessKeygen.Witness.PartB
import Refine.StatelessKeygen.Witness.Refuses
import Refine.StatelessKeygen.Witness.Restart
import Refine.StatelessKeygen.Witness.Sound
import Refine.StatelessKeygen.Witness.Stamps
/-! # The tops of the tie of key generation in nunatak-stateless -/
namespace Refine.StatelessKeygen

theorem refines : Claim := claim_holds
theorem loadsKeys : Loads := loads_hold
theorem coordinates : Coordinates := coordinates_hold
theorem filed : Filed := Coord.filed
theorem unrepeated : Unrepeated := Coord.unrepeated
theorem bodiesRun : Joins := joins
theorem writesOnce : WritesOnce := writesOnce_holds
theorem oneView : OneView := oneView_holds
theorem honest : Honest := honest_holds
theorem restarts : Restarts := restarts_hold
theorem roundTrips : RoundTrips := roundTrips_hold
theorem extensionField : IsExtension := isExtension
theorem callsExist : Witness.LawsMet := Witness.lawsMet
theorem viewReached : Witness.ViewReached := Witness.viewReached refines
theorem partB : Witness.PartB := Witness.partB refines
theorem endReached : Witness.EndReached := Witness.endReached refines
theorem loadsMet : Witness.LoadsMet := Witness.loadsMet refines
theorem testsDecide : Witness.TestsDecide := Witness.testsDecide
theorem falseRefused : Witness.FalseRefused := Witness.falseRefused
theorem restartMet : Witness.RestartMet := Witness.restartMet
theorem soundReal : Witness.SoundReal := Witness.soundReal
theorem coordinatorStarts : Witness.CoordinatorStarts := Witness.coordinatorStarts
theorem keptReached : Witness.KeptReached := Witness.keptReached
theorem otherRefused : Witness.OtherRefused := Witness.otherRefused
theorem olderPasses : Witness.OlderPasses := Witness.olderPasses
theorem stampsDiffer : Witness.StampsDiffer := Witness.stampsDiffer
theorem blankRefused : Witness.BlankRefused := Witness.blankRefused

end Refine.StatelessKeygen
