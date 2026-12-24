import MoulinMajority.Sealed.Adaptive.Witness.Signs
import MoulinMajority.Sealed.Adaptive.Witness.Tight
/-! # The witnesses and controls of the sealed layer with falls -/
namespace MoulinMajority.Adaptive.Sealed.Witness.Main
theorem fallShows : FallShows := Witness.fallShows
theorem met : Met := Witness.met
theorem canBeWon : CanBeWon := Witness.canBeWon
theorem canBeWonQuantum : CanBeWonQuantum := Witness.canBeWonQuantum
theorem signsAcrossFalls : SignsAcrossFalls := Witness.signsAcrossFalls
theorem runsFit : RunsFit := Witness.runsFit
theorem pastBound : PastBound := Witness.pastBound
theorem tight : Tight := Witness.tight
theorem staysShut : StaysShut := Witness.staysShut
end MoulinMajority.Adaptive.Sealed.Witness.Main
