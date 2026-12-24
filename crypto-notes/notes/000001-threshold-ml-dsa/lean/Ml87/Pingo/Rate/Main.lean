import Ml87.Pingo.Main
import Ml87.Pingo.Rate.Proof.Lists
import Ml87.Pingo.Rate.Proof.Planes
import Ml87.Pingo.Rate.Proof.Bits
/-! # The rate of Pingo's key check on ML-DSA-87: the theorems -/
namespace Ml87.Pingo.Rate.Main

theorem shaped : Shaped := shaped_holds
theorem room : Room := room_holds
theorem admits : Admits := admits_holds
theorem linked : Linked := Rate.linked
theorem rampRate : RampRate := Rate.rampRate
theorem rampRated : RampRated := rampRated_of onRamp onLift
theorem listLinked : ListLinked := Rate.listLinked
theorem planesRated : PlanesRated := planesRated_of onPieces
theorem pairsRated : PairsRated := pairsRated_of onPieces
theorem teamsRated : TeamsRated := teamsRated_of onPieces
theorem inBits : InBits := Rate.inBits

end Ml87.Pingo.Rate.Main
