import MoulinMajority.Sealed.Adaptive.Keys.Witness.Won
import MoulinMajority.Sealed.Adaptive.Keys.Witness.Forks
import MoulinMajority.Sealed.Adaptive.Keys.Witness.Mended
import MoulinMajority.Sealed.Adaptive.Keys.Witness.Hands
import MoulinMajority.Sealed.Adaptive.Keys.Witness.Signs
import MoulinMajority.Sealed.Adaptive.Keys.Witness.Voids
/-! # Witnesses and controls for key runs under the sealed layer with falls: the theorems -/
namespace MoulinMajority.Adaptive.Sealed.Keys.Witness.Main
theorem fallShows : FallShows := Witness.fallShows
theorem decodes : Decodes := Witness.decodes
theorem storesAcrossFalls : StoresAcrossFalls := Witness.storesAcrossFalls
theorem signsAcrossFalls : SignsAcrossFalls := Witness.signsAcrossFalls
theorem handsAcrossFalls : HandsAcrossFalls := Witness.handsAcrossFalls
theorem handsMet : HandsMet := Witness.handsMet
theorem met : Met := Witness.met
theorem canBeWon : CanBeWon := Witness.canBeWon
theorem canBeWonQuantum : CanBeWonQuantum := Witness.canBeWonQuantum
theorem pastBound : PastBound := Witness.pastBound
theorem changed : Changed := Witness.changed
theorem mended : Mended := Witness.mended
theorem goodFalls : GoodFalls := Witness.goodFalls
theorem brokenKem : BrokenKem := Witness.brokenKem
theorem spoils : Spoils := Witness.spoils
theorem weakest : Weakest := Witness.weakest
end MoulinMajority.Adaptive.Sealed.Keys.Witness.Main
