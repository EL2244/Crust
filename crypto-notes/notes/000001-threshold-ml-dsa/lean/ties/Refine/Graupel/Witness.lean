import Refine.Graupel.Main
import Refine.Graupel.Witness.Controls
import Refine.Graupel.Witness.Joint
import Refine.Graupel.Witness.Machine
import Refine.Graupel.Witness.Matching
import Refine.Graupel.Witness.Signs
import Refine.Graupel.Witness.Spent
import Refine.Graupel.Witness.Won
/-! # The witnesses and controls, with the claims on parties proved -/
namespace Refine.Graupel.Witness
theorem runs : Reaches := reaches Main.parties
theorem spent : Spends := spends Main.parties
theorem fails : Controls := controls Main.parties
theorem machineRuns : Serves := serves Main.parties
theorem needsTest : Duty := duty Main.parties
theorem matchesHold : MatchesMet := matchesMet
theorem signs : Reached := reached Main.delivers
end Refine.Graupel.Witness
