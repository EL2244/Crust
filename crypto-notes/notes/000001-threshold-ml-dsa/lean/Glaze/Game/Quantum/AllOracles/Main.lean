import Glaze.Game.Quantum.Proof.Wire.Top
import Glaze.Game.Quantum.Proof.Wire.Average
import Glaze.Game.Quantum.Proof.Wire.Middle
import Glaze.Game.Quantum.Proof.Wire.Ideals
import Glaze.Game.Quantum.Proof.Wire.Fixed
import Glaze.Game.Quantum.Proof.Wire.Real
import Glaze.Game.Quantum.Proof.Wire.Passes
import Glaze.Game.Quantum.Proof.Wire.Lifted
import Glaze.Game.Quantum.Proof.Wire.Played
import Glaze.Game.Quantum.Proof.Wire.Calls
import Glaze.Game.Quantum.Proof.Wire.Sizes
import Glaze.Game.Quantum.Proof.Joined.Frugal
import Glaze.Game.Quantum.Tosses.Main
import Glaze.Game.Quantum.Whole.Main
import Glaze.Game.Engine.Main
/-! # Glaze on the engine, with `G` for commitments and tosses called in superposition: the theorems -/
namespace Glaze.Game.Quantum
open MoulinUnaided.EngineWire OnEngine.Main
theorem gainedToCoins : Tossing.GainedToCoins := Tossing.gainedToCoins_of tossesNearby Tossing.realSide Tossing.passesDown
  (Tossing.idealSide_of Tossing.fixesHost) Anew.middle Anew.ideals layoutFits redrawGives OnEngine.Main.translation
theorem allLifted : Tossing.AllLifted := Tossing.allLifted
theorem allToCoins : Tossing.AllToCoins := Tossing.allToCoins_of gainedToCoins
theorem allPlayed : Tossing.AllPlayed := Tossing.allPlayed
theorem allCovered : Tossing.AllCovered := Tossing.allCovered
theorem allSolvers : Tossing.AllSolvers := Tossing.allSolvers
theorem allCalls : Tossing.AllCalls := Tossing.allCalls_of Joining.frugal
theorem allSecure : Tossing.AllSecure := Tossing.allSecure_of allToCoins unforgeable seeds sampled
theorem allAssembled : Tossing.AllAssembled := Tossing.allAssembled_of allSecure wholeNamed allPlayed
theorem allSizes : Tossing.AllSizes := Tossing.allSizes_of tossesSized
theorem allInFigures : Tossing.AllInFigures := Tossing.allInFigures_of allSizes allSecure
end Glaze.Game.Quantum
