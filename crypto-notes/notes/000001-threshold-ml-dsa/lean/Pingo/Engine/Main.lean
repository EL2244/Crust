import Pingo.Engine.Statement
import Pingo.Engine.Proof.Assemble
import Pingo.Engine.Proof.Quiet
import Pingo.Engine.Proof.Figure
import Pingo.Engine.Proof.Subfield
import Pingo.Engine.Proof.Pads
import Pingo.Engine.Proof.FiatShamir
import Pingo.Engine.Proof.Honest
import Pingo.Engine.Proof.Realizes

/-! # Pingo, the engine for the coins: the theorems -/
namespace Pingo.Engine

theorem realizesGeneral : RealizesGeneral := Proof.realizesGeneral
theorem quiet : Quiet := Proof.quiet
theorem simulatorCalls : SimulatorCalls := Proof.simulatorCalls
theorem forwards : Forwards := Proof.forwards
theorem figure : Figure := Proof.figure
theorem subfield : Subfield := Proof.subfield
theorem sums : Sums := Proof.sums
theorem pads : Pads := Proof.pads
theorem shows : Shows := Proof.shows
theorem posterior : Posterior := Proof.posterior
theorem complete : Complete := Proof.complete
theorem roundByRound : RoundByRound := Proof.roundByRound
theorem fiatShamir : FiatShamir := Proof.fiatShamir
theorem blinds : Blinds := Proof.blinds
theorem realizes : Realizes := Proof.realizes
theorem realizesRows : RealizesRows := Proof.realizesRows
theorem circuitClaim : CoinCircuit := Proof.circuitClaim
theorem passes : Passes := Proof.passes

end Pingo.Engine
