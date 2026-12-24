import Quantum.Proof.RangeDepthRotBase
import Quantum.Proof.RangeDepthRotStep
import Quantum.Proof.RangeDepthRotStart
import Quantum.Proof.RangeDepthCount
import Quantum.Proof.RangeDepthWalkCore
import Ml87.Quantum.Proof.RangeDepthGame
import Quantum.Witness.RangeDepth
-- A copy of `Quantum.Proof.RangeDepthTop` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The rule SmallRange with depth, for quantum adversaries -/
namespace Quantum
theorem smallRangeDepthRule : SmallRangeDepthRule := Deep.factorDeep_of (Deep.game
  (Deep.core (Deep.step Deep.genNear Deep.algebra) Deep.rotBasic Deep.rotStart Deep.iotaNorm))
end Quantum
