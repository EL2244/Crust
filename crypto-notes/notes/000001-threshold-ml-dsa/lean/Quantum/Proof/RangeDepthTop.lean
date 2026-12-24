import Quantum.Proof.RangeDepthRotBase
import Quantum.Proof.RangeDepthRotStep
import Quantum.Proof.RangeDepthRotStart
import Quantum.Proof.RangeDepthCount
import Quantum.Proof.RangeDepthWalkCore
import Quantum.Proof.RangeDepthGame
import Quantum.Witness.RangeDepth
/-! # The rule SmallRange with depth, for quantum adversaries -/
namespace Quantum
theorem smallRangeDepthRule : SmallRangeDepthRule := Deep.factorDeep_of (Deep.game
  (Deep.core (Deep.step Deep.genNear Deep.algebra) Deep.rotBasic Deep.rotStart Deep.iotaNorm))
end Quantum
