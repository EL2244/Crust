import Quantum.Proof.RangePoly
import Quantum.Proof.RangeKernel
import Quantum.Proof.RangeTables
import Quantum.Proof.RangeCore
import Quantum.Proof.RangeDegree
import Quantum.Proof.RangeGame
import Quantum.Proof.RangeGameRule
import Quantum.Proof.BaseFormTop
import Quantum.Proof.BaseTop
import Quantum.Proof.BridgeTop
import Quantum.Proof.Finite
/-! # The rule SmallRange for quantum adversaries -/
namespace Quantum
theorem smallRangeRule : SmallRangeRule := Range.factorRule_of bridge bridgeCounts
  (Range.game_of finitePart Range.tables (Range.degree formed) (Range.core (Range.coreOne Range.polyBound Range.kernelPoly)))
end Quantum
