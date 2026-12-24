import Quantum.LowBits.Proof.Probing
import Common.LowBits.Main
/-! # The low part of the public vector, for quantum forgers: the theorems -/
namespace Quantum.LowBits.Main
theorem forQuantum : Claim := claim Common.LowBits.Main.forStockKeys
theorem forAnyMatrix : AnyMatrix := anyMatrix Common.LowBits.Main.forAnyMatrix
theorem forAnyKeys : AnyKeys := anyKeys Common.LowBits.Main.fits Common.LowBits.Main.pins Common.LowBits.Main.forAnyKeys
theorem countsMet : Counted := counted
end Quantum.LowBits.Main
