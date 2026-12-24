import Gyre.Band.Engine.Proof.Top
import Gyre.Band.Engine.Proof.QuantumStock
import Gyre.Engine.Main
/-! # The engine with wide masks: the theorems -/
namespace Gyre.Band.Engine.Main

theorem realizes : Realizes := (all_of Gyre.Engine.Main.carries).1
theorem unforgeable : Unforgeable := (all_of Gyre.Engine.Main.carries).2.1
theorem againstQuantum : AgainstQuantum := (all_of Gyre.Engine.Main.carries).2.2
theorem quantumToStock : QuantumToStock := quantumToStock_of againstQuantum
theorem fits : Fits := Engine.fits
theorem staysQuantum : StaysQuantum := Engine.staysQuantum
end Gyre.Band.Engine.Main
