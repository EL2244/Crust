import Gyre.Band.Reshare.Proof.Keeps
import Gyre.Band.Reshare.Proof.QuantumStock
import Gyre.Reshare.Main
/-! # The engine with resharing and wide masks: the theorems -/
namespace Gyre.Band.Reshare.Main

theorem realizes : Realizes := realizes_of Gyre.Reshare.Main.anyCircuit Gyre.Reshare.luckBound
theorem unforgeable : Unforgeable := unforgeable_of realizes
theorem againstQuantum : AgainstQuantum := againstQuantum_of Gyre.Reshare.Main.anyCircuit
theorem staysQuantum : StaysQuantum := Reshare.staysQuantum
theorem quantumToStock : QuantumToStock := quantumToStock_of againstQuantum
theorem fits : Fits := Reshare.fits
theorem keeps : Keeps := Reshare.keeps
theorem delivers : Gyre.Reshare.Delivers Engine.band := Gyre.Reshare.delivers Engine.good
end Gyre.Band.Reshare.Main
