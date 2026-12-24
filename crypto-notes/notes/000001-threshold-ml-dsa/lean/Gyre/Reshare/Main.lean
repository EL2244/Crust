import Gyre.Reshare.Proof.Top
import Gyre.Reshare.Proof.Release
import Gyre.Reshare.Proof.LuckQuantum
import Gyre.Reshare.Proof.StrongQuantum
import Gyre.Reshare.Proof.QuantumStock
import Gyre.Reshare.Proof.DeliversAmong
/-! # Gyre's engine with committees and resharing: the theorems -/
namespace Gyre.Reshare.Main

theorem carries : Carries := carries_of stepRelease
/-- For any signing circuit with the properties of Suite.Good, and for every adversary. -/
theorem anyCircuit : ToMiddleAll := toMiddleAll carries invariant
theorem realizes : Realizes := realizes_of_carries carries
theorem unforgeable : Unforgeable := unforgeable_of realizes
theorem byRule : ByRule := (quantum_of carries).1
theorem againstQuantum : AgainstQuantum := (quantum_of carries).2
theorem tables : Tables := Reshare.tables
theorem staysQuantum : StaysQuantum := Reshare.staysQuantum
theorem strongRealizes : Strong.Realizes := Strong.realizes
theorem strongUnforgeable : Strong.Unforgeable := Strong.unforgeable
theorem strongAgainstQuantum : Strong.AgainstQuantum := Strong.againstQuantum
theorem strongStaysQuantum : Strong.StaysQuantum := Strong.staysQuantum
theorem quantumToStock : QuantumToStock := quantumToStock_of againstQuantum
theorem strongQuantumToStock : Strong.QuantumToStock := Strong.quantumToStock_of strongAgainstQuantum
theorem fits : Fits := Reshare.fits
theorem keeps : Keeps := Reshare.keeps
theorem small : Small := Reshare.small
theorem delivers : Delivers Engine.gyre := Reshare.delivers Engine.gyreGood
theorem deliversAmong : DeliversAmong Engine.gyre := Reshare.deliversAmong Engine.gyreGood
end Gyre.Reshare.Main
