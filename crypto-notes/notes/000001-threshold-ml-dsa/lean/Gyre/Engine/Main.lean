import Gyre.Engine.Proof.Top
import Gyre.Engine.Proof.Other
import Gyre.Engine.Proof.Release
import Gyre.Engine.Proof.StrongQuantum
import Gyre.Engine.Proof.QuantumStock
import Gyre.Engine.Proof.SchemeCaps
import Gyre.Engine.Proof.ProgressChance
/-! # Gyre's engine: the theorems -/
namespace Gyre.Engine.Main

theorem carries : Carries := carries_of stepRelease stepOther
/-- For any signing circuit with the properties of `Suite.Good`, and for every adversary. -/
theorem anyCircuit : ToMiddleAll := toMiddleAll carries invariant
/-- The same with the chance of luck bounded, as Statement/AnyCircuit states it. -/
theorem goodCircuit : ToMiddle := toMiddle anyCircuit luckBound
theorem realizes : Realizes := realizes_of_carries carries
theorem unforgeable : Unforgeable := unforgeable_of realizes
theorem byRule : ByRule := (quantum_of carries).1
theorem againstQuantum : AgainstQuantum := (quantum_of carries).2
theorem tables : Tables := Engine.tables
theorem staysQuantum : StaysQuantum := Engine.staysQuantum
theorem smallAt25 : SmallAt25 := Engine.smallAt25
theorem strongRealizes : Strong.Realizes := Strong.realizes
theorem strongUnforgeable : Strong.Unforgeable := Strong.unforgeable
theorem strongByRule : Strong.ByRule := Strong.byRule
theorem strongAgainstQuantum : Strong.AgainstQuantum := Strong.againstQuantum
theorem strongStaysQuantum : Strong.StaysQuantum := Strong.staysQuantum
theorem quantumToStock : QuantumToStock := quantumToStock_of againstQuantum
theorem strongQuantumToStock : Strong.QuantumToStock := Strong.quantumToStock
theorem fits : Fits := fits_of luckBound
theorem small : Small := Engine.small
theorem atEachHash : Scheme.AtEachHash := Scheme.atEachHash
theorem atRandomHash : Scheme.AtRandomHash := Scheme.atRandomHash
theorem faithful : Scheme.Faithful := fun _ _ ω x s => Scheme.reading_spec _ ω x (s, ())
/-- The Gyre circuit meets what the engine needs. -/
theorem gyreIsGood : Nonempty gyre.Good := ⟨gyreGood⟩
theorem fewReads : Scheme.FewReads := Scheme.fewReads
theorem adds : Progress.Adds := Progress.adds
theorem finishes : Progress.Finishes := Progress.finishes
theorem closes : Progress.Closes := Progress.closes
theorem opens : Progress.Opens := Progress.opens
end Gyre.Engine.Main
