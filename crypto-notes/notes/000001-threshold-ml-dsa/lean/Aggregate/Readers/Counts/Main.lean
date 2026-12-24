import Aggregate.Readers.Counts.Proof
/-! The theorems on counts, on families and on the tree game. The claims stand in `Aggregate.Readers.Counts.Statement`. -/
namespace Aggregate
theorem Quantum.Tables.counts : Quantum.Tables.Counts := Quantum.Tables.counted
theorem formsNear : FormsNear := forms_near
theorem Flat.families : Flat.Families := Flat.on_families
theorem Half.families [Half.Shake] : Half.Families := Half.on_families
theorem Registered.families : Families three ∧ Families Registered.one := ⟨families_of three_good, families_of one_good⟩
theorem Alone.families : Alone.Families := Alone.on_families
theorem High.families : High.Families := High.on_families
theorem Tree.quantumAtTreeGame : Tree.QuantumAtTreeGame := Tree.quantum_sum
end Aggregate
