import Aggregate.RandomSet.Witness.Toys
import Aggregate.Witness.QuantumTables
/-! A control for the random set for readers: its premises can be met. -/
noncomputable section
namespace Aggregate.RandomSet.Witness
open Common Aggregate.Quantum.Tables Aggregate.Quantum.Tables.Witness
variable (X : Fips204.Xof) (b : Fips204.Bound) (addr : Bytes → Bool) (rel : Aggregate.Shown → Unit → Prop)
/-- The toy reader of the module digest meets the premises on readers, its form has digests over at most 4,096 places, and
a fair coin has a rate between 0 and 1. -/
def ReadersMet : Prop := Met X b addr rel ∧ RandomSet.Covers (form X b addr rel) addr 4096 ∧
  0 < rate (unif Bool) ∧ rate (unif Bool) < 1
theorem readersMet : ReadersMet X b addr rel :=
  ⟨met X b addr rel, (shown Bool X b addr _).1, by simp [rate], by simp [rate]; norm_num⟩
end Aggregate.RandomSet.Witness
