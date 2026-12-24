import Aggregate.Kernel.Proof.Fast.ModRecorder
import Aggregate.Kernel.Proof.TablesPass
import Aggregate.Kernel.Proof.Tied
/-! # The three tests from their parts -/
open Aggregate.Iop.Mod.Fidelity

namespace Aggregate.Iop.Fidelity.Kernel

open Aggregate.Iop.Fidelity.Tie

/-- The file is read as a list, and its terms are those of the data for rows and for tables. -/
def Agrees (S : StackData) (D : Dat) (b : ℕ) (file : List UInt8) : Prop :=
  ∃ x L, Mod.Fidelity.All.circuitOf b = some x ∧ Mod.Fidelity.Tie.lays.lookup b = some D.ly ∧ Tie.read file = some L ∧
    D.agrees L = true ∧ stackAgrees (S.codes x.c.n) D.ly x.c.n L = true

/-- If the data pass the kernel's tests and each file agrees with them, the three tests pass at the data's placement. -/
theorem passed_of {S : StackData} {D : ℕ → Dat} {file : ℕ → List UInt8} (hS : S.Tested)
    (h : ∀ b ∈ End.bytes, Tied (D b) b ∧ Built.small b = true ∧ Agrees S (D b) b (file b)) :
    End.Passed file fun b => (D b).cert := fun b hb =>
  let ⟨t, s, _, L, hx, hl, hr, ha, hs⟩ := h b hb
  ⟨t _ L hr ha, stack_passes hS hb hl hx hr hs, s⟩

end Aggregate.Iop.Fidelity.Kernel
