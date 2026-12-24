import NistP.Small.Cpu.Main
import NistP.Small.X86.Program
/-! # What code needs of the processor -/
namespace NistP.Small.Cpu
open Isa NistP.Edge NistP.Edge.Isa

/-- All that the function of field f can reach, its routines included, needs no more than l. -/
def Needs (f : String) (l : List Feature) : Prop := ∃ e, X86.machine.labels.lookup ("fastprun_" ++ f) = some e ∧ Within X86.machine e l
def marks (f : String) : ℕ := reached X86.machine ((X86.machine.labels.lookup ("fastprun_" ++ f)).getD 0)
theorem needed {f l s} (h : (X86.machine.labels.lookup ("fastprun_" ++ f)).any (needsBy X86.machine · l s) = true) : Needs f l :=
  let ⟨e, a, b⟩ := (Option.any_eq_true ..).1 h; ⟨e, a, needs_sound b⟩

end NistP.Small.Cpu
