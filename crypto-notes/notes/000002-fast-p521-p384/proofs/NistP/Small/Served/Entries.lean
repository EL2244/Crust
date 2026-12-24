import NistP.Small.X86.Machine
import NistP.Small.Check.X86Call
import NistP.Kernel.All
/-! # Where the runs in floating point begin -/
namespace NistP.Small.X86
open Isa Isa.Core Isa.X86
set_option maxRecDepth 100000

/-- STATUS: a run on public numbers by the routines in floating point begins at fastp_run_open384; a run on secrets begins where it would without them (`entry_f`). -/
theorem entry_open384 (F) (r : Run) : (r.secret = false → r.opens = true → machine.labels.lookup "fastprun_open384" = some (call machine F r).entry) ∧
    (r.secret = true → (call machine F r).entry = (call machine F { prog := [], consts := [], secret := true }).entry) := by
  refine ⟨fun s o => ?_, fun s => by simp only [call, s, Bool.not_true, Bool.false_and]⟩
  show _ = some ((machine.labels.lookup ("fastprun_" ++ if (!r.secret && r.opens) = true then "open384" else F.name)).getD 0)
  rw [if_pos (by simp [s, o])]
  kernel_decide

end NistP.Small.X86
