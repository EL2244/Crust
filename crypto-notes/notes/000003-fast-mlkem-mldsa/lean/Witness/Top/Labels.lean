import Gen.Asm.Files
import TCB.Stack
import Witness.Top.Frames
/-! # A public function of `api.c` has the prefix of the routines but no label -/
namespace PQ.Claims

theorem unlabelled : ∀ files ∈ [Top.x86Files, Top.a64Files, []],
    ¬CallsRoutines files (Frames.one (.call (.fn "fastpq_mlkem768_keygen") .nil)) := fun files hf h => by
  have := h _ (.head _) "fastpq_mlkem768_keygen" (by simp [Top.names])
  clear h; revert files; decide +kernel

end PQ.Claims
