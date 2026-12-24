import NistP.Small.Cpu.Carried0
import NistP.Small.Cpu.Carried8
import NistP.Small.Cpu.Carried10
/-! # No address of code but that of a call becomes the target of a return -/
namespace NistP.Small.Cpu
set_option maxRecDepth 100000

/-- STATUS: a check of the text, evaluated by the kernel, without a theorem on its soundness: an address of code that the x86-64 text forms goes to prefetches and flags only: it is not stored, pushed or copied, if calls and returns match. -/
theorem aimed : X86.machine.code.all placed = true ∧ ∀ r ∈ [0, 8, 10], ∃ own lent back kept, carried X86.machine r own lent back kept = true :=
  ⟨by kernel_decide, by simp only [List.forall_mem_cons]; exact ⟨⟨_, _, _, _, carried0⟩, ⟨_, _, _, _, carried8⟩, ⟨_, _, _, _, carried10⟩, nofun⟩⟩

end NistP.Small.Cpu
