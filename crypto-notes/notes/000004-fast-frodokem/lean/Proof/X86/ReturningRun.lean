import Proof.Model.Call
import Proof.X86.MemFrame

/-!
# The statement of a routine that returns, from its run

A routine that returns starts with its code in memory, the return address at the stack pointer and
its arguments, and ends with the return address in the instruction pointer and the stack pointer
past it. The frame keeps the registers of the calling convention and the memory outside the regions
that the routine writes. The statement comes from a run in the form that a
simulation proves. It does not read a push or the stack, so it serves routines with a stack and
without.
-/

namespace FrodoAsm.X86

/-- The statement of a routine that returns, from its run `hrun`, with a condition `pre` of the
memory before the call. The run reaches the return address with the stack pointer past it, the
kept registers and the mask registers as they were, any vector registers, the memory changed only
inside `written`, and the events `call` before `e`. `hin` puts the loads of `call` in `loads` and
its stores in `stores`. -/
theorem ensures_of_returning_run_pre {code : List (BitVec 8)} {pc : Nat} {args : List (BitVec 64)}
    {stackpointer returnaddress : BitVec 64} {call : List trace_event}
    {loads stores : List (BitVec 64 × Nat)} (written : List (BitVec 64 × Nat))
    (e : List trace_event) (pre : Memory → Prop)
    (hin : trace_within call loads stores)
    (hrun : ∀ (Q : X86State → Prop) (regs : BitVec 4 → BitVec 64)
      (simd : BitVec 5 → BitVec 512) (masks : BitVec 3 → BitVec 64) (fl : Bool)
      (mem : Memory),
      holds_code ⟨BitVec.ofNat 64 pc, regs, simd, masks, fl, mem, e⟩ (BitVec.ofNat 64 pc)
        code →
      regs 4#4 = stackpointer →
      load64 stackpointer mem = returnaddress →
      passes_args args ⟨BitVec.ofNat 64 pc, regs, simd, masks, fl, mem, e⟩ →
      pre mem →
      (∀ (regs' : BitVec 4 → BitVec 64) (simd' : BitVec 5 → BitVec 512) (fl' : Bool)
          (mem' : Memory),
        regs' 4#4 = stackpointer + 8#64 →
        (∀ i : BitVec 4, i = 3 ∨ i = 5 ∨ 12 ≤ i.toNat → regs' i = regs i) →
        agrees_outside written mem mem' →
        Q ⟨returnaddress, regs', simd', masks, fl', mem', call ++ e⟩) →
      returns_with x86 Model.X86.at_ret Q ⟨BitVec.ofNat 64 pc, regs, simd, masks, fl, mem, e⟩) :
    calls x86 Model.X86.at_ret
      (fun s => holds_code s (BitVec.ofNat 64 pc) code ∧
        s.RIP = BitVec.ofNat 64 pc ∧
        (s.registers 4#4) = stackpointer ∧
        load64 stackpointer s.memory = returnaddress ∧
        passes_args args s ∧
        pre (s.memory) ∧
        s.events = e)
      (fun s => s.RIP = returnaddress ∧
        (s.registers 4#4) = (stackpointer + 8) ∧
        ∃ e2, s.events = e2 ++ e ∧ e2 = call ∧ trace_within e2 loads stores)
      (frame written) := by
  rintro ⟨ip, regs, simd, masks, fl, mem, ev⟩ ⟨hcode, hip, hsp, hret, hargs, hpre, hev⟩
  cases hip
  cases hev
  exact hrun _ regs simd masks fl mem hcode hsp hret hargs hpre
    fun _ _ _ _ hsp' hregs hmem => ⟨⟨rfl, hsp', _, rfl, rfl, hin⟩, hregs, rfl, hmem⟩

end FrodoAsm.X86
