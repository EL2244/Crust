import Proof.X86.ReturningRun
import Proof.X86.ValueRunSegments

/-!
# Statements of a routine that returns, from its run

A routine that returns is run as one `value_run_segment` of `Proof/X86/ValueRunSegments.lean`, from
its first instruction to the return address. From that run, this file gives the statement of what
the routine computes and the statement of its events, the latter by `ensures_of_returning_run_pre`
of `Proof/X86/ReturningRun.lean`. Both have the frame of the regions of memory that the run
stores inside.
-/

namespace FrodoAsm.X86

/-- The statement of what a routine that returns computes, from its run as one `value_run_segment`
from the first instruction to the return address. The first state has the code, the stack pointer,
the return address at it, the arguments and `pre` of the memory. The last state has the return
address in the instruction pointer, the stack pointer past it and `post` of the vector registers
and the memory. -/
theorem ensures_of_returning_value_run_simd {code : List (BitVec 8)} {pc : Nat}
    {args : List (BitVec 64)}
    {stackpointer returnaddress : BitVec 64} {call : List trace_event}
    {P : (BitVec 4 → BitVec 64) → (BitVec 5 → BitVec 512) → Memory → Prop}
    {R : (BitVec 5 → BitVec 512) → Memory → (BitVec 4 → BitVec 64) → (BitVec 5 → BitVec 512) →
      Memory → Prop}
    (written : List (BitVec 64 × Nat)) (pre : Memory → Prop)
    (post : (BitVec 5 → BitVec 512) → Memory → Prop)
    (hrun : value_run_segment code pc written stackpointer returnaddress P R (BitVec.ofNat 64 pc)
      returnaddress call)
    (hP : ∀ (regs : BitVec 4 → BitVec 64) (simd : BitVec 5 → BitVec 512)
        (masks : BitVec 3 → BitVec 64) (fl : Bool) (mem : Memory) (ev : List trace_event),
      regs 4#4 = stackpointer →
      passes_args args ⟨BitVec.ofNat 64 pc, regs, simd, masks, fl, mem, ev⟩ →
      pre mem → P regs simd mem)
    (hsp : ∀ (regs : BitVec 4 → BitVec 64) (simd : BitVec 5 → BitVec 512) (mem : Memory)
        (regs' : BitVec 4 → BitVec 64) (simd' : BitVec 5 → BitVec 512) (mem' : Memory),
      pre mem → R simd mem regs' simd' mem' →
      (∀ i : BitVec 4, i = 3 ∨ i = 5 ∨ 12 ≤ i.toNat → regs' i = regs i) →
      agrees_outside written mem mem' → regs' 4#4 = stackpointer + 8#64)
    (hpost : ∀ (regs : BitVec 4 → BitVec 64) (simd : BitVec 5 → BitVec 512) (mem : Memory)
        (regs' : BitVec 4 → BitVec 64) (simd' : BitVec 5 → BitVec 512) (mem' : Memory),
      pre mem → R simd mem regs' simd' mem' →
      (∀ i : BitVec 4, i = 3 ∨ i = 5 ∨ 12 ≤ i.toNat → regs' i = regs i) →
      agrees_outside written mem mem' → post simd' mem') :
    calls x86 Model.X86.at_ret
      (fun s => holds_code s (BitVec.ofNat 64 pc) code ∧
        s.RIP = BitVec.ofNat 64 pc ∧
        (s.registers 4#4) = stackpointer ∧
        load64 stackpointer s.memory = returnaddress ∧
        passes_args args s ∧
        pre (s.memory))
      (fun s => s.RIP = returnaddress ∧
        (s.registers 4#4) = (stackpointer + 8) ∧
        post (s.vregs) (s.memory))
      (frame written) := by
  rintro ⟨ip, regs, simd, masks, fl, mem, ev⟩ ⟨hcode, hip, hsp0, hret, hargs, hpre⟩
  cases hip
  exact hrun _ regs simd masks fl mem ev hcode (hP regs simd masks fl mem ev hsp0 hargs hpre) hret
    fun regs' simd' _ mem' hR hregs hmem =>
      ⟨⟨rfl, hsp regs simd mem regs' simd' mem' hpre hR hregs hmem,
        hpost regs simd mem regs' simd' mem' hpre hR hregs hmem⟩, hregs, rfl, hmem⟩

/-- The statement of the events of a routine that returns, from its run as one
`value_run_segment` from the first instruction to the return address, with the events `call`. The
first state has the stack pointer, the return address there, the arguments `args`, `pre` of its
memory and the events `e`. `hin` is that the loads of `call` are inside `loads` and its stores
inside `stores`. `hP` is for every list of events, so that one proof of it also serves
`ensures_of_returning_value_run_simd`; the proof here reads it at `e`. -/
theorem ensures_of_returning_value_run_events {code : List (BitVec 8)} {pc : Nat}
    {args : List (BitVec 64)} {stackpointer returnaddress : BitVec 64} {call : List trace_event}
    {loads stores : List (BitVec 64 × Nat)}
    {P : (BitVec 4 → BitVec 64) → (BitVec 5 → BitVec 512) → Memory → Prop}
    {R : (BitVec 5 → BitVec 512) → Memory → (BitVec 4 → BitVec 64) → (BitVec 5 → BitVec 512) →
      Memory → Prop}
    (written : List (BitVec 64 × Nat)) (e : List trace_event) (pre : Memory → Prop)
    (hin : trace_within call loads stores)
    (hrun : value_run_segment code pc written stackpointer returnaddress P R (BitVec.ofNat 64 pc)
      returnaddress call)
    (hP : ∀ (regs : BitVec 4 → BitVec 64) (simd : BitVec 5 → BitVec 512)
        (masks : BitVec 3 → BitVec 64) (fl : Bool) (mem : Memory) (ev : List trace_event),
      regs 4#4 = stackpointer →
      passes_args args ⟨BitVec.ofNat 64 pc, regs, simd, masks, fl, mem, ev⟩ →
      pre mem → P regs simd mem)
    (hsp : ∀ (regs : BitVec 4 → BitVec 64) (simd : BitVec 5 → BitVec 512) (mem : Memory)
        (regs' : BitVec 4 → BitVec 64) (simd' : BitVec 5 → BitVec 512) (mem' : Memory),
      pre mem → R simd mem regs' simd' mem' →
      (∀ i : BitVec 4, i = 3 ∨ i = 5 ∨ 12 ≤ i.toNat → regs' i = regs i) →
      agrees_outside written mem mem' → regs' 4#4 = stackpointer + 8#64) :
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
      (frame written) :=
  ensures_of_returning_run_pre written e pre hin
    fun Q regs simd masks fl mem hcode hsp0 hret hargs hpre hQ =>
      hrun Q regs simd masks fl mem e hcode (hP regs simd masks fl mem e hsp0 hargs hpre) hret
        fun regs1 simd1 fl1 mem1 hR hkept hag =>
          hQ regs1 simd1 fl1 mem1 (hsp regs simd mem regs1 simd1 mem1 hpre hR hkept hag) hkept hag

end FrodoAsm.X86
