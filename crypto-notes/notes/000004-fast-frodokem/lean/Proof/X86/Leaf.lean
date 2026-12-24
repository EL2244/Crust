import Proof.X86.DecodeAppend
import Proof.X86.MemFrame
import Proof.Common.EventLists
import Proof.X86.ReturningRun
import Proof.Common.LoadStore
import Proof.X86.Routines.StraightLine
import Proof.X86.CountedLoop
import Proof.X86.MemOperands
import Proof.Common.Lanes16
import Proof.Model.X86.Execute
import Proof.X86.ValueRunReturning

/-!
# The return and the loops of a routine without a frame

The step of the return, and the events of a routine and of a loop from those of their code.
-/

namespace FrodoAsm.X86

open trace_event

/-- The return of a routine, in continuation form: it loads the return address from the stack
pointer, moves the stack pointer past it and jumps to it. -/
theorem surely_word_ret {code : List (BitVec 8)} {pc o : Nat}
    (hret : (code.drop o).take 1 = [0xc3])
    (Q : X86State → Prop) (regs : BitVec 4 → BitVec 64) (simd : BitVec 5 → BitVec 512)
    (masks : BitVec 3 → BitVec 64) (fl : Bool) (mem : Memory) (ev : List trace_event)
    (stackpointer returnaddress : BitVec 64)
    (hcode : holds_code ⟨BitVec.ofNat 64 pc + BitVec.ofNat 64 o, regs, simd, masks, fl, mem, ev⟩
      (BitVec.ofNat 64 pc) code) (hsp : regs 4#4 = stackpointer)
    (hmem : load64 stackpointer mem = returnaddress)
    (hQ : Q ⟨returnaddress, upd regs 4#4 (stackpointer + 8#64), simd, masks, fl, mem,
      Jumps (BitVec.ofNat 64 pc + BitVec.ofNat 64 (o + 1)) returnaddress ::
        Loads stackpointer 8 :: ev⟩) :
    returns_with x86 Model.X86.at_ret Q
      ⟨BitVec.ofNat 64 pc + BitVec.ofNat 64 o, regs, simd, masks, fl, mem, ev⟩ := by
  have hhere := hret ▸ holds_code_drop_take hcode o 1
  refine .now ⟨at_ret_iff.2 hhere, ?_⟩
  rw [funext fun s' => propext (x86_iff_of_holds_code (o := 0) hhere (Nat.zero_le _) rfl
    (BitVec.add_zero _).symm decodes_to_ret s'), BitVec.add_assoc, ← BitVec.ofNat_add]
  subst hsp hmem
  exact after_unique.2 hQ

/-- The events of a routine that has no frame, from those of its code. -/
def leaf_events (o3 pc : Nat) (stackpointer returnaddress : BitVec 64) (evs : List trace_event) :
    List trace_event :=
  Jumps (BitVec.ofNat 64 pc + BitVec.ofNat 64 (o3 + 1)) returnaddress ::
    Loads stackpointer 8 :: evs

/-- The instruction pointer after pass `u` of `n`, for a loop from offset `top` to offset `done`. -/
def vloop_next (top done pc n u : Nat) : BitVec 64 :=
  BitVec.ofNat 64 pc + BitVec.ofNat 64 (if u + 1 = n then done else top)

/-- The events of the first `u` passes of a loop of `n`, the latest first. -/
def vloop_events (top done pc n : Nat) (evs : Nat → List trace_event) : Nat → List trace_event
  | 0 => []
  | u + 1 =>
    Jumps (BitVec.ofNat 64 pc + BitVec.ofNat 64 done) (vloop_next top done pc n u) ::
      (evs u ++ vloop_events top done pc n evs u)

/-- The events of a loop are in bounds where those of each pass are. -/
theorem vloop_events_inbounds {top done pc n : Nat} {evs : Nat → List trace_event}
    {rr ws : List (BitVec 64 × Nat)} (u : Nat)
    (h : ∀ i : Nat, i < u → trace_within (evs i) rr ws) :
    trace_within (vloop_events top done pc n evs u) rr ws := by
  induction u with
  | zero =>
    exact trace_within_nil rr ws
  | succ u ih =>
    refine trace_within_jump _ _ ?_
    exact (trace_within_append _ _ rr ws).2
      ⟨h u (Nat.lt_succ_self u), ih fun (i : Nat) (hi : i < u) => h i (Nat.lt_succ_of_lt hi)⟩

end FrodoAsm.X86
