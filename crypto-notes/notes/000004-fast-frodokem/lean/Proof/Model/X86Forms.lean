import Proof.Model.Call

/-!
# The two forms of a statement of a call

The statements of the routines share two forms: functional correctness of a call, and its
safety (memory accesses in bounds, with the events it records).
-/

namespace FrodoAsm.X86

/-- What a call of a routine needs apart: each region that it writes is outside the code and the
slot of the return address. -/
def apart (pc len : Nat) (sp : BitVec 64) (ws : List (BitVec 64 × Nat)) : Prop :=
  ∀ r : BitVec 64 × Nat, r ∈ ws →
    no_overlap (BitVec.ofNat 64 pc, len) r ∧ no_overlap (sp, 8) r

/-- A call of the code `mc` at `pc0` with the arguments `args`, from a memory that has `pre`,
returns with vector registers and a memory that have `post`. It changes the regions `ws`, the stack
pointer, and the registers that the calling convention gives up. -/
def call_correct (mc : List (BitVec 8)) (pc0 : Nat) (sp ra : BitVec 64) (args : List (BitVec 64))
    (ws : List (BitVec 64 × Nat)) (pre : Memory → Prop)
    (post : (BitVec 5 → BitVec 512) → Memory → Prop) : Prop :=
  calls x86 Model.X86.at_ret
    (fun s => holds_code s (BitVec.ofNat 64 pc0) mc ∧
      s.RIP = BitVec.ofNat 64 pc0 ∧
      (s.registers 4#4) = sp ∧
      load64 sp s.memory = ra ∧
      passes_args args s ∧
      pre (s.memory))
    (fun s => s.RIP = ra ∧
      (s.registers 4#4) = (sp + 8) ∧
      post (s.vregs) (s.memory))
    (frame ws)

/-- A call, from any memory, returns with the events `evs` added to the events `e`. Each load is of
the return address or inside a region of `rr`, and each store inside a region of `ws`. -/
def call_safe (mc : List (BitVec 8)) (pc0 : Nat) (sp ra : BitVec 64) (args : List (BitVec 64))
    (rr ws : List (BitVec 64 × Nat)) (e evs : List trace_event) : Prop :=
  calls x86 Model.X86.at_ret
    (fun s => holds_code s (BitVec.ofNat 64 pc0) mc ∧
      s.RIP = BitVec.ofNat 64 pc0 ∧
      (s.registers 4#4) = sp ∧
      load64 sp s.memory = ra ∧
      passes_args args s ∧
      s.events = e)
    (fun s => s.RIP = ra ∧
      (s.registers 4#4) = (sp + 8) ∧
      ∃ e2, s.events = e2 ++ e ∧ e2 = evs ∧
        trace_within e2 ((sp, 8) :: rr) ws)
    (frame ws)

end FrodoAsm.X86
