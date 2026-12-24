import Proof.Common.Returns
import Proof.Model.Arm.Call
import Proof.Model.X86.Execute

/-!
# Calls in the working model

A call is a run that ends with the first `RET`. It is stated by a precondition, a postcondition
and a frame, which says what the run may change.
-/

namespace FrodoAsm.Model

namespace X86

open FrodoAsm.X86

/-- The byte at the instruction pointer is `RET`. -/
def at_ret (s : X86State) : Prop := s.memory s.RIP = 0xc3

/-- The code `mc` at `pc`, called with stack pointer `sp`, the return address `ra` there and
arguments `args` in a state of `pre`, returns to `ra` in a state of `post`. It changes only what a
callee may change and the regions `ws` of memory. -/
def call (mc : List (BitVec 8)) (pc sp ra : BitVec 64) (args : List (BitVec 64))
    (ws : List (BitVec 64 × Nat)) (pre post : X86State → Prop) : Prop :=
  calls x86 at_ret
    (fun s => holds_code s pc mc ∧ s.RIP = pc ∧ (s.registers 4#4) = sp ∧
      load64 sp s.memory = ra ∧ passes_args args s ∧ pre s)
    (fun s => s.RIP = ra ∧ (s.registers 4#4) = (sp + 8) ∧ post s)
    (frame ws)

end X86

end FrodoAsm.Model
