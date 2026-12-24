import Proof.Common.Returns
import Proof.Model.Arm.Step

/-! # Calls in the working model of aarch64 -/

namespace FrodoAsm.Model

namespace Arm

open FrodoAsm.Arm

/-- The instruction at the program counter is `RET`. -/
def at_ret (s : ArmState) : Prop := holds_code s s.PC [0xc0, 0x03, 0x5f, 0xd6]

/-- The code `mc` at `pc`, called with stack pointer `sp`, return address `ra` and arguments
`args` in a state of `pre`, returns to `ra` in a state of `post`. It changes only what a callee
may change and the regions `ws` of memory. -/
def call (mc : List (BitVec 8)) (pc sp ra : BitVec 64) (args : List (BitVec 64))
    (ws : List (BitVec 64 × Nat)) (pre post : ArmState → Prop) : Prop :=
  calls arm at_ret
    (fun s => aligned_holds_code s pc mc ∧ s.PC = pc ∧ (s.registers 31#5) = sp ∧ (s.registers 30#5) = ra ∧
      passes_args args s ∧ pre s)
    (fun s => s.PC = ra ∧ post s)
    (frame ws)

end Arm

end FrodoAsm.Model
