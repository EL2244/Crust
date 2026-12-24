import Proof.Model.Events
import Proof.Model.Memory

/-! # The state of aarch64 -/

namespace FrodoAsm.Arm

/-- The program counter, the general registers (31 is the stack pointer), the vector registers,
the zero flag, the memory and the events so far, the newest first. -/
structure ArmState where
  PC : BitVec 64
  registers : BitVec 5 → BitVec 64
  vregs : BitVec 5 → BitVec 128
  z : Bool
  memory : Memory
  events : List trace_event

end FrodoAsm.Arm
