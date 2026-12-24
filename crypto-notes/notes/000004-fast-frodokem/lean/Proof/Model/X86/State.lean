import Proof.Model.Events
import Proof.Common.MemFrame

/-! # The state of an x86-64 processor, and the calling convention on it -/

namespace FrodoAsm.X86

/-- What the routines read and write, and the events so far. -/
structure X86State where
  /-- The instruction pointer. -/
  RIP : BitVec 64
  /-- The general registers. Register 4 is the stack pointer. -/
  registers : BitVec 4 → BitVec 64
  /-- The vector registers. -/
  vregs : BitVec 5 → BitVec 512
  /-- The mask registers. -/
  opmasks : BitVec 3 → BitVec 64
  /-- The zero flag. -/
  zf : Bool
  /-- The memory. -/
  memory : Memory
  /-- The events, the latest first. -/
  events : List trace_event

/-- The bytes `l` are in the memory at `pc`. -/
def holds_code (s : X86State) (pc : BitVec 64) (l : List (BitVec 8)) : Prop :=
  load_list pc l.length s.memory = l

/-- The registers of the first `k` arguments of a call. -/
def arg_regs (k : Nat) : List (BitVec 4) := [7#4, 6#4, 2#4, 1#4, 8#4, 9#4].take k

/-- The arguments of a call are in their registers. -/
def passes_args (args : List (BitVec 64)) (s : X86State) : Prop :=
  (arg_regs args.length).map s.registers = args

/-- From `s` to `s'` the general registers that a callee keeps and the mask registers are kept,
and the memory outside the regions `ws`. -/
def frame (ws : List (BitVec 64 × Nat)) (s s' : X86State) : Prop :=
  (∀ i : BitVec 4, i = 3 ∨ i = 5 ∨ 12 ≤ i.toNat → s'.registers i = s.registers i) ∧
    s'.opmasks = s.opmasks ∧ agrees_outside ws s.memory s'.memory

end FrodoAsm.X86
