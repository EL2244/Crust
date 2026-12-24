import Proof.Model.Arm.Ops
import Proof.Model.Arm.State

/-!
# The parts of an aarch64 instruction

An instruction other than a branch is a list of parts, each a function on states.
-/

namespace FrodoAsm.Arm.Term

open trace_event

/-- An operand: a number, a general register (31 is the stack pointer) or a vector register. -/
inductive Src where
  | c (n : Nat)
  | x (r : BitVec 5)
  | q (r : BitVec 5)

/-- The value of an operand. -/
def Src.read (s : ArmState) : Src → V
  | .c n => ⟨BitVec.ofNat 64 n, 0#128⟩
  | .x r => ⟨s.registers r, 0#128⟩
  | .q r => ⟨0#64, s.vregs r⟩

/-- A part of an instruction: an operation to a register, a number or a sum to a general register,
a comparison, the event of an access, or a load or a store at an offset from a base register. The
letters are a general register (x), a vector register (q) and its low half (d). -/
inductive Micro where
  | setx (d : BitVec 5) (f : FX) (k : Nat) (a b : Src)
  | setq (d : BitVec 5) (f : FQ) (k : Nat) (a b c : Src)
  | setc (d : BitVec 5) (n : Nat)
  | addc (d a : BitVec 5) (n : Nat)
  | cmp (a b : Src)
  | ev (store : Bool) (rn : BitVec 5) (off len : Nat)
  | ldx (d rn : BitVec 5) (off : Nat)
  | ldq (d rn : BitVec 5) (off : Nat)
  | ldd (d rn : BitVec 5) (off : Nat)
  | stx (a rn : BitVec 5) (off : Nat)
  | stq (a rn : BitVec 5) (off : Nat)
  | std (a rn : BitVec 5) (off : Nat)

/-- The event of a load or of a store. -/
def access (store : Bool) (a : BitVec 64) (len : Nat) : trace_event :=
  if store then Stores a len else Loads a len

/-- The state with a new value in a general register. -/
def putx (s : ArmState) (d : BitVec 5) (v : BitVec 64) : ArmState :=
  { s with registers := upd s.registers d v }

/-- The state with a new value in a vector register. -/
def putq (s : ArmState) (d : BitVec 5) (v : BitVec 128) : ArmState :=
  { s with vregs := upd s.vregs d v }

/-- The state with a new memory. -/
def putm (s : ArmState) (m : Memory) : ArmState := { s with memory := m }

/-- The state after a part of an instruction. -/
def Micro.step (s : ArmState) : Micro → ArmState
  | .setx d f k a b => putx s d (f.eval k (a.read s) (b.read s))
  | .setq d f k a b c => putq s d (f.eval k (a.read s) (b.read s) (c.read s))
  | .setc d n => putx s d (BitVec.ofNat 64 n)
  | .addc d a n => putx s d (s.registers a + BitVec.ofNat 64 n)
  | .cmp a b => { s with z := decide ((a.read s).x = (b.read s).x) }
  | .ev st rn off len =>
    { s with events := access st (s.registers rn + BitVec.ofNat 64 off) len :: s.events }
  | .ldx d rn off => putx s d (load64 (s.registers rn + BitVec.ofNat 64 off) s.memory)
  | .ldq d rn off => putq s d (load128 (s.registers rn + BitVec.ofNat 64 off) s.memory)
  | .ldd d rn off =>
    putq s d (zero_ext (load64 (s.registers rn + BitVec.ofNat 64 off) s.memory))
  | .stx a rn off =>
    putm s (store64 (s.registers rn + BitVec.ofNat 64 off) (s.registers a) s.memory)
  | .stq a rn off =>
    putm s (store128 (s.registers rn + BitVec.ofNat 64 off) (s.vregs a) s.memory)
  | .std a rn off =>
    putm s (store64 (s.registers rn + BitVec.ofNat 64 off)
      (bits_at (s.vregs a) (64 * 0) 64) s.memory)

/-- An instruction: whether it needs the stack pointer aligned, and its parts. -/
structure Ins where
  sp : Bool
  parts : List Micro

/-- The states after an instruction: the one after its parts. If the instruction addresses memory
by a stack pointer that is not a multiple of sixteen, every state. -/
def Ins.rel (n : Ins) (s s' : ArmState) : Prop :=
  (n.sp = true → aligned 16 (s.registers 31#5)) → s' = n.parts.foldl Micro.step s

end FrodoAsm.Arm.Term
