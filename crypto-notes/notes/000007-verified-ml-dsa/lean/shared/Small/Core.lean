import Small.Home
import Machine.Step
/-! A small machine for the proofs: operations common to x86-64 and AArch64 on natural numbers. No statement rests on it: Bridge shows that
each of its steps is a step of the processor model. -/
namespace Small
export Machine (Rights inside)

/-- The n bytes from address a on, low byte first. -/
def load (m : Array Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => rd m a % 256 + 256 * load m (a + 1) n
def store (m : Array Nat) (a v : Nat) : Nat → Array Nat
  | 0 => m
  | n + 1 => store (wr m a (v % 256)) (a + 1) (v / 256) n

inductive Alu | add | sub | mul | and | or | xor | shl | shr | rol | mulh | div
  deriving DecidableEq, Repr
/-- The result on words a, b of w bits. -/
def Alu.eval (w a b : Nat) : Alu → Nat
  | .add => (a + b) % 2 ^ w
  | .sub => (a + 2 ^ w - b) % 2 ^ w
  | .mul => a * b % 2 ^ w
  | .and => a &&& b
  | .or => a ||| b
  | .xor => a ^^^ b
  | .shl => a <<< (b % w) % 2 ^ w
  | .shr => a >>> (b % w)
  | .rol => a <<< (b % w) % 2 ^ w ||| a >>> (w - b % w)
  | .mulh => a * b / 2 ^ w
  | .div => a / b
/-- What the time of the operation may depend on. -/
def Alu.leak (w a b : Nat) : Alu → List Nat
  | .shl | .shr | .rol => [b % w]
  | .div => [a, b]
  | .mul | .mulh => if w = 64 then [a / 2 ^ 32, b / 2 ^ 32] else []
  | _ => []
/-- f on the first k lanes of w bits. -/
def lanes (f : Nat → Nat → Nat) (w : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, a, b => f (a % 2 ^ w) (b % 2 ^ w) + 2 ^ w * lanes f w k (a / 2 ^ w) (b / 2 ^ w)
/-- The word a of w bits in k lanes. -/
def splat (w a : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => a + 2 ^ w * splat w a k

/-- Unsigned comparisons. -/
inductive Cond | lt | ge | eq | ne | le | gt
  deriving DecidableEq, Repr
def Cond.holds (a b : Nat) : Cond → Bool
  | .lt => a < b | .ge => b ≤ a | .eq => a = b | .ne => a ≠ b | .le => a ≤ b | .gt => b < a

/-- The address base + index 2^shift + disp, modulo 2^64. -/
structure Adr where
  base : Nat
  index : Option Nat
  (shift disp : Nat)
  deriving DecidableEq, Repr
inductive Src | reg (r : Nat) | imm (n : Nat) | mem (a : Adr)
  deriving DecidableEq, Repr
/-- Registers 0 to 31 have 64 bits, registers 32 to 63 have 128 bits. Widths w are in bits, sizes n in bytes. Offsets count from
the next instruction, modulo 2^64. -/
inductive Mop
  | alu (op : Alu) (w d a : Nat) (b : Src)
  /-- the low n bytes of b, extended by zeros -/
  | get (n d : Nat) (b : Src)
  | put (n : Nat) (a : Adr) (r : Nat)
  | lea (d : Nat) (a : Adr)
  | near (d off : Nat)
  | cmp (a : Nat) (b : Src)
  | pick (c : Cond) (d : Nat) (a b : Src)
  /-- the condition in the low byte of d -/
  | setb (c : Cond) (d : Nat)
  /-- the product of lo and b in hi and lo; quotient and remainder of hi and lo by b -/
  | mul2 (hi lo b : Nat)
  | div2 (hi lo b : Nat)
  /-- the 16 bits v from bit s on -/
  | movk (d v s : Nat)
  | vec (op : Alu) (w d a : Nat) (b : Src)
  | dup (w d a : Nat)
  | jump (c : Option Cond) (off : Nat)
  /-- sp moves by k bytes; r is stored, or loaded -/
  | push (sp k r : Nat)
  | pop (sp k r : Nat)
  /-- the address of the next instruction is pushed, or goes to register 30; an immediate target is an offset -/
  | call (sp : Option Nat) (t : Src)
  | ret (sp : Option Nat)
  deriving DecidableEq, Repr

/-- flag: the operands of the last comparison, unless arithmetic came after it. No operation reads or writes done and ghost. -/
structure State where
  r : Array Nat
  flag : Option (Nat × Nat)
  ip : Nat
  mem : Array Nat
  done : Nat := 0
  ghost : Isa.Core.State := ⟨fun _ => 0, fun _ => 0, 0⟩

def State.reg (s : State) (r : Nat) : Nat := rd s.r r
def State.set (s : State) (d v : Nat) : State := { s with r := wr s.r d v }
def Adr.at (s : State) (a : Adr) : Nat := (s.reg a.base + (a.index.elim 0 s.reg) <<< a.shift + a.disp) % 2 ^ 64
/-- The low n bytes of an operand, and the address that is read. -/
def Src.val (R : Rights) (s : State) (n : Nat) : Src → Option (Nat × List Nat)
  | .reg r => some (s.reg r % 2 ^ (8 * n), [])
  | .imm v => some (v % 2 ^ (8 * n), [])
  | .mem a => if inside (R.read ++ R.write) (a.at s) n then some (load s.mem (a.at s) n, [a.at s]) else none
/-- What is pushed shows, since it stays on the stack. -/
def pushed (R : Rights) (s : State) (sp k v n : Nat) : Option (State × List Nat) :=
  let a := s.reg sp - k
  if k ≤ s.reg sp ∧ inside [R.stack] a k then some ({ s.set sp a with mem := store s.mem a v n }, [a, v]) else none
def popped (R : Rights) (s : State) (sp k : Nat) : Option (Nat × State × List Nat) :=
  let a := s.reg sp
  if inside [R.stack] a k then some (load s.mem a 8, s.set sp (a + k), [a]) else none

/-- One operation, with ip at the next instruction and f the last comparison: the new state and what the time may depend
on. none: a fault, or a case outside the model. -/
def Mop.run (R : Rights) (s : State) (f : Option (Nat × Nat)) : Mop → Option (State × List Nat)
  | .alu op w d a b => do
    let (y, l) ← b.val R s (w / 8)
    let x := s.reg a % 2 ^ w
    if op = .div ∧ y = 0 then none else pure ({ s.set d (op.eval w x y) with flag := none }, l ++ op.leak w x y)
  | .get n d b => do let (y, l) ← b.val R s n; pure (s.set d y, l)
  | .put n a r => if inside R.write (a.at s) n then some ({ s with mem := store s.mem (a.at s) (s.reg r) n }, [a.at s]) else none
  | .lea d a => some (s.set d (a.at s), [])
  | .near d off => some (s.set d ((s.ip + off) % 2 ^ 64), [])
  | .cmp a b => do let (y, l) ← b.val R s 8; pure ({ s with flag := some (s.reg a, y) }, l)
  | .pick c d a b => do
    let (x, l) ← a.val R s 8
    let (y, l') ← b.val R s 8
    let (u, v) ← f
    pure (s.set d (if c.holds u v then x else y), l ++ l')
  | .setb c d => do let (u, v) ← f; pure (s.set d (s.reg d / 256 * 256 + bit (c.holds u v)), [])
  | .mul2 hi lo b =>
    let (x, y) := (s.reg lo, s.reg b)
    some ({ (s.set lo (x * y % 2 ^ 64)).set hi (x * y / 2 ^ 64) with flag := none }, [x / 2 ^ 32, y / 2 ^ 32])
  | .div2 hi lo b =>
    let (x, y) := (s.reg hi * 2 ^ 64 + s.reg lo, s.reg b)
    if s.reg hi < y then some ({ (s.set lo (x / y)).set hi (x % y) with flag := none }, [x, y]) else none
  | .movk d v k => some (s.set d (s.reg d % 2 ^ k + v * 2 ^ k + s.reg d / 2 ^ (k + 16) * 2 ^ (k + 16)), [])
  | .vec op w d a (.imm k) => some (s.set d (lanes (fun x _ => op.eval w x k) w (128 / w) (s.reg a) 0), [])
  | .vec op w d a (.reg b) => some (s.set d (lanes (op.eval w) w (128 / w) (s.reg a) (s.reg b)), [])
  | .vec .. => none
  | .dup w d a => some (s.set d (splat w (s.reg a % 2 ^ w) (128 / w)), [])
  | .jump none off => some ({ s with ip := (s.ip + off) % 2 ^ 64 }, [])
  | .jump (some c) off => do let (u, v) ← f; pure (if c.holds u v then { s with ip := (s.ip + off) % 2 ^ 64 } else s, [bit (c.holds u v)])
  | .push sp k r => pushed R s sp k (s.reg r) (if r < 32 then 8 else 16)
  | .pop sp k r => do let (v, s, l) ← popped R s sp k; pure (s.set r v, l)
  | .call sp t => do
    let (y, l) ← t.val R s 8
    let (s', l') ← match sp with | some sp => pushed R s sp 8 s.ip 8 | none => pure (s.set 30 s.ip, [])
    pure ({ s' with ip := match t with | .imm _ => (s.ip + y) % 2 ^ 64 | _ => y }, l ++ l')
  | .ret none => some ({ s with ip := s.reg 30 }, [])
  | .ret (some sp) => do let (v, s, l) ← popped R s sp 8; pure ({ s with ip := v }, l)

/-- The decoder reads span bytes. pushes: a call pushes the return address (else it is in register 30). args: the registers of the
first arguments; the others lie on the stack. free: the registers that a function may change; own: those that the code uses besides,
with fp, and gives back. The result is in register 0. -/
structure Target where
  decode : Nat → Option (Mop × Nat)
  (span sp fp : Nat)
  pushes : Bool
  (args free own : List Nat)

end Small
