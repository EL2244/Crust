import Isa.Fetch
import Machine.Forms
/-! One instruction of a call under the C convention, on the processor model of note 000015: registers, ranges of memory, and what shows.
Addresses and lengths are natural numbers. -/
namespace Machine
open Isa Isa.Core

/-- link: the register of the return address; none if a call pushes it. args: the registers of the first arguments; the others lie on
the stack. free: flags and registers that a function may change. own: those that the code uses besides, with fp, and gives back; kept:
the others that a function gives back. upper: parts of vector registers that a write to the lower part clears. equal: the flags that a
comparison of equal words sets. The result is in res. -/
structure Target where
  fetch : Mem → Env
  (sp fp res : Loc)
  link : Option Loc
  (args free own kept upper equal : List Loc)
def Target.held (T : Target) : List Loc := T.sp :: T.fp :: T.own ++ T.kept
/-- What shows of the registers at a call out and at the return. -/
def Target.seen (T : Target) : List Loc := T.free ++ T.held
def flags : List Loc := [.cf, .zf, .sf, .of]
/-- A location that the model does not use. It stands for the flags PF and AF of x86-64, which the model leaves out. -/
def parity : Loc := 21
/-- The 128 bits of vector registers. -/
def lanes (vs : List Nat) : List Loc := vs.flatMap fun v => [.v v 0, .v v 1]
/-- System V. -/
def x64 : Target :=
  ⟨X86.fetch, 4, 15, 0, none, [7, 6, 2, 1, 8, 9], parity :: flags ++ [0, 1, 2, 6, 7, 8, 9, 10, 11] ++ lanes (.range 16), [3, 12, 13, 14], [5], [], [.zf]⟩
open A64 in
/-- AAPCS64, without x18. -/
def a64 : Target :=
  ⟨A64.fetch, spLoc, xLoc 28, xLoc 0, xLoc 30, (List.range 8).map xLoc,
    flags ++ (List.range 18 ++ [30]).map xLoc ++ lanes (.range 8 ++ .range' 16 16), (List.range' 19 9).map xLoc,
    xLoc 29 :: (List.range' 8 8).map (.v · 0), (List.range 32).flatMap fun v => [.v v 2, .v v 3], [zLoc, cLoc]⟩
/-- All rules of the model but those on reloads and on vector multiplication. -/
def observer : Observer :=
  [.prefetch, .bitMask, .accessMask, .predicate, .stringStore, .division, .urshr, .dot, .fmov, .shiftCount, .highHalves, .pushed, .branch]

def val (s : State) (l : Loc) : Nat := (s.reg l).toNat
def load (m : Mem) (a n : Nat) : Nat := m.readNat (.ofNat 64 a) n
def bytes (m : Mem) (a n : Nat) : List Nat := (List.range n).map fun k => (m (.ofNat 64 (a + k))).toNat
/-- The bytes y from address a on. -/
def splice (m : Mem) (a : Nat) (y : List Nat) : Mem :=
  fun x => if a ≤ x.toNat ∧ x.toNat < a + y.length then .ofNat 8 (y.getD (x.toNat - a) 0) else m x

/-- Ranges (start, length) that may be read, written, and used as the stack. -/
structure Rights where
  (read write : List (Nat × Nat))
  stack : Nat × Nat
def inside (l : List (Nat × Nat)) (a n : Nat) : Bool := l.any fun r => r.1 ≤ a && a + n ≤ r.1 + r.2
/-- The access e of an instruction that moves sp from a to b. Only a store of 8 bytes or more at the new sp lowers it, by 16 at
most, and only a load of 8 bytes or less at the old sp that raises it reads the stack. -/
def Rights.allow (R : Rights) (a b : Nat) (e : Event) : Bool :=
  let (x, n) := (e.addr.toNat, e.size)
  if b < a then e.isStore ∧ x = b ∧ (8 ≤ n ∧ n ≤ a - b ∧ a - b ≤ 16) ∧ inside [R.stack] b (a - b) else
  (a = b ∨ b ≤ R.stack.1 + R.stack.2) ∧ (n = 0 ∨ if e.isStore then inside R.write x n else
    inside (R.read ++ R.write) x n ∨ x = a ∧ (n ≤ 8 ∧ n ≤ b - a) ∧ inside [R.stack] a (b - a))
/-- Registers that do not show keep their value, or are cleared with a write to the lower part. -/
def Target.keeps (T : Target) (s t : State) : Bool :=
  ∀ l < Loc.count, l ∈ T.seen ∨ t.reg l = s.reg l ∨ l ∈ T.upper ∧ t.reg l = 0
def words (e : Event) : List Nat := e.rip.toNat :: e.addr.toNat :: e.size :: e.isStore.toNat :: e.leaks.map (·.toNat)
/-- After a comparison of 64-bit words the low bytes of both, which fix PF and AF; after another instruction that writes flags, anything. -/
def shadow (i : Instr) (e : Event) (u : Loc → W) (s : State) : W :=
  match i.mn, i.ops.map (·.read 64) with
  | .s .cmp, [some a, some b] =>
    let low (x : E) := (x.eval (fun _ => 0) 0 s.reg (s.mem.word e.addr e.size)).toNat % 256
    .ofNat 64 (low a + 256 * low b)
  | .s m, _ => if m matches .nop | .mov | .movzx | .lea | .not | .cmov _ | .set _ | .jmp | .jcc _ | .push | .pop | .call | .ret
      then s.reg parity else u parity
  | _, _ => s.reg parity
/-- One listed instruction, whose bytes lie in the range code; u gives the values that the model leaves open. none: a fault. -/
def Target.step (T : Target) (R : Rights) (code : Nat × Nat) (u : Loc → W) (s : State) : Option (List Nat × State) := do
  let (i, next) ← (T.fetch s.mem).code s.rip
  let (t, e) ← stepM T.fetch observer u s
  guard ((listed i ∧ plain i (load s.mem s.rip.toNat 4)) ∧ inside [code] s.rip.toNat (next - s.rip).toNat ∧ R.allow (val s T.sp) (val t T.sp) e ∧ T.keeps s t)
  pure (words e, { t with reg := fun l => if l = parity then shadow i e u s else t.reg l })

end Machine
