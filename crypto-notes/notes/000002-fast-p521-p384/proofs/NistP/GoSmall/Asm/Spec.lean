import Isa.Contract
import Mathlib.Data.ZMod.Basic
/-!
# What is stated of the units in Go's assembly for amd64

A unit is called under ABI0: the return address lies at the stack pointer and the arguments above it.  It may change all registers
but the stack pointer, the frame pointer and the control bits of MXCSR.
-/
namespace NistP.GoSmall.Asm
open Isa Isa.Core Isa.X86

/-- Word i from the address a on. -/
def word (m : Mem) (a : W) (i : Nat) : W := m.word (a + .ofNat 64 (8 * i)) 8 0
/-- x is one of the n bytes from a on. -/
def Among (a : W) (n : Nat) (x : W) : Prop := ∃ o, o < n ∧ x = a + .ofNat 64 o
/-- The event touches some of the n bytes from a on. -/
def Within (a : W) (n : Nat) (e : Event) : Prop := ∃ o, o + e.size ≤ n ∧ e.addr = a + .ofNat 64 o
def Apart (a : W) (n : Nat) (b : W) (k : Nat) : Prop := a.toNat + n ≤ b.toNat ∨ b.toNat + k ≤ a.toNat

/-- The program's constant data is in place, apart from the given ranges. -/
def Constants (env : Env) (p : Program) (m : Mem) (others : List (W × Nat)) : Prop :=
  ∀ j d, p.data[j]? = some d → (env.sym (.data j)).toNat % d.align = 0 ∧ (env.sym (.data j)).toNat + d.size ≤ 2 ^ 64 ∧
    (∀ o, o < d.size → m (env.sym (.data j) + .ofNat 64 o) = byteOf d.words o) ∧ ∀ x ∈ others, Apart x.1 x.2 (env.sym (.data j)) d.size

def ReadsConstants (env : Env) (p : Program) (e : Event) : Prop :=
  e.isStore = false ∧ ∃ j d, p.data[j]? = some d ∧ Within (env.sym (.data j)) d.size e

/-- The call has returned to Go, with the upper parts of the first sixteen vector registers cleared.  With guard, the six flags of MXCSR are set. -/
def Returned (s s' : State) (guard : Bool) : Prop :=
  s'.rip = word s.mem (s.reg 4) 0 ∧ s'.reg 4 = s.reg 4 + 8 ∧ s'.reg 5 = s.reg 5 ∧ 
    s'.reg Loc.mxcsr = (if guard then s.reg Loc.mxcsr ||| 0x3f else s.reg Loc.mxcsr) ∧
    ∀ r l, r < 16 → 2 ≤ l → l < 8 → s'.reg (Loc.v r l) = 0

/-! ## Elements as lists of limbs -/

/-- The lowest bit of each limb. -/
abbrev Weights := List Nat

def value (m : Nat) (at' : Weights) (x : List W) : ZMod m := ((at'.zip x).map fun e => (2 : ZMod m) ^ e.1 * e.2.toNat).sum
def Below (most : List Nat) (x : List W) : Prop := x.length = most.length ∧ ∀ e ∈ x.zip most, e.1.toNat ≤ e.2

end NistP.GoSmall.Asm
