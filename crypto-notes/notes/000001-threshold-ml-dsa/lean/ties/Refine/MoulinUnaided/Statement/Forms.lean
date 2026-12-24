import Refine.MoulinUnaided.Statement.Core
import Refine.MoulinUnaided.Statement.Wire
/-! # How the code's forms and streams read as those of the wire -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust moulin_core

/-- Words of the machine have 64 bits. -/
def Wide : Prop := Usize.max = 2 ^ 64 - 1
def formOf (v : pack.Vector) : Form := ⟨v.count.val, v.bits.val, v.modulus.val⟩
def formsOf (l : List pack.Vector) : List Form := l.map formOf
/-- The sizes that the protocol's forms keep. -/
def Form.Sane (f : Form) : Prop :=
  f.count ≤ 2 ^ 28 ∧ 0 < f.bits ∧ f.bits ≤ 120 ∧ (f.modulus ≠ 0 → f.bits ≤ 62 ∧ f.modulus ≤ 2 ^ f.bits)
/-- The words l hold the list v of values modulo m. -/
def Holding {ty : UScalarTy} {m : ℕ} (l : List (UScalar ty)) (v : List (ZMod m)) : Prop := nats l = v.map ZMod.val
end Refine.MoulinUnaided.Wire
