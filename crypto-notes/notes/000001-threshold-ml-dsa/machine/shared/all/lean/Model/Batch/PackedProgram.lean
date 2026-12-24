import Model.Batch.PackedSound
set_option linter.unusedSectionVars false
namespace MM.Packed
open Lean.Grind MM Sys

variable {F : Type} [Field F] {ι : Type} [DecidableEq ι] {A D O : Type}

/-- The use of an opening (table in specs/moulin-packed.md, section 3): a square of source n, a product under the mask that is
value n, polynomial r of a mixed unit, a nonce or Keep under an unpacking mask, a bit [r < P], or none (masks of audited pairs,
spare outputs). -/
inductive Kind (A D : Type) where
  | sq (n : Nat)
  | prod (n : Nat)
  | mix (dz : Nat → D) (dl : Nat → A) (r : Nat)
  | unp (au : Nat → A)
  | bit
  | unused

/-- The use of a dealt value in the messages modulo P (x̂ of a live pair also enters the rounding message, see PackedQ): source n, a value such as ŝ that rounds 3 to 11 only mask, the mask of one opening, or
a value of the check (coin, random pair, mask ĥ, blind). -/
inductive Role (D : Type) where
  | source (n : Nat)
  | key
  | prod (d : D) (h n : Nat)
  | mix (dz : Nat → D) (r : Nat)
  | unp (d : D) (g : Nat)
  | other

/-- The program of rounds 3 to 11 on a fixed transcript. Value n on S is the dealt polynomial src n, if any, plus the
public polynomial pub n: a fitting shift of a dealt value, or a returned polynomial. -/
structure Send (X : Sys F ι A D) (wd : Nat) where
  fb : Nat
  c : Nat
  lg : Nat
  c0 : F
  nS : Nat
  src : Nat → Option (A × Fin wd)
  pub : Nat → F → F
  prods : D → Nat → List (Aff F × Aff F)
  lin : D → Nat → Aff F
  kind : D → Nat → Kind A D
  role : A → Fin wd → Role D
  lvl : A → Fin wd → Nat

end MM.Packed
