import Rust.GlazeLasting.Funs
import Refine.GlazeJoined.Statement.Values
import Glaze.Lasting.Witness.Primes
/-! # Residues modulo Q and refusals (sections 1 and 2 of specs/glaze-lasting.md) -/
noncomputable section
namespace Refine.GlazeLasting
open Aeneas Aeneas.Std Rust glaze_lasting Classical

/-- The modulus of the lasting key. -/
def Q : ℕ := 2 ^ 132 - 10239
abbrev ZQ := ZMod Q
instance : Fact Q.Prime := ⟨Glaze.Lasting.Witness.prime_late⟩
/-- The number in three limbs of 44 bits. -/
def limbs (x : zq.Zq) : ℕ := x.val[0]!.val + 2 ^ 44 * x.val[1]!.val + 2 ^ 88 * x.val[2]!.val
/-- The limbs have 44 bits and hold the least residue of v. -/
def IsZ (x : zq.Zq) (v : ZQ) : Prop := (∀ w ∈ x.val, w.val < 2 ^ 44) ∧ limbs x = v.val
def AreZ (x : List zq.Zq) (v : List ZQ) : Prop := List.Forall₂ IsZ x v
/-- A result of the crate, read by f. The refusals are those of the crate. -/
def outcome {α β : Type} (f : α → β) : core.result.Result α error.Abort → Except error.Abort β | .Ok x => .ok (f x) | .Err e => .error e
/-- Both refuse alike, or both give values in the relation R. -/
def Alike {α β : Type} (R : α → β → Prop) : core.result.Result α error.Abort → Except error.Abort β → Prop
  | .Ok x, .ok y => R x y | .Err e, .error e' => e = e' | _, _ => False
def need (p : Prop) (e : error.Abort) : Except error.Abort Unit := if p then .ok () else .error e

end Refine.GlazeLasting
