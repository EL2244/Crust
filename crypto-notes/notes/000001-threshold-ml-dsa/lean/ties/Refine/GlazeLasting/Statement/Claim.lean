import Refine.GlazeLasting.Statement.Values
import Refine.MoulinUnaided.Statement.Core
/-! # The claims that Check tests (section 6 of specs/glaze-lasting.md) -/
noncomputable section
namespace Refine.GlazeLasting.Check
open Aeneas Aeneas.Std Rust glaze_lasting
open Glaze (F)

/-- The claim that the sum of factor times slot over the terms is the value. -/
structure Claim where
  terms : List (ℕ × F)
  value : F
instance : Inhabited Claim := ⟨⟨[], 0⟩⟩
def ClaimIs (c : check.Claim) (x : Claim) : Prop :=
  List.Forall₂ (fun a b => a.1.val = b.1 ∧ MoulinUnaided.Word a.2 b.2) c.terms.val x.terms ∧ MoulinUnaided.Word c.value x.value
def ClaimsAre (c : List check.Claim) (x : List Claim) : Prop := List.Forall₂ ClaimIs c x
/-- A cap on the counts of claims and terms, above the counts that Check accepts. -/
def Few (x : List Claim) : Prop := x.length < 2 ^ 20 ∧ ∀ c ∈ x, c.terms.length < 2 ^ 20

end Refine.GlazeLasting.Check
