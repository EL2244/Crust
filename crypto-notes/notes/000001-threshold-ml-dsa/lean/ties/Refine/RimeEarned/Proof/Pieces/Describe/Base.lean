import Refine.RimeEarned.Proof.Pieces.Sets
import Refine.RimeEarned.Proof.Pieces.Rows
import Refine.RimeEarned.Proof.Bits
import Refine.RimeEarned.Proof.Frame
/-! # How a description is read -/
noncomputable section
namespace Refine.RimeEarned.Pieces
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}

/-- x holds d, which passed its tests. -/
structure IsDescription (φ : Fns) (x : describe.Description) (d : Description) : Prop where
  (read : describe φ d.bytes = .ok d) (bytes : Same x.bytes d.bytes) (row : IsRow x.row d.ρ)
  (did : Rust.bytes x.did.val = d.did φ)
  (place : 68 + 4160 * d.ρ.N = d.bytes.length ∧ ∀ j, d.enrolment j = part d.bytes (68 + 4160 * (j - 1)) 4160)
  (valid : ∀ j, 1 ≤ j → j ≤ d.ρ.N → φ.valid ((d.enrolment j).drop 2592))
end Refine.RimeEarned.Pieces
