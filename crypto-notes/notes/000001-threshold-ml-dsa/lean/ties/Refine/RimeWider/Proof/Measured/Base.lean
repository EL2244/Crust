import Refine.RimeWider.Proof.Load
/-! # A signer for a list of sets -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)

/-- A signer for the sets Λ, before its key check. It keeps its pieces, or the share and the rest of its one set. -/
structure IsListed (φ : Fns) (Λ : List Parties) (x : party.Signer) (a : Signer) : Prop extends IsKeyed φ x a where
  listed : ∃ v, x.only = some v ∧ v.val.map (setOf ·.val) = Λ
  holding : Holding Λ a.g.ρ a.i
  data : IsKept φ x a ∧ ¬ Cached Λ a.g.ρ ∨ Cached Λ a.g.ρ ∧
    ∃ s y, x.fixed = some (s, y) ∧ Λ = [setOf s.val] ∧ Both φ a.g.ρ a.piece a.noise a.i y (setOf s.val)
structure IsLimited (φ : Fns) (Λ : List Parties) (x : party.Signer) (a : Signer) : Prop extends IsListed φ Λ x a where
  checked : ∀ S ∈ Λ, KeyCheck a.g.ρ (a.rest φ S)
end Refine.RimeWider
