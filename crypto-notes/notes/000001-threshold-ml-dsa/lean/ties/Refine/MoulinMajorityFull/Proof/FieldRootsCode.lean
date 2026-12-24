import Refine.MoulinMajorityFull.Proof.FieldRootsCodeMany
open Moulin
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full
open Refine.MoulinMajorityFull.Roots

def invRootOf (x : Fp) : Option Fp := if x ≠ 0 ∧ IsSquare x then some (Proof.sqrtLow x)⁻¹ else none

@[step] theorem inverse_root_spec (a : field.Fp) (ha : FpOk a) :
    field.Fp.inverse_root a ⦃ r => r.map fpOf = invRootOf (fpOf a) ∧ ∀ u, r = some u → FpOk u ⦄ :=
  roots_inverse_root_spec' a ha

@[step] theorem inverse_roots_spec (v : Slice field.Fp) (hv : ∀ x ∈ v.val, FpOk x) :
    field.Fp.inverse_roots v ⦃ r => r.val.map fpOf = v.val.map (fun x => (invRootOf (fpOf x)).getD 0) ∧
      ∀ u ∈ r.val, FpOk u ⦄ :=
  roots_inverse_roots_spec' v hv
end Refine.MoulinMajorityFull
