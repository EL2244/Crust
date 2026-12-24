import Refine.GlazeJoined.Proof.Relation.Roots
/-! # Values at the roots of X^256 + 1 -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Rel

theorem residues_spec (x : Slice I64) (h : ∀ v ∈ x.val, |v.val| < 2 ^ 62) : relation.residues x ⦃ r => Holds r.val (residues (ints x.val)) ⦄ := residues_spec' x h
/-- On any words it returns words below P. -/
theorem residues_any (x : Slice I64) : relation.residues x ⦃ r => r.length = x.length ∧ Words r.val ⦄ := residues_any' x
theorem at_roots_spec (v : Fps) (V : List F) (hv : Holds v.val V) (hl : V.length = 256) :
    relation.at_roots v ⦃ r => Holds r.val ((List.range 256).map fun j => eval V (zeta j)) ⦄ := at_roots_spec' v V hv hl
theorem back_from_roots_spec (v : Fps) (V : List F) (hv : Holds v.val V) (hl : V.length = 256) :
    relation.back_from_roots v ⦃ r => Holds r.val ((List.range 256).map fun t => ∑ j ∈ range 256, V.getD j 0 * zeta j ^ t) ⦄ := back_from_roots_spec' v V hv hl
theorem whole_spec (κ : Std.Array I32 128#usize) : relation.whole κ ⦃ r => ip r.val = adjoined (ints κ.val) ⦄ := whole_spec' κ
theorem kappa_hat_spec (κ : Std.Array I32 128#usize) : relation.kappa_hat κ ⦃ r => r.val.length = 256 ∧ Words r.val.val ∧
    (r.val.val.take 128).map fp = hat (ints κ.val) ⦄ := kappa_hat_spec' κ
theorem zeta_inv (j : ℕ) (h : j < 256) : zeta (255 - j) = (zeta j)⁻¹ := zeta_inv' j h
theorem zeta_pow (j : ℕ) : zeta j ^ 256 = -1 := zeta_pow' j

end Refine.GlazeJoined
