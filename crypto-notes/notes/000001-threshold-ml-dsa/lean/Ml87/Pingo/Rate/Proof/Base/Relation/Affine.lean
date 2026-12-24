import Ml87.Glaze.Pingo.Relation.Proof.EquationsSpec
-- A copy of `Pingo.Relation.Proof.Affine`, cut to what is used here.
/-! # The element `whole` commutes with ring maps -/
noncomputable section
namespace Pingo.Relation
open Finset Scores

section Maps
variable {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')

theorem map_whole (κ : Fin 128 → R) (m : Fin 256) : whole (fun t => φ (κ t)) m = φ (whole κ m) := by
  unfold whole; split_ifs <;> simp

end Maps

end Pingo.Relation
