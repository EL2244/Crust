import Refine.MoulinLines.Proof.Places
import Refine.MoulinLines.Proof.Weights
/-! # The layout of the two profiles -/
noncomputable section
namespace Refine.MoulinLines
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Finset moulin_lines MoulinTracked.Lines MoulinTracked.Rejection Refine.Moulin
open _root_.Moulin (P Fp sign)

open Fits in
theorem layout_of {D M first} {N : Source M.Public M.Secret M.attempts} (F : Fits D M first) (G : Good M first)
    (h : D.own_short.val = 40 ∧ D.own_long.val = M.own ∧ D.variance.val = N.variance ∧ D.noise.val = N.split) :
    Layout D M first N where
  numbers := ⟨by simp only [nats, List.map_cons, List.map_nil, F.prime, F.levels, F.directions, F.attempts], h⟩
  sizes := by
    simp only [List.map_cons, List.map_nil, map_eq (plane_spec F G), map_eq (points_spec F G), map_eq (dropped_spec F G),
      map_eq (lines_spec F G), map_eq (coordinates_spec F G), map_eq (second_spec F G), map_eq (outer_spec F G),
      map_eq (F.signs_spec G), map_eq (row_bytes_spec F G), map_eq (direction_bytes_spec F G), map_eq (public_bytes_spec F G)]
  point p k y z hk hy hz := spec_mono (point_spec F G k y z (hk ▸ p.1.isLt) (hy ▸ p.2.1.isLt) (hz ▸ p.2.2.isLt)) fun r hr => by
    rw [hr, hk, hy, hz, pointNo]
  meets k a b c j ha hb hc hj := spec_mono (meets_spec F G k a b c j ha hb hc hj) fun r hr =>
    ⟨hr, fun l hl => by rw [hr, point_listed l k hb hc hl]⟩
  kind a i _ hi := kind_spec F G a i hi
  place := F.place_spec G
  weight := weight_spec F G
  weights := level_weights_spec F G
  row := row_spec F G
  points_apart := points_apart
  bits_apart := G.bits_apart

theorem fits18 : Fits profile.D18 p18 first18 := by constructor <;> decide +kernel
theorem fits35 : Fits profile.D35 p35 first35 := by constructor <;> decide +kernel
theorem layout18 : Layout profile.D18 p18 first18 source18 :=
  layout_of fits18 good18 (by unfold profile.D18 source18; norm_num)
theorem layout35 : Layout profile.D35 p35 first35 source35 :=
  layout_of fits35 good35 (by unfold profile.D35 source35; norm_num)
end Refine.MoulinLines
