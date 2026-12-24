import Refine.LargeEngine.Statement.Wedge
import Refine.LargeEngine.Proof.Pointed
import Refine.LargeEngine.Proof.Traced
/-! # Points modulo 2 -/
noncomputable section
namespace Refine.LargeEngine.Proof.Informs
open Finset Polynomial Classical Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring)
open large_engine.points (Terms)
open large_engine.supply (Kind)
variable {ρ : Ring} (h : ρ ≠ .Q)

include h in
theorem bit_dvd : pub .Bit ∣ pub ρ := by cases ρ <;> first | exact absurd rfl h | norm_num [pub]
/-- The map to the points modulo 2. -/
def toBit : Pt ρ →+* Pt .Bit :=
  AdjoinRoot.lift ((AdjoinRoot.of _).comp (ZMod.castHom (bit_dvd h) _)) (zed .Bit) (by
    rw [← coe_eval₂RingHom, modulus_map, coe_eval₂RingHom, eval₂_X, modulus_eq h, ← modulus_eq (ρ := .Bit) (by simp), modulus_zed])
theorem toBit_zed : toBit h (zed ρ) = zed .Bit := AdjoinRoot.lift_root _
theorem toBit_elem (f : ℕ → ℤ) : toBit h (elem ρ f) = elem .Bit f := by
  simp only [elem, map_sum, map_mul, map_pow, map_intCast, toBit_zed, coords_eq h]
  rfl
theorem coord_toBit (y : Pt ρ) (c : ℕ) : (coord .Bit (toBit h y) c : ZMod (pub .Bit)) = coord ρ y c :=
  coord_of (by rw [← toBit_elem h, elem_coord]) (fun c hc => by rw [coord_past y ((coords_eq h).trans_le hc), Int.cast_zero]) c
theorem toBit_inverse (y : Pt ρ) : toBit h (Ring.inverse y) = Ring.inverse (toBit h y) := by
  by_cases u : IsUnit y
  · exact (inverse_eq (by rw [← map_mul, Ring.mul_inverse_cancel _ u, map_one])).symm
  · obtain ⟨z, e⟩ := (order_point h y).2 u
    rw [Ring.inverse_non_unit _ u, e, map_mul, map_ofNat, two_bit, zero_mul, map_zero, Ring.inverse_zero]
theorem toBit_slotAt (s : ℕ) : toBit h (slotAt ρ s) = slotAt .Bit s := by rw [slotAt_eq h, digits_map, toBit_zed]; rfl
theorem toBit_pointAt (t : Terms) (j : ℕ) : toBit h (pointAt t ρ j) = pointAt t .Bit j := by rw [pointAt_eq h, digits_map, toBit_zed]; rfl
theorem toBit_getD (l : List (Pt ρ)) (k : ℕ) : toBit h (l.getD k 0) = (l.map (toBit h)).getD k 0 := by
  rw [← List.getD_map l 0 (toBit h), map_zero]
theorem toBit_weightAt (N : List (Pt ρ)) (x : Pt ρ) (i : ℕ) : toBit h (weightAt N x i) = weightAt (N.map (toBit h)) (toBit h x) i := by
  simp only [weightAt, map_prod, map_mul, map_sub, toBit_inverse, toBit_getD, List.length_map]
theorem toBit_laneIn (b : ℕ) : toBit h (laneIn ρ b) = laneIn .Bit b := by rw [laneIn_eq h, toBit_elem, laneIn_eq (by simp)]
include h in
theorem lanes_eq : lanes ρ = 4 := by cases ρ <;> first | rfl | exact absurd rfl h
theorem toBit_aim (y : Pt ρ) : toBit h (aim ρ y) = aim .Bit (toBit h y) := by
  simp only [aim, map_sum, map_mul, map_intCast, toBit_laneIn, lanes_eq h]
  refine sum_congr rfl fun b _ => congrArg (· * _) (cast_congr ?_)
  simp only [outAt, Int.cast_sum, Int.cast_mul, coord_toBit, laneOut_eq h, coords_eq h]
  rfl
include h in
theorem traceRatio_eq (c : ℕ) : traceRatio ρ c = (traceAt ρ c 1 : Pt ρ) * Ring.inverse (traceAt ρ 5 1 : Pt ρ) := by
  rw [traceRatio, map_mul, of_int]
  refine congrArg (_ * ·) (inverse_eq ?_).symm
  rw [← of_int, ← map_mul, Ring.mul_inverse_cancel _ (traced_holds.1 ρ h).1, map_one]
theorem toBit_traceRatio (c : ℕ) : toBit h (traceRatio ρ c) = traceRatio .Bit c := by
  have e (k : ℕ) : (traceAt ρ k 1 : Pt .Bit) = traceAt .Bit k 1 := by
    refine cast_congr ?_
    simp only [traceAt, Int.cast_sum, ← coord_toBit h, map_mul, map_pow, map_one, toBit_zed, coords_eq h]
    rfl
  rw [traceRatio_eq h, traceRatio_eq (by simp), map_mul, toBit_inverse, map_intCast, map_intCast, e, e]
theorem toBit_basis (κ : Kind) : (basis ρ κ).map (toBit h) = basis .Bit κ := by
  have eight : coords .Bit = 8 := rfl
  have four : lanes .Bit = 4 := rfl
  unfold basis
  split <;> simp [Function.comp_def, h, toBit_laneIn, toBit_zed, toBit_aim, toBit_traceRatio, lanes_eq h, coords_eq h, eight, four]
/-- An unknown modulo 2. -/
def bitOf (u : Unknown ρ) : Unknown .Bit := u.map fun x => (x.1, toBit h x.2)
theorem toBit_unknowns (t : Terms) (κ : Kind) (last : List (Pt ρ)) :
    (unknowns t ρ κ last).map (bitOf h) = unknowns t .Bit κ (last.map (toBit h)) := by
  have eight : coords .Bit = 8 := rfl
  unfold unknowns
  split <;> simp only [List.map_map, List.map_flatMap, List.map_cons, List.map_nil, ← toBit_basis h, Function.comp_def, bitOf, toBit_aim, map_mul, map_pow,
    map_one, toBit_zed, toBit_getD, coords_eq h, eight]
theorem toBit_weightsOf (t : Terms) (j : ℕ) : (weightsOf t ρ j).map (toBit h) = weightsOf t .Bit j := by
  simp only [weightsOf, slotsAt, pointsOf, List.map_map, Function.comp_def, toBit_weightAt, toBit_slotAt, toBit_pointAt]
theorem toBit_unknown (F : Frame) : (F.unknown ρ).map (bitOf h) = F.unknown .Bit := by
  rw [Frame.unknown, toBit_unknowns, Frame.unknown, Frame.last, Frame.last]
  split
  exacts [by rw [toBit_weightsOf], rfl]
theorem toBit_weight (F : Frame) (r i : ℕ) : toBit h (F.weight ρ r i) = F.weight .Bit r i := by
  simp only [Frame.weight, Frame.nodes, slotsAt, toBit_weightAt, List.map_append, List.map_map, Function.comp_def, toBit_slotAt, toBit_pointAt]
theorem bitOf_getD (l : List (Unknown ρ)) (u : ℕ) : (l.map (bitOf h)).getD u [] = bitOf h (l.getD u []) := List.getD_map l [] (bitOf h)
include h in
/-- The rows of a frame modulo 2. -/
theorem row_bit (F : Frame) (x : ℕ × ℕ) (u : ℕ) : (F.row .Bit x u : ZMod (pub .Bit)) = F.row ρ x u := by
  unfold Frame.row
  split
  · rfl
  · simp only [Frame.onColumns, ← toBit_unknown h, bitOf_getD, ← coord_toBit h, map_list_sum, List.map_map, Function.comp_def, map_mul,
      toBit_weight, bitOf, coords_eq h]
    rfl
include h in
theorem aimMap_bit (t : Terms) (κ : Kind) (j : ℕ) : (aimMap t .Bit κ j).rows = (aimMap t ρ κ j).rows ∧ (aimMap t .Bit κ j).cols = (aimMap t ρ κ j).cols ∧
    ∀ r u, ((aimMap t .Bit κ j).val r u : ZMod (pub .Bit)) = (aimMap t ρ κ j).val r u := by
  have e : unknowns t .Bit κ (if κ = .Gate then weightsOf t .Bit j else []) =
      (unknowns t ρ κ (if κ = .Gate then weightsOf t ρ j else [])).map (bitOf h) := by
    rw [toBit_unknowns]
    split
    exacts [by rw [toBit_weightsOf], rfl]
  simp only [aimMap, e, coords_eq h, List.length_map, bitOf_getD]
  refine ⟨rfl, trivial, fun r u => ?_⟩
  simp only [Int.cast_list_sum, bitOf, List.map_map, Function.comp_def, Int.cast_ite, coord_toBit]
  rfl

end Refine.LargeEngine.Proof.Informs
