import Refine.FrazilLarge.Proof.View.Base
import Refine.LargeEngine.Proof.Traced
/-! # The trace, the elements θ and the bytes of a point -/
noncomputable section
namespace Refine.FrazilLarge.View
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.SeedEngine.Proof Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.key (Group)
open large_engine.base (Ring)
open large_engine.points (Terms)
open Common (Bytes Vec)
open Refine.LargeEngine.Proof Finset

theorem wide_self (a : U64) : IsScalar .Wide a a.val := ⟨trivial, rfl⟩
theorem pointIn_elem (a : Element) : IsElem .Wide a (pointIn a) :=
  elem_of_full (ρ := .Wide) nofun (row_eight.2 fun c _ => by rw [nats_getD!]; exact wide_self _)
theorem pointIn_eq {a : Element} {y : Pt .Wide} (h : IsElem .Wide a y) : pointIn a = y := elem_unique (pointIn_elem a) h
theorem pointIn_elems (l : List Element) : AreElems .Wide l (l.map pointIn) := by
  induction l with
  | nil => exact .nil
  | cons a l ih => exact .cons (pointIn_elem a) ih
theorem map_pointIn {l : List Element} {y : List (Pt .Wide)} (h : AreElems .Wide l y) : l.map pointIn = y := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, ih, pointIn_eq h]
theorem coord_pointIn (a : Element) {c : ℕ} (h : c < 8) : coord .Wide (pointIn a) c = (a.val[c]!).val := by
  have := (a.val[c]!).hBounds
  rw [pointIn, coord_elem _ h, nats_getD!]
  exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast this)
/-- A word is the residue of the number for which it stands. -/
theorem wide_val {a : U64} {x : ℤ} (h : IsScalar .Wide a x) : a.val = (x % 2 ^ 64).toNat := by
  have := (ZMod.intCast_eq_intCast_iff' ..).1 h.2
  have lt : a.val < 2 ^ 64 := a.hBounds
  simp only [scalar, pub] at this
  omega

/-! ## The trace is linear -/
theorem trace_mul {ρ : Ring} (i : ℕ) (y : Pt ρ) (f : ℕ → ℤ) :
    (traceAt ρ i (y * elem ρ f) : ZMod (pub ρ)) = ∑ r ∈ range (LargeEngine.coords ρ), (traceAt ρ (i + r) y : ZMod (pub ρ)) * f r := by
  simp only [traceAt, Int.cast_sum, ← mul_assoc, coord_mul_elem, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => sum_congr rfl fun d _ => ?_
  congr 3; ring
theorem trace_coords {ρ : Ring} (i : ℕ) (y : Pt ρ) :
    (traceAt ρ i y : ZMod (pub ρ)) = ∑ k ∈ range (LargeEngine.coords ρ), (traceAt ρ (i + k) 1 : ZMod (pub ρ)) * coord ρ y k := by
  rw [← trace_mul, one_mul, elem_coord]
theorem gram_unit : IsUnit (gram.modulo (pub .Wide)) := (traced_holds.1 .Wide nofun).2
theorem gram_inverse {k c : ℕ} (hk : k < 8) (hc : c < 8) :
    ∑ r ∈ range 8, (traceAt .Wide (k + r) 1 : ZMod (pub .Wide)) * (gram.inverse (2 ^ 64)).val r c = if k = c then 1 else 0 := by
  have := congrFun (congrFun (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 gram_unit)) ⟨k, hk⟩) ⟨c, hc⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  rw [Finset.sum_range]
  refine Eq.trans (sum_congr rfl fun (r : Fin 8) _ => ?_) (this.trans (if_congr Fin.ext_iff rfl rfl))
  refine congrArg₂ (· * ·) rfl ?_
  simp only [Mat.inverse]
  rw [dif_pos ⟨r.2, hc⟩, Int.cast_natCast]
  exact ZMod.natCast_zmod_val _
theorem cast_traceOf (y : Pt .Wide) : (traceOf y : ZMod (2 ^ 64)) = (traceAt .Wide 0 y : ℤ) := by
  rw [traceOf, ← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
  exact ZMod.intCast_mod _ (2 ^ 64)
theorem theta_reads (b : ℕ) (y : Pt .Wide) :
    (traceOf (theta b * y) : ZMod (2 ^ 64)) = (∑ c ∈ range 8, readRow b c * coord .Wide y c : ℤ) := by
  rw [cast_traceOf, mul_comm]
  refine (trace_mul (ρ := .Wide) 0 y _).trans ?_
  have e : ∀ r, (traceAt .Wide (0 + r) y : ZMod (pub .Wide)) = ∑ k ∈ range 8, (traceAt .Wide (k + r) 1 : ZMod (pub .Wide)) * coord .Wide y k :=
    fun r => (trace_coords _ y).trans (sum_congr rfl fun k _ => by rw [zero_add, add_comm])
  have e2 : ∀ c ∈ range 8, ((readRow b c * coord .Wide y c : ℤ) : ZMod (pub .Wide)) = ∑ k ∈ range 8, (∑ r ∈ range 8,
      (traceAt .Wide (k + r) 1 : ZMod (pub .Wide)) * (gram.inverse (2 ^ 64)).val r c) * (readRow b c * coord .Wide y k) := fun c hc => by
    rw [sum_congr rfl fun k hk => by rw [gram_inverse (mem_range.1 hk) (mem_range.1 hc)]]
    simp [mem_range.1 hc]
  refine Eq.trans ?_ ((Int.cast_sum _ _).trans (sum_congr rfl e2)).symm
  simp only [e, show LargeEngine.coords .Wide = 8 from rfl, Int.cast_sum, Int.cast_mul, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun r _ => by ring

/-! ## Bytes -/
theorem flat_eight (f : ℕ → ℕ) (n : ℕ) : ((List.range n).flatMap fun c => le 8 (f c)).length = 8 * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp; omega
theorem flat_at (f : ℕ → ℕ) (b : Bytes) {n c : ℕ} (h : c < n) :
    ((((List.range n).flatMap fun c => le 8 (f c)) ++ b).drop (8 * c)).take 8 = le 8 (f c) := by
  induction n generalizing b with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.append_assoc]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with u | rfl
    · exact ih _ u
    · rw [List.drop_left' (flat_eight f c)]
      simp
theorem pointBytes_length (y : Pt .Wide) : (pointBytes y).length = 64 := flat_eight _ 8
theorem pointOf_bytes (y : Pt .Wide) (b : Bytes) : pointOf (pointBytes y ++ b) = y := by
  conv_rhs => rw [← elem_coord y]
  refine elem_congr fun c hc => congrArg _ ?_
  have h0 := coord_nonneg y c
  have h1 : coord .Wide y c < 2 ^ 64 := by exact_mod_cast coord_lt y c
  rw [pointBytes, flat_at (n := 8) _ b hc, number_le]
  omega

end Refine.FrazilLarge.View
