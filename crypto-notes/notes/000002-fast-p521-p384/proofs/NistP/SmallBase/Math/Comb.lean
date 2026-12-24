import NistP.SmallBase.Math.Digits
import NistP.Spec.Module
import NistP.Spec.ExecThm
/-! # Combs on the curves: shapes and tables -/
namespace NistP.SmallBase
open Finset

variable {C : Curve}

/-- The field operations of the curve. -/
abbrev ops (C : Curve) : Ops C.F := ringOps C.F

/-- What every shape has to meet. -/
structure Room (C : Curve) (s : Shape) : Prop where
  columns : 1 ≤ s.columns
  teeth : 2 ≤ s.teeth
  count : 1 ≤ s.count ∧ s.count ≤ s.teeth
  small : s.bound < C.n
  shifted : s.Shifted

/-- And it has places for all scalars. -/
structure Fits (C : Curve) (s : Shape) : Prop extends Room C s where
  places : C.n < 2 ^ (s.columns * s.teeth)
  plain : s.shift = 0

instance {s} : CoeOut (Fits C s) (Room C s) := ⟨(·.toRoom)⟩

theorem two_ne : (2 : C.F) ≠ 0 := fun e => by
  have h : C.p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 C.p).1 (by exact_mod_cast e)
  have := Nat.le_of_dvd (by decide) h
  have := C.p_mod_four; omega

theorem three_ne : (3 : C.F) ≠ 0 := fun e => by
  have h : C.p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 C.p).1 (by exact_mod_cast e)
  have := Nat.le_of_dvd (by decide) h
  have := C.three_lt_n; have := C.n_lt_p; omega

theorem n_odd : C.n % 2 = 1 := C.n_prime.eq_two_or_odd.resolve_left fun e => by
  have := C.n_lower; have := C.bits_large
  have : 2 ^ 255 ≤ 2 ^ (C.bits - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem not_dvd {x : ℤ} (h0 : x ≠ 0) (h : |x| < C.n) : ¬ (C.n : ℤ) ∣ x := fun d => h0 (Int.eq_zero_of_abs_lt_dvd d h)

theorem not_dvd_odd {x : ℤ} (h0 : x % 2 = 1) (h : |x| < C.n) : ¬ (C.n : ℤ) ∣ x := not_dvd (by omega) h

/-- The point with the coefficients `a` at the teeth of `P`. -/
def Shape.point (s : Shape) (P : C.Point) : (ℕ → ℤ) →+ C.Point := (zmultiplesHom _ P).comp s.val

theorem Shape.point_apply (s : Shape) (P : C.Point) (a) : s.point P a = s.val a • P := rfl

theorem Room.unit {s : Shape} (h : Room C s) {P : C.Point} (hP : P ≠ 0) {a : ℕ → ℤ} (ha : ∀ v, |a v| ≤ 1) {v : ℕ} (hv : v < s.teeth)
    (h0 : a v ≠ 0) : s.point P a ≠ 0 := by
  rw [s.point_apply, Ne, C.zsmul_eq_zero_iff hP]
  refine not_dvd (Shape.val_unit h.columns h.shifted ha hv h0) ?_
  exact (Shape.abs_val_le ha).trans_lt (by exact_mod_cast h.small)

theorem Room.fine {s : Shape} (h : Room C s) {P : C.Point} (hP : P ≠ 0) {a b : ℕ → ℤ} (ha : ∀ v, |a v| ≤ 1 ∧ |b v| ≤ 1 ∧ (a v = 0 ∨ b v = 0))
    {v : ℕ} (hv : v < s.teeth) (h0 : a v ≠ 0) : Fine (s.point P a) (s.point P b) := by
  have k (v) : |a v - b v| ≤ 1 ∧ |a v + b v| ≤ 1 := by obtain ⟨x, y, e | e⟩ := ha v <;> simpa [e]
  have e := (ha v).2.2.resolve_left h0
  exact ⟨map_sub (s.point P) a b ▸ h.unit hP (fun v => (k v).1) hv (by simpa [e]), map_add (s.point P) a b ▸ h.unit hP (fun v => (k v).2) hv (by simpa [e])⟩

theorem map_tableF {G H : Type} [AddCommGroup G] [AddCommGroup H] (φ : G →+ H) (T top i e) :
    φ (tableF T top i e) = tableF (fun v => φ (T v)) (φ top) i e := by simp [tableF, map_sum]

/-- The lists hold the tables of `P`: entry `e` of table `m` is `(x, 2 y)` of the point with the top tooth positive and the signs of `e`. -/
def Tables (s : Shape) (P : C.Point) (t : List (List (C.F × C.F))) : Prop :=
  ∀ m < s.count, let k := s.first (m + 1) - s.first m - 1
    Holds 1 (tableF (fun v => 2 ^ (s.columns * (s.first m + v)) • P) (2 ^ (s.columns * (s.first m + k)) • P) k) (2 ^ k) (t.getD m [])

theorem Room.first_lt {s : Shape} (h : Room C s) (m : ℕ) : s.first m < s.first (m + 1) := Shape.first_lt h.count.1 h.count.2 m
theorem Room.first_le {s : Shape} (h : Room C s) {m : ℕ} (hm : m ≤ s.count) : s.first m ≤ s.teeth :=
  Shape.first_count h.count.1 ▸ Shape.first_mono hm

theorem Shape.point_single (s : Shape) (P : C.Point) {v : ℕ} (hv : v < s.teeth) : s.point P (Pi.single v 1) = 2 ^ s.tooth v • P := by
  rw [s.point_apply, Shape.val_single hv, ← natCast_zsmul]; push_cast; rfl

/-- For a shape that fits the curve, tables of a point exist: `Ops.newComb` makes them (for the witnesses). -/
theorem newComb_spec {s : Shape} (h : Room C s) (p : s.shift = 0) {P : C.Point} {x y : C.F} (hP : IsAff P x y) :
    Tables s P ((ops C).newComb (·⁻¹) 3 216 s x y) := by
  intro m hm k
  obtain ⟨F, hF, e, H⟩ := teeth_spec two_ne three_ne h.teeth hP fun i e => by
    rw [C.zsmul_eq_zero_iff hP.ne_zero, show (3 * 2 ^ i : ℤ) = (3 * 2 ^ i : ℕ) by push_cast; rfl, Int.natCast_dvd_natCast, C.n_prime.dvd_mul] at e
    have := C.three_lt_n
    rcases e with e | e
    · have := Nat.le_of_dvd (by decide) e; omega
    · have := Nat.le_of_dvd (by decide) (C.n_prime.dvd_of_dvd_pow e); omega
  have l1 := h.first_lt m
  have l2 := h.first_le (m := m + 1) hm
  simp only [← Shape.tooth_plain p] at H ⊢
  simp only [Ops.newComb, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hm, Option.map_some, Option.getD_some, e]
  have := (H.take l2).drop (s.first m)
  rw [show s.first (m + 1) - s.first m = k + 1 by omega] at this
  refine newTable_spec two_ne hF this fun v hv e => ?_
  have e1 : tableF (fun v => 2 ^ s.tooth (s.first m + v) • P) (2 ^ s.tooth (s.first m + k) • P) v e =
      s.point P (tableF (fun w => Pi.single (s.first m + w) 1) (Pi.single (s.first m + k) 1) v e) := by
    rw [map_tableF, s.point_single P (by omega), tableF, tableF]
    exact congrArg _ (sum_congr rfl fun w hw => by rw [s.point_single P (by simp at hw; omega)])
  rw [e1, ← s.point_single P (by omega)]
  refine h.fine hP.ne_zero (fun w => ?_) (v := s.first m + k) (by omega) (by simp [tableF_single _ _ _ _ _ hv.le])
  rw [tableF_single _ _ _ _ _ hv.le, Pi.single_apply]
  split_ifs <;> simp [abs_sg] <;> omega

/-- The signed columns of `u` over the tables from `f` up to `g`. -/
def Shape.col (s : Shape) (u f g j : ℕ) : ℤ := s.val (s.seg u (s.first f) (s.first g) j)

end NistP.SmallBase
