import Refine.LargeEngine.Proof.Pointed.Coords
/-! # Units among the points, and the powers of z on integers -/
noncomputable section
namespace Refine.LargeEngine.Proof
open Finset Polynomial Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring)
variable {ρ : Ring}

/-! ## Rings of bits -/
theorem two_pow_huge (h : ρ ≠ .Q) : (2 : Pt ρ) ^ 128 = 0 := by
  cases ρ
  · exact two_pow_G 8 (n := 1) (by norm_num)
  · exact two_pow_G 8 (n := 64) (by norm_num)
  · exact two_pow_G 8 (n := 64) (by norm_num)
  · exact absurd rfl h
  · exact two_pow_G 8 (n := 128) (by norm_num)
theorem two_pow_wide (h : ρ ≠ .Q) (h' : ρ ≠ .Huge) : (2 : Pt ρ) ^ 64 = 0 := by
  cases ρ
  · exact two_pow_G 8 (n := 1) (by norm_num)
  · exact two_pow_G 8 (n := 64) (by norm_num)
  · exact two_pow_G 8 (n := 64) (by norm_num)
  · exact absurd rfl h
  · exact absurd rfl h'
theorem two_bit : (2 : Pt .Bit) = 0 := (pow_one _).symm.trans (two_pow_G 8 (n := 1) (w := 1) le_rfl)
theorem unit_digits (h : ρ ≠ .Q) {a b : ℕ} (ha : a < 256) (hb : b < 256) (ne : a ≠ b) : IsUnit (digits (zed ρ) a - digits (zed ρ) b) := by
  cases ρ
  · exact unit_inG (n := 1) eight ha hb ne
  · exact unit_inG (n := 64) eight ha hb ne
  · exact unit_inG (n := 64) eight ha hb ne
  · exact absurd rfl h
  · exact unit_inG (n := 128) eight ha hb ne
theorem order_G {n : ℕ} (h : 1 ≤ n) (y : GR 8 n) : (IsUnit y → 2 ∣ y * y ^ 254 - 1) ∧ (¬ IsUnit y → 2 ∣ y) := by
  rw [unit_G eight h]
  refine ⟨fun ne => ker_G eight h ?_, fun e => ker_G eight h (not_not.1 e)⟩
  obtain ⟨l, -, -, rfl⟩ := along_onto (monic_G eight n) (degree_G eight h) y
  have e := redG_along eight h (l[·]!)
  have lt := Nat.ofBits_lt_two_pow fun c : Fin 8 => (l[c.val]!).testBit 0
  have z : (Nat.ofBits fun c : Fin 8 => (l[c.val]!).testBit 0) ≠ 0 := fun z => ne (e.trans (by rw [z]; exact digits_zero _))
  have one := Rings.inE_mul_inv eight lt z
  rw [Rings.inE_powE eight, ← e] at one
  rw [map_sub, map_mul, map_pow, map_one, sub_eq_zero]
  exact one
/-- Modulo 2 a unit has an order that divides 255, and a point that is no unit is zero. -/
theorem order_point (h : ρ ≠ .Q) (y : Pt ρ) : (IsUnit y → 2 ∣ y * y ^ 254 - 1) ∧ (¬ IsUnit y → 2 ∣ y) := by
  cases ρ
  · exact order_G (n := 1) (by norm_num) y
  · exact order_G (n := 64) (by norm_num) y
  · exact order_G (n := 64) (by norm_num) y
  · exact absurd rfl h
  · exact order_G (n := 128) (by norm_num) y

/-! ## Residues -/
theorem eq_coord_Q (y : Pt .Q) : y = (coord .Q y 0 : ℤ) := by rw [← elem_Q (coord .Q y), elem_coord]
theorem unit_Q {a : ℤ} (h : (a : ZMod q) ≠ 0) : IsUnit (a : Pt .Q) := by
  rw [← of_int]
  exact (h.isUnit : IsUnit (a : ZMod q)).map (AdjoinRoot.of (modulus .Q X : (ZMod (pub .Q))[X]))
theorem unit_small_Q {a : ℤ} (h : a ≠ 0) (lt : |a| < q) : IsUnit (a : Pt .Q) := by
  refine unit_Q fun e => h (Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e) lt)
theorem inverse_Q {a b : ℤ} (h : (b : ZMod q) = Ring.inverse (a : ZMod q)) : (b : Pt .Q) = Ring.inverse (a : Pt .Q) := by
  by_cases z : (a : ZMod q) = 0
  · rw [z, Ring.inverse_zero] at h
    rw [cast_congr (ρ := .Q) (b := 0) (z.trans Int.cast_zero.symm), cast_congr (ρ := .Q) (b := 0) (h.trans Int.cast_zero.symm),
      Int.cast_zero, Ring.inverse_zero]
  · refine (inverse_eq ?_).symm
    have : ((a * b : ℤ) : ZMod q) = (1 : ℤ) := by
      rw [Int.cast_mul, h, Int.cast_one]; exact Ring.mul_inverse_cancel _ (Ne.isUnit z)
    exact_mod_cast cast_congr (ρ := .Q) this

/-! ## Slots and points -/
theorem slotAt_eq (h : ρ ≠ .Q) (s : ℕ) : slotAt ρ s = digits (zed ρ) s := by cases ρ <;> first | rfl | exact absurd rfl h
theorem pointAt_eq (h : ρ ≠ .Q) (t : large_engine.points.Terms) (j : ℕ) : pointAt t ρ j = digits (zed ρ) (t.base.val + numberAt t j) := by
  cases ρ <;> first | rfl | exact absurd rfl h
theorem number_rises {t : large_engine.points.Terms} (h : Valid t) {i j : ℕ} (lt : i < j) (hj : j < t.n.val) : numberAt t i < numberAt t j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have := h.rising j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 lt with c | rfl
    · exact (ih c (by omega)).trans this
    · exact this
theorem number_lt {t : large_engine.points.Terms} (h : Valid t) {j : ℕ} (hj : j < t.n.val) : t.base.val + numberAt t j < 256 := by
  have := h.apart.1
  rcases Nat.lt_or_ge j (t.n.val - 1) with c | c
  · have := number_rises h c (by omega); omega
  · rwa [show j = t.n.val - 1 by omega]
theorem slot_lt {t : large_engine.points.Terms} (h : Valid t) : t.slots.val < 256 := by have := h.apart.1; have := h.slots; omega
theorem unit_slots (ρ : Ring) {a b : ℕ} (ha : a < 256) (hb : b < 256) (ne : a ≠ b) : IsUnit (slotAt ρ a - slotAt ρ b) := by
  by_cases h : ρ = .Q
  · subst h
    have := unit_small_Q (a := (b : ℤ) - a) (by omega) (abs_lt.2 ⟨by simp only [q]; omega, by simp only [q]; omega⟩)
    convert this using 1
    simp only [slotAt]; push_cast; ring
  · rw [slotAt_eq h, slotAt_eq h]; exact unit_digits h ha hb ne
theorem unit_points (ρ : Ring) {t : large_engine.points.Terms} (v : Valid t) {a b : ℕ} (ha : a < t.n.val) (hb : b < t.n.val) (ne : a ≠ b) :
    IsUnit (pointAt t ρ a - pointAt t ρ b) := by
  have la := number_lt v ha
  have lb := number_lt v hb
  have : numberAt t a ≠ numberAt t b := by
    rcases Nat.lt_or_gt_of_ne ne with c | c
    exacts [(number_rises v c hb).ne, (number_rises v c ha).ne']
  by_cases h : ρ = .Q
  · subst h
    have := unit_small_Q (a := (numberAt t a : ℤ) - numberAt t b) (by omega) (abs_lt.2 ⟨by simp only [q]; omega, by simp only [q]; omega⟩)
    convert this using 1
    simp only [pointAt]; push_cast; ring
  · rw [pointAt_eq h, pointAt_eq h]; exact unit_digits h la lb (by omega)
theorem unit_slot_point (ρ : Ring) {t : large_engine.points.Terms} (v : Valid t) {s j : ℕ} (hs : s < t.base.val) (hj : j < t.n.val) :
    IsUnit (slotAt ρ s - pointAt t ρ j) := by
  have lj := number_lt v hj
  by_cases h : ρ = .Q
  · subst h
    have := unit_small_Q (a := -(s : ℤ) - (numberAt t j + 1)) (by omega) (abs_lt.2 ⟨by simp only [q]; omega, by simp only [q]; omega⟩)
    convert this using 1
    simp only [slotAt, pointAt]; push_cast; ring
  · rw [slotAt_eq h, pointAt_eq h]; exact unit_digits h (by omega) lj (by omega)

/-! ## The product with z on coordinates -/
/-- The coordinates of z times the point with the coordinates f. -/
def twice (f : ℕ → ℤ) (c : ℕ) : ℤ := (if c = 0 ∨ 8 ≤ c then 0 else f (c - 1)) - if c = 0 ∨ c = 1 ∨ c = 3 ∨ c = 4 then f 7 else 0
theorem elem_twice (h : ρ ≠ .Q) (f : ℕ → ℤ) : elem ρ (twice f) = zed ρ * elem ρ f := by
  simp only [elem, coords_eq h, sum_range_succ, sum_range_zero, twice]
  norm_num
  linear_combination (-(f 7 : Pt ρ)) * zed_eight h
/-- The coordinates of z^k. -/
def powerAt : ℕ → ℕ → ℤ
  | 0 => fun c => if c = 0 then 1 else 0
  | k + 1 => twice (powerAt k)
theorem elem_powerAt (k : ℕ) (h : ρ = .Q → k = 0) : elem ρ (powerAt k) = zed ρ ^ k := by
  induction k with
  | zero => exact (elem_const 1).trans (by simp)
  | succ k ih =>
    have ne : ρ ≠ .Q := fun e => by simpa using h e
    rw [powerAt, elem_twice ne, ih fun e => absurd e ne, pow_succ']
theorem powerAt_small (k c : ℕ) : |powerAt k c| ≤ 2 ^ k := by
  induction k generalizing c with
  | zero => simp only [powerAt]; split <;> simp
  | succ k ih =>
    have a := abs_le.1 (ih (c - 1))
    have b := abs_le.1 (ih 7)
    rw [powerAt, twice, pow_succ, abs_le]
    constructor <;> split <;> split <;> omega

end Refine.LargeEngine.Proof
