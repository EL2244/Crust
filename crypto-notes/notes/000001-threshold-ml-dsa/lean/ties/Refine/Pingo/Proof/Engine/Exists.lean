import Refine.Pingo.Proof.Engine.Bytes
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic
/-! # The field exists -/
noncomputable section
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
namespace Made
section
variable {F : Type} [Field F] [CharP F 2] (z Z : F)

def byteOf (n : ℕ) : F := ∑ c ∈ range 8, (n.testBit c).toNat * z ^ c
theorem bit_xor (x y i : ℕ) : (((x ^^^ y).testBit i).toNat : F) = (x.testBit i).toNat + (y.testBit i).toNat := by
  rw [Nat.testBit_xor]; cases x.testBit i <;> cases y.testBit i <;> simp [CharTwo.add_self_eq_zero]
theorem byteOf_xor (x y : ℕ) : byteOf z (x ^^^ y) = byteOf z x + byteOf z y := by
  simp only [byteOf, bit_xor, add_mul, Finset.sum_add_distrib]
omit [CharP F 2] in
theorem byteOf_congr {x y : ℕ} (h : ∀ c < 8, x.testBit c = y.testBit c) : byteOf z x = byteOf z y :=
  Finset.sum_congr rfl fun c hc => by rw [h c (Finset.mem_range.1 hc)]
omit [CharP F 2] in
theorem byteOf_mod (x : ℕ) : byteOf z (x % 256) = byteOf z x :=
  byteOf_congr z fun c hc => by rw [show 256 = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, decide_eq_true hc, Bool.true_and]
omit [CharP F 2] in
theorem byteOf_half (x : ℕ) (h : x < 256) : byteOf z x = (x.testBit 0).toNat + z * byteOf z (x / 2) := by
  rw [byteOf, byteOf, Finset.sum_range_succ', Finset.sum_range_succ, Finset.sum_range_succ _ 7, ← Nat.testBit_succ x 7,
    Nat.testBit_lt_two_pow (show x < 2 ^ (7 + 1) from h)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, ← Nat.testBit_succ, Bool.toNat_false]
  push_cast; ring
/-- One byte for each power of Z. -/
def spread : ℕ → ℕ → F | 0, _ => 0 | f + 1, n => byteOf z n + Z * spread f (n / 256)
theorem spread_xor (f m n : ℕ) : spread z Z f (m ^^^ n) = spread z Z f m + spread z Z f n := by
  induction f generalizing m n with
  | zero => simp [spread]
  | succ f ih => rw [spread, spread, spread, byteOf_xor, show 256 = 2 ^ 8 from rfl, Nat.xor_div_two_pow, ih]; ring
omit [CharP F 2] in
theorem spread_congr (f : ℕ) {m n : ℕ} (h : ∀ i < 8 * f, m.testBit i = n.testBit i) : spread z Z f m = spread z Z f n := by
  induction f generalizing m n with
  | zero => rfl
  | succ f ih =>
    rw [spread, spread, byteOf_congr z fun c hc => h c (by omega), ih fun i hi => ?_]
    rw [show 256 = 2 ^ 8 from rfl, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, h _ (by omega)]
omit [CharP F 2] in
theorem spread_zero (f : ℕ) : spread z Z f 0 = 0 := by induction f <;> simp_all [spread, byteOf]
omit [CharP F 2] in
theorem spread_byte (f t : ℕ) (h : t < 256) : spread z Z (f + 1) t = byteOf z t := by
  rw [spread, Nat.div_eq_of_lt h, spread_zero]; ring
omit [CharP F 2] in
theorem spread_up (f a n : ℕ) (h : a < 256) : spread z Z (f + 1) (a + 256 * n) = byteOf z a + Z * spread z Z f n := by
  rw [spread, ← byteOf_mod, show (a + 256 * n) % 256 = a by omega, show (a + 256 * n) / 256 = n by omega]
omit [CharP F 2] in
theorem spread_top (f n : ℕ) : spread z Z (f + 1) n = spread z Z f n + Z ^ f * byteOf z (n / 256 ^ f) := by
  induction f generalizing n with
  | zero => simp [spread]
  | succ f ih => rw [spread, ih, spread, Nat.div_div_eq_div_mul, ← pow_succ']; ring

def timesZ (n : ℕ) : ℕ := let t := n / 256 ^ 31 % 256
  (256 * (n % 2 ^ 248) ^^^ 256 * (256 * (256 * t))) ^^^ (256 * dbl t ^^^ dbl (dbl t))
def timesz : ℕ → ℕ → ℕ | 0, _ => 0 | f + 1, n => dbl (n % 256) + 256 * timesz f (n / 256)
def kmul : ℕ → ℕ → ℕ → ℕ | 0, _, _ => 0 | f + 1, a, c => (if c.testBit 0 then a else 0) ^^^ kmul f (dbl a) (c / 2)
def scal : ℕ → ℕ → ℕ → ℕ | 0, _, _ => 0 | f + 1, a, c => (if c.testBit 0 then a else 0) ^^^ scal f (timesz 32 a) (c / 2)
def mulN : ℕ → ℕ → ℕ → ℕ | 0, _, _ => 0 | f + 1, a, b => timesZ (mulN f a (b / 256)) ^^^ scal 8 a (b % 256)
def sqN : ℕ → ℕ → ℕ | 0, _ => 0 | f + 1, n => timesZ (timesZ (sqN f (n / 256))) ^^^ kmul 8 (n % 256) (n % 256)
def squares : ℕ → ℕ → ℕ | 0, n => n | k + 1, n => squares k (sqN 32 n)

variable {z Z} (hz : z ^ 8 = z ^ 4 + z ^ 3 + z + 1) (hZ : Z ^ 32 = Z ^ 3 + z * Z + z ^ 2)
include hz
theorem byteOf_dbl (a : ℕ) (h : a < 256) : byteOf z (dbl a) = z * byteOf z a := by
  have e : byteOf z (a * 2) = z * byteOf z a + (a.testBit 7).toNat * z ^ 8 := by
    have t : (2 : F) = 0 := CharTwo.two_eq_zero
    simp only [byteOf, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, show ∀ i, (a * 2).testBit (i + 1) = a.testBit i from fun i => by
        rw [Nat.testBit_succ, Nat.mul_div_cancel _ two_pos], show (a * 2).testBit 0 = false by simp [Nat.testBit_zero], Bool.toNat_false]
    linear_combination (-((a.testBit 7).toNat : F) * z ^ 8) * t
  rw [dbl, byteOf_xor, byteOf_mod, e]
  split_ifs with c
  · rw [Nat.testBit_lt_two_pow (by omega)]; simp [byteOf]
  · have b : a.testBit 7 = true := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) (by omega)
    have k : byteOf z 27 = z ^ 8 := by rw [hz]; simp [byteOf, Finset.sum_range_succ, Nat.testBit]; ring
    rw [b, k]; simp [add_assoc, CharTwo.add_self_eq_zero]
theorem timesz_eq (f n : ℕ) : spread z Z f (timesz f n) = z * spread z Z f n := by
  induction f generalizing n with
  | zero => simp [spread]
  | succ f ih => rw [timesz, spread_up _ _ _ _ _ (dbl_lt _), ih, byteOf_dbl hz _ (Nat.mod_lt _ (by norm_num)), byteOf_mod, spread]; ring
theorem kmul_eq (f a c : ℕ) (ha : a < 256) (hc : c < 2 ^ f) (hf : f ≤ 8) : kmul f a c < 256 ∧ byteOf z (kmul f a c) = byteOf z a * byteOf z c := by
  induction f generalizing a c with
  | zero => simp_all [kmul, byteOf]
  | succ f ih =>
    have : 2 ^ (f + 1) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) hf
    obtain ⟨h1, h2⟩ := ih (dbl a) (c / 2) (dbl_lt _) (by omega) (by omega)
    refine ⟨Nat.xor_lt_two_pow (n := 8) (by split_ifs <;> omega) h1, ?_⟩
    rw [kmul, byteOf_xor, h2, byteOf_dbl hz _ ha, byteOf_half z c (by omega)]
    cases c.testBit 0 <;> simp [byteOf] <;> ring
theorem scal_eq (f a c : ℕ) (hc : c < 2 ^ f) (hf : f ≤ 8) : spread z Z 32 (scal f a c) = spread z Z 32 a * byteOf z c := by
  induction f generalizing a c with
  | zero => simp_all [scal, byteOf, spread_zero]
  | succ f ih =>
    have : 2 ^ (f + 1) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) hf
    rw [scal, spread_xor, ih _ _ (by omega) (by omega), timesz_eq hz, byteOf_half z c (by omega)]
    cases c.testBit 0 <;> simp [spread_zero] <;> ring
include hZ
theorem timesZ_eq (n : ℕ) : spread z Z 32 (timesZ n) = Z * spread z Z 32 n := by
  have t : n / 256 ^ 31 % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have up (f m : ℕ) : spread z Z (f + 1) (256 * m) = Z * spread z Z f m := by
    simpa [byteOf] using spread_up z Z f 0 m (by norm_num)
  rw [timesZ, spread_xor, spread_xor, spread_xor, up, up, up, up, up, spread_byte _ _ _ _ t, spread_byte _ _ _ _ (dbl_lt _), spread_byte _ _ _ _ (dbl_lt _),
    byteOf_dbl hz _ (dbl_lt _), byteOf_dbl hz _ t, byteOf_mod, spread_top z Z 31 n,
    spread_congr z Z 31 (n := n) fun i hi => by rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]]
  linear_combination (-byteOf z (n / 256 ^ 31)) * hZ
theorem mulN_eq (f a b : ℕ) : spread z Z 32 (mulN f a b) = spread z Z 32 a * spread z Z f b := by
  induction f generalizing b with
  | zero => rw [mulN, spread_zero, spread, mul_zero]
  | succ f ih => rw [mulN, spread_xor, timesZ_eq hz hZ, ih, scal_eq hz 8 a (b % 256) (Nat.mod_lt _ (by norm_num)) le_rfl, byteOf_mod, spread.eq_2 z Z b f]; ring
theorem sqN_eq (f n : ℕ) : spread z Z 32 (sqN f n) = spread z Z f n ^ 2 := by
  induction f generalizing n with
  | zero => rw [sqN, spread_zero, spread]; simp
  | succ f ih =>
    have t : n % 256 < 256 := Nat.mod_lt _ (by norm_num)
    obtain ⟨h1, h2⟩ := kmul_eq hz 8 _ _ t t le_rfl
    rw [sqN, spread_xor, timesZ_eq hz hZ, timesZ_eq hz hZ, ih, spread_byte _ _ _ _ h1, h2, byteOf_mod, spread.eq_2 z Z n f, CharTwo.add_sq]; ring
theorem squares_eq (k n : ℕ) : spread z Z 32 (squares k n) = spread z Z 32 n ^ 2 ^ k := by
  induction k generalizing n with
  | zero => simp [squares]
  | succ k ih => rw [squares, ih, sqN_eq hz hZ, ← pow_mul, pow_succ']
/-- Z returns after 256 squarings, and not after 128. -/
theorem periods : Z ^ 2 ^ 256 = Z ∧ Z ^ 2 ^ 128 ≠ Z := by
  have one : spread z Z 32 256 = Z := by simpa [spread_byte, byteOf, Finset.sum_range_succ, Nat.testBit] using spread_up z Z 31 0 1 (by norm_num)
  have a : squares 256 256 = 256 := by decide +kernel
  have b : mulN 32 (squares 128 256 ^^^ 256) 34546448056886463062914850887874621369940261212434671522186743770494259749814 = 1 := by decide +kernel
  refine ⟨by rw [← one, ← squares_eq hz hZ, a], fun h => ?_⟩
  have := mulN_eq hz hZ 32 (squares 128 256 ^^^ 256) 34546448056886463062914850887874621369940261212434671522186743770494259749814
  rw [b, spread_xor, squares_eq hz hZ, one, h, CharTwo.add_self_eq_zero, zero_mul, spread_byte _ _ _ _ (by norm_num)] at this
  simp [byteOf, Finset.sum_range_succ, Nat.testBit] at this

omit hz hZ in
theorem value_xor (m n : ℕ) : valueOf z Z (m ^^^ n) = valueOf z Z m + valueOf z Z n := by
  simp only [valueOf, bit_xor, add_mul, Finset.sum_add_distrib]
/-- A finite field that these values fill has them once each. -/
theorem fills [Fintype F] (h : Set.SurjOn (valueOf z Z) (Set.Iio (2 ^ 256)) Set.univ) : Set.InjOn (valueOf z Z) (Set.Iio (2 ^ 256)) := by
  obtain ⟨d, -, hd⟩ := FiniteField.card F 2
  have im : (range (2 ^ 256)).image (valueOf z Z) = Finset.univ := Finset.eq_univ_of_forall fun x => by
    obtain ⟨n, h1, h2⟩ := h (Set.mem_univ x); exact Finset.mem_image.2 ⟨n, Finset.mem_range.2 h1, h2⟩
  have le : Fintype.card F ≤ 2 ^ 256 := by rw [← Finset.card_univ, ← im]; exact Finset.card_image_le.trans (Finset.card_range _).le
  rw [hd] at le
  have d1 : d.val ≤ 256 := (Nat.pow_le_pow_iff_right (by norm_num)).1 le
  have it (k : ℕ) : (fun x : F => x ^ 2)^[k] Z = Z ^ 2 ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, ← pow_mul, pow_succ]
  have p1 : Function.IsPeriodicPt (fun x : F => x ^ 2) d Z := by rw [Function.IsPeriodicPt, Function.IsFixedPt, it, ← hd, FiniteField.pow_card]
  have p2 : Function.IsPeriodicPt (fun x : F => x ^ 2) 256 Z := by rw [Function.IsPeriodicPt, Function.IsFixedPt, it, (periods hz hZ).1]
  have e : d.val = 256 := by
    by_contra c
    have dv : ∀ d < 256, 0 < d → Nat.gcd d 256 ∣ 128 := by decide +kernel
    have := (p1.gcd p2).trans_dvd (dv d (by omega) d.2)
    rw [Function.IsPeriodicPt, Function.IsFixedPt, it] at this
    exact (periods hz hZ).2 this
  have : ((range (2 ^ 256)).image (valueOf z Z)).card = (range (2 ^ 256)).card := by rw [im, Finset.card_univ, hd, e, Finset.card_range]
  simpa only [Finset.coe_range] using Finset.card_image_iff.1 this
/-- The values are closed under products. -/
def values : Subring F where
  carrier := valueOf z Z '' Set.Iio (2 ^ 256)
  zero_mem' := ⟨0, by simp, by simp [valueOf]⟩
  add_mem' := by rintro _ _ ⟨m, hm, rfl⟩ ⟨n, hn, rfl⟩; exact ⟨m ^^^ n, Nat.xor_lt_two_pow hm hn, value_xor m n⟩
  neg_mem' := fun h => by rwa [CharTwo.neg_eq]
  one_mem' := ⟨2 ^ 0, by simp, by rw [valueOf, Finset.sum_eq_single 0 (fun i _ h => by rw [Nat.testBit_two_pow_of_ne (Ne.symm h)]; simp) (by simp)]; simp⟩
  mul_mem' := by
    let V : AddSubmonoid F := ⟨⟨valueOf z Z '' Set.Iio (2 ^ 256), by
      rintro _ _ ⟨m, hm, rfl⟩ ⟨n, hn, rfl⟩; exact ⟨m ^^^ n, Nat.xor_lt_two_pow hm hn, value_xor m n⟩⟩, ⟨0, by simp, by simp [valueOf]⟩⟩
    have gen (c a : ℕ) (hc : c < 8) (ha : a < 32) : z ^ c * Z ^ a ∈ V := ⟨2 ^ (32 * c + a), Nat.pow_lt_pow_right (by norm_num) (by omega), by
      rw [valueOf, Finset.sum_eq_single (32 * c + a) (fun i _ h => by simp [Ne.symm h]) (fun h => absurd (Finset.mem_range.2 (by omega)) h),
        show (32 * c + a) / 32 = c by omega, show (32 * c + a) % 32 = a by omega]; simp⟩
    have lin (y : F) (h : ∀ c < 8, ∀ a < 32, y * (z ^ c * Z ^ a) ∈ V) : ∀ x ∈ V, y * x ∈ V := by
      rintro _ ⟨n, -, rfl⟩
      rw [valueOf, Finset.mul_sum]
      refine V.sum_mem fun i hi => ?_
      have := h (i / 32) (by have := Finset.mem_range.1 hi; omega) (i % 32) (by omega)
      cases n.testBit i
      · simp
      · simpa using this
    have mz : ∀ x ∈ V, z * x ∈ V := lin z fun c hc a ha => by
      by_cases q : c < 7
      · rw [← mul_assoc, ← pow_succ']; exact gen _ _ (by omega) ha
      · obtain rfl : c = 7 := by omega
        rw [show z * (z ^ 7 * Z ^ a) = z ^ 4 * Z ^ a + z ^ 3 * Z ^ a + z ^ 1 * Z ^ a + z ^ 0 * Z ^ a by linear_combination Z ^ a * hz]
        exact V.add_mem (V.add_mem (V.add_mem (gen _ _ (by omega) ha) (gen _ _ (by omega) ha)) (gen _ _ (by omega) ha)) (gen _ _ (by omega) ha)
    have mZ : ∀ x ∈ V, Z * x ∈ V := lin Z fun c hc a ha => by
      by_cases q : a < 31
      · rw [mul_left_comm, ← pow_succ']; exact gen _ _ hc (by omega)
      · obtain rfl : a = 31 := by omega
        rw [show Z * (z ^ c * Z ^ 31) = z ^ c * Z ^ 3 + z * (z ^ c * Z ^ 1) + z * (z * (z ^ c * Z ^ 0)) by linear_combination z ^ c * hZ]
        exact V.add_mem (V.add_mem (gen _ _ hc (by omega)) (mz _ (gen _ _ hc (by omega)))) (mz _ (mz _ (gen _ _ hc (by omega))))
    have pw (y : F) (h : ∀ x ∈ V, y * x ∈ V) (k : ℕ) : ∀ x ∈ V, y ^ k * x ∈ V := by
      induction k with
      | zero => simp
      | succ k ih => intro x hx; rw [pow_succ', mul_assoc]; exact h _ (ih x hx)
    intro x y hx hy
    exact lin x (fun c _ a _ => by rw [mul_comm, mul_assoc]; exact pw z mz c _ (pw Z mZ a x hx)) y hy
end

theorem map_value {F G : Type} [Field F] [Field G] (f : F →+* G) (a b : F) (n : ℕ) : f (valueOf a b n) = valueOf (f a) (f b) n := by
  simp only [valueOf, map_sum, map_mul, map_pow, map_natCast]
theorem roots : ∃ z Z : AlgebraicClosure (ZMod 2), z ^ 8 = z ^ 4 + z ^ 3 + z + 1 ∧ Z ^ 32 = Z ^ 3 + z * Z + z ^ 2 := by
  open Polynomial in
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (X ^ 8 - (X ^ 4 + X ^ 3 + X + 1) : (AlgebraicClosure (ZMod 2))[X]) (by
    rw [show degree _ = 8 by compute_degree!]; norm_num)
  open Polynomial in
  obtain ⟨Z, hZ⟩ := IsAlgClosed.exists_root (X ^ 32 - (X ^ 3 + C z * X + C (z ^ 2)) : (AlgebraicClosure (ZMod 2))[X]) (by
    rw [show degree _ = 32 by compute_degree!]; norm_num)
  exact ⟨z, Z, by simpa [sub_eq_zero] using hz, by simpa [sub_eq_zero] using hZ⟩
end Made
open Made

theorem tower : Nonempty Tower := by
  obtain ⟨z, Z, hz, hZ⟩ := Made.roots
  let R := values hz hZ
  have : Finite R := ((Set.finite_Iio _).image _).to_subtype
  let _ : Field R := (Finite.isField_of_domain R).toField
  let _ : Fintype R := .ofFinite R
  have gen (i : ℕ) (hi : i < 256) : z ^ (i / 32) * Z ^ (i % 32) ∈ R := ⟨2 ^ i, Nat.pow_lt_pow_right (by norm_num) hi, by
    rw [valueOf, Finset.sum_eq_single i (fun j _ h => by simp [Ne.symm h]) (fun h => absurd (Finset.mem_range.2 hi) h)]; simp⟩
  let a : R := ⟨z, by simpa using gen 32 (by norm_num)⟩
  let b : R := ⟨Z, by simpa using gen 1 (by norm_num)⟩
  have ha : a ^ 8 = a ^ 4 + a ^ 3 + a + 1 := Subtype.ext hz
  have hb : b ^ 32 = b ^ 3 + a * b + a ^ 2 := Subtype.ext hZ
  have co (n : ℕ) : (valueOf a b n : R).val = valueOf z Z n :=
    map_value (F := R) ⟨⟨⟨Subtype.val, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩ a b n
  have sur : Set.SurjOn (valueOf a b) (Set.Iio (2 ^ 256)) Set.univ := by
    rintro ⟨_, n, hn, rfl⟩ -; exact ⟨n, hn, Subtype.ext (co n)⟩
  have inj := fills ha hb sur
  let inv := Function.invFunOn (valueOf a b) (Set.Iio (2 ^ 256))
  have hi (x : R) : inv x < 2 ^ 256 ∧ valueOf a b (inv x) = x := Function.invFunOn_pos (sur (Set.mem_univ x))
  have back (n : ℕ) (h : n < 2 ^ 256) : inv (valueOf a b n) = n := inj (hi _).1 h (hi _).2
  refine ⟨{ E := R, z := a, Z := b, small := ha, wide := hb, basis := ⟨Set.mapsTo_univ _ _, inj, sur⟩
            bit := .mk' (fun x => (inv x : Bit)) fun x y => ?_, low := fun n => ?_ }⟩
  · rw [← (hi x).2, ← (hi y).2, ← value_xor, back _ (Nat.xor_lt_two_pow (hi x).1 (hi y).1), back _ (hi x).1, back _ (hi y).1, ← Nat.cast_add,
      ZMod.natCast_eq_natCast_iff', Nat.xor_mod_two_eq]
  · have : valueOf a b n = valueOf a b (n % 2 ^ 256) := Finset.sum_congr rfl fun i h => by
      rw [Nat.testBit_mod_two_pow, decide_eq_true (Finset.mem_range.1 h), Bool.true_and]
    show ((inv _ : ℕ) : Bit) = _
    rw [this, back _ (Nat.mod_lt _ (by positivity)), ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by norm_num))]

end Refine.Pingo.Eng
