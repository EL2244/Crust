import Refine.Pingo.Proof.Engine.Tower
/-! # Products without carries, and Karatsuba's rule -/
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
theorem digit_of (p : ℕ → ℕ) (h : ∀ u, p u < 16) (m v : ℕ) :
    (∑ u ∈ range m, p u * 16 ^ u) / 16 ^ v % 16 = if v < m then p v else 0 := by
  have key : ∀ (d : ℕ → ℕ), (∀ u, d u < 16) → ∀ m v, (∑ u ∈ range m, d u * 16 ^ u) / 16 ^ v % 16 = if v < m then d v else 0 := by
    intro d hd m v
    induction v generalizing d m with
    | zero =>
      cases m with
      | zero => simp
      | succ m =>
        rw [Finset.sum_range_succ']
        simp only [pow_succ, ← mul_assoc, ← Finset.sum_mul, pow_zero, mul_one, Nat.div_one, Nat.zero_lt_succ, if_true]
        have := hd 0
        omega
    | succ v ih =>
      cases m with
      | zero => simp
      | succ m =>
        rw [Finset.sum_range_succ', pow_succ', ← Nat.div_div_eq_div_mul]
        simp only [pow_succ, ← mul_assoc, ← Finset.sum_mul, pow_zero, mul_one, Nat.succ_lt_succ_iff]
        rw [← ih (fun u => d (u + 1)) (fun u => hd _) m]
        have := hd 0
        congr 2
        omega
  exact key _ h m v

variable (τ : Tower)
/-- A plane of 64 bits. -/
def poly (x : ℕ) : τ.E := ∑ a ∈ range 64, bitE τ x a * τ.Z ^ a
/-- Its bits at the places that are r modulo 4. -/
def cls (r x : ℕ) : τ.E := ∑ u ∈ range 16, bitE τ x (4 * u + r) * τ.Z ^ (4 * u + r)
/-- Every fourth bit of x from bit i on, among 32. -/
def part (x i : ℕ) : ℕ := ∑ s ∈ range 8, (x.testBit (4 * s + i)).toNat * 16 ^ s

theorem poly_zero : poly τ 0 = 0 := by simp [poly, bitE]
theorem cls_zero (r) : cls τ r 0 = 0 := by simp [cls, bitE]
theorem plane_nought : plane τ 0 = 0 := by simp [plane, bitE]
theorem poly_xor (x y : ℕ) : poly τ (x ^^^ y) = poly τ x + poly τ y := by simp [poly, bitE_xor, add_mul, Finset.sum_add_distrib]
theorem cls_xor (r x y : ℕ) : cls τ r (x ^^^ y) = cls τ r x + cls τ r y := by simp [cls, bitE_xor, add_mul, Finset.sum_add_distrib]
theorem bitE_high {x n i : ℕ} (h : x < 2 ^ n) (hi : n ≤ i) : bitE τ x i = 0 := by
  rw [bitE, Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) hi))]; simp
theorem sum_short {x n m : ℕ} (h : x < 2 ^ n) (hm : n ≤ m) : ∑ a ∈ range m, bitE τ x a * τ.Z ^ a = ∑ a ∈ range n, bitE τ x a * τ.Z ^ a :=
  (Finset.sum_subset (Finset.range_mono hm) fun a _ ha => by rw [bitE_high τ h (by simpa using ha), zero_mul]).symm
theorem poly_plane {x : ℕ} (h : x < 2 ^ 32) : poly τ x = plane τ x := sum_short τ h (by norm_num)
theorem poly_shift {x : ℕ} (h : x < 2 ^ 32) (k : ℕ) (hk : k ≤ 32) : poly τ (x * 2 ^ k) = τ.Z ^ k * poly τ x := by
  have e : 64 = k + (64 - k) := by omega
  rw [poly, e, Finset.sum_range_add, Finset.sum_eq_zero, zero_add, poly, sum_short τ h (show 32 ≤ 64 by norm_num),
    ← sum_short τ h (show 32 ≤ 64 - k by omega), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [bitE, bitE, Nat.testBit_mul_two_pow]; simp [pow_add]; ring
  · intro a ha
    rw [bitE, Nat.testBit_mul_two_pow]; simp [Finset.mem_range.1 ha |>.not_ge]
theorem poly_split (x : ℕ) (h : x < 2 ^ 64) : poly τ x = poly τ (x % 2 ^ 32) + τ.Z ^ 32 * poly τ (x / 2 ^ 32) := by
  rw [poly_plane τ (Nat.mod_lt _ (by norm_num)), poly_plane τ (x := x / 2 ^ 32) (by omega), poly, show 64 = 32 + 32 from rfl,
    Finset.sum_range_add, plane, plane, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun a ha => ?_
  · rw [bitE, bitE, Nat.testBit_mod_two_pow]; simp [Finset.mem_range.1 ha]
  · rw [bitE, bitE, Nat.testBit_div_two_pow, pow_add, add_comm a]; ring

open Polynomial in
/-- The product of two parts has no carry into the next place of its class. -/
theorem cls_mul (x y i j : ℕ) (hi : i < 4) (hj : j < 4) : cls τ ((i + j) % 4) (part x i * 2 ^ i * (part y j * 2 ^ j)) =
    (∑ s ∈ range 8, bitE τ x (4 * s + i) * τ.Z ^ (4 * s + i)) * ∑ s ∈ range 8, bitE τ y (4 * s + j) * τ.Z ^ (4 * s + j) := by
  let P (x i : ℕ) : ℕ[X] := ∑ s ∈ range 8, monomial s (x.testBit (4 * s + i)).toNat
  have c1 (x i s) : (P x i).coeff s ≤ 1 := by
    simp only [P, finset_sum_coeff, coeff_monomial, Finset.sum_ite_eq']; split_ifs <;> [exact Bool.toNat_le _; omega]
  have d1 (x i) : (P x i).natDegree ≤ 7 := natDegree_sum_le_of_forall_le _ _ fun s hs =>
    (natDegree_monomial_le _).trans (by have := Finset.mem_range.1 hs; omega)
  have d2 : (P x i * P y j).natDegree < 15 := natDegree_mul_le.trans_lt (by have := d1 x i; have := d1 y j; omega)
  have c2 (u) : (P x i * P y j).coeff u < 16 := by
    by_cases hu : u < 15
    · rw [coeff_mul]
      refine (Finset.sum_le_card_nsmul _ _ 1 fun p _ => mul_le_one' (c1 ..) (c1 ..)).trans_lt ?_
      simp; omega
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; norm_num
  have e1 (x i) : part x i = (P x i).eval 16 := by simp [P, part, eval_finset_sum]
  have e2 (x i) : ∑ s ∈ range 8, bitE τ x (4 * s + i) * τ.Z ^ (4 * s + i) = τ.Z ^ i * (P x i).eval₂ (Nat.castRingHom τ.E) (τ.Z ^ 4) := by
    simp only [P, eval₂_finset_sum, eval₂_monomial, Finset.mul_sum, bitE]
    exact Finset.sum_congr rfl fun s _ => by simp only [eq_natCast, ← pow_mul, pow_add]; ring
  have bit (v) : bitE τ ((P x i * P y j).eval 16) (4 * v) = if v < 15 then ((P x i * P y j).coeff v : τ.E) else 0 := by
    have := digit_of _ c2 15 v
    rw [← eval_eq_sum_range' d2] at this
    rw [bitE, Nat.toNat_testBit, pow_mul, show (2 : ℕ) ^ 4 = 16 from rfl, ← Nat.mod_mod_of_dvd _ (show 2 ∣ 16 by norm_num), this]
    split_ifs
    · exact (CharP.cast_eq_mod τ.E 2 _).symm
    · simp
  rw [e2, e2, mul_mul_mul_comm (τ.Z ^ i), ← pow_add, ← eval₂_mul, eval₂_eq_sum_range' _ d2, e1, e1, mul_mul_mul_comm, ← eval_mul, ← pow_add, cls]
  generalize P x i * P y j = C at bit
  rw [Finset.mul_sum]
  have sh (u) : bitE τ (C.eval 16 * 2 ^ (i + j)) (4 * u + (i + j) % 4) = if (i + j) / 4 ≤ u then bitE τ (C.eval 16) (4 * (u - (i + j) / 4)) else 0 := by
    rw [bitE, Nat.testBit_mul_two_pow]
    split_ifs with h
    · rw [decide_eq_true (by omega), Bool.true_and, bitE]; congr 3; omega
    · rw [decide_eq_false (by omega)]; simp
  simp only [sh, bit]
  by_cases h : i + j < 4
  · rw [Finset.sum_range_succ, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    simp only [Nat.zero_le, if_true, Nat.sub_zero, lt_irrefl, if_false, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun u hu => by rw [if_pos (Finset.mem_range.1 hu)]; simp only [eq_natCast, ← pow_mul, pow_add]; ring
  · rw [Finset.sum_range_succ', show (i + j) / 4 = 1 by omega]
    simp only [Nat.le_add_left, if_true, Nat.add_sub_cancel, Nat.one_le_iff_ne_zero, ne_eq, not_true, if_false, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [if_pos (Finset.mem_range.1 hu), show 4 * (u + 1) + (i + j) % 4 = i + j + 4 * u by omega]
    simp only [eq_natCast, ← pow_mul, pow_add]; ring

theorem four_sum {M : Type} [AddCommMonoid M] (n : ℕ) (g : ℕ → M) : ∑ a ∈ range (4 * n), g a = ∑ r ∈ range 4, ∑ u ∈ range n, g (4 * u + r) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]; simp only [Finset.sum_range_succ _ n]
theorem poly_cls (x : ℕ) : poly τ x = ∑ r ∈ range 4, cls τ r x := four_sum 16 _
/-- The sixteen products of parts, by class, give the product of the planes. -/
theorem planes_mul (x y : ℕ) : ∑ r ∈ range 4, ∑ i ∈ range 4,
    cls τ r (part x i * 2 ^ i * (part y ((r + 4 - i) % 4) * 2 ^ ((r + 4 - i) % 4))) = plane τ x * plane τ y := by
  have h (r) (hr : r ∈ range 4) (i) (hi : i ∈ range 4) := (show (i + (r + 4 - i) % 4) % 4 = r by simp at hr hi; omega) ▸
    cls_mul τ x y i ((r + 4 - i) % 4) (by simpa using hi) (by omega)
  rw [plane, plane, show 32 = 4 * 8 from rfl, four_sum, four_sum, Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl (h r hr)]
  simp only [Finset.sum_range_succ _ 3, Finset.sum_range_succ _ 2, Finset.sum_range_succ _ 1, Finset.sum_range_one]
  norm_num only
  ring
theorem part_bit (x i p : ℕ) (hi : i < 4) : (part x i * 2 ^ i).testBit p = (x.testBit p && decide (p % 4 = i ∧ p < 32)) := by
  rw [Nat.testBit_mul_two_pow]
  by_cases h : i ≤ p
  · have d := digit_of (fun s => (x.testBit (4 * s + i)).toNat) (fun s => (Bool.toNat_le _).trans_lt (by norm_num)) 8 ((p - i) / 4)
    have e : (part x i).testBit (p - i) = (part x i / 16 ^ ((p - i) / 4) % 16).testBit ((p - i) % 4) := by
      rw [show (16 : ℕ) = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow, ← pow_mul, Nat.testBit_div_two_pow, decide_eq_true (by omega), Bool.true_and]
      congr 1; omega
    rw [decide_eq_true h, Bool.true_and, e, part, d]
    by_cases c : (p - i) % 4 = 0
    · rw [c, show 4 * ((p - i) / 4) + i = p by omega]
      split_ifs with g
      · rw [decide_eq_true (by omega)]; cases x.testBit p <;> simp
      · rw [decide_eq_false (by omega)]; simp
    · rw [decide_eq_false (by omega), Bool.and_false]
      refine Nat.testBit_lt_two_pow ((?_ : _ < 2 ^ 1).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
      split_ifs <;> [exact (Bool.toNat_le _).trans_lt (by norm_num); norm_num]
  · rw [decide_eq_false h, decide_eq_false (by omega)]; simp
theorem part_lt (x i : ℕ) (hi : i < 4) : part x i * 2 ^ i < 2 ^ 32 :=
  Nat.lt_pow_two_of_testBit _ fun p hp => by rw [part_bit x i p hi, decide_eq_false (by omega)]; simp
/-- A mask with the bits of the class i. -/
def Holes (m i n : ℕ) : Prop := ∀ p < n, m.testBit p = decide (p % 4 = i)
theorem and_holes {x m i : ℕ} (hx : x < 2 ^ 32) (hi : i < 4) (h : Holes m i 32) : x &&& m = part x i * 2 ^ i :=
  Nat.eq_of_testBit_eq fun p => by
    rw [Nat.testBit_and, part_bit x i p hi]
    by_cases c : p < 32
    · rw [h p c]; simp [c]
    · rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]; simp
theorem poly_holes (x : ℕ) {m r : ℕ} (hr : r < 4) (h : Holes m r 64) : poly τ (x &&& m) = cls τ r x := by
  rw [poly_cls, Finset.sum_eq_single r]
  · refine Finset.sum_congr rfl fun u hu => ?_
    have := Finset.mem_range.1 hu
    rw [bitE, bitE, Nat.testBit_and, h _ (by omega), decide_eq_true (by omega), Bool.and_true]
  · intro s hs hne
    refine Finset.sum_eq_zero fun u hu => ?_
    have := Finset.mem_range.1 hu
    have := Finset.mem_range.1 hs
    rw [bitE, Nat.testBit_and, h _ (by omega), decide_eq_false (by omega)]; simp
  · simp [hr]
theorem or_eq_xor {x y : ℕ} (h : ∀ p, ¬ (x.testBit p = true ∧ y.testBit p = true)) : x ||| y = x ^^^ y :=
  Nat.eq_of_testBit_eq fun p => by have := h p; rw [Nat.testBit_or, Nat.testBit_xor]; revert this; cases x.testBit p <;> cases y.testBit p <;> simp
theorem holes_all : ∀ i < 4, Holes (1229782938247303441 <<< i % 2 ^ 64) i 64 ∧ Holes ((1229782938247303441 >>> 32) <<< i % 2 ^ 64) i 32 := by
  unfold Holes; decide +kernel

/-! ## Karatsuba's rule -/

def J (h : ℕ) (low high mid : τ.E) : τ.E := low + τ.z ^ h * (mid + low + high) + τ.z ^ (2 * h) * high
def K1 (p : ℕ → τ.E) (a : ℕ) : τ.E := J τ 1 (p a) (p (a + 1)) (p (a + 2))
def K2 (p : ℕ → τ.E) (a : ℕ) : τ.E := J τ 2 (K1 τ p a) (K1 τ p (a + 3)) (K1 τ p (a + 6))
/-- The element that 27 products of leaves stand for. -/
def leafSum (p : ℕ → τ.E) : τ.E := J τ 4 (K2 τ p 0) (K2 τ p 9) (K2 τ p 18)
def half (d k : ℕ) (u : ℕ → τ.E) (j : ℕ) : τ.E := if k = 0 then u j else if k = 1 then u (d + j) else u j + u (d + j)
/-- The factor of leaf l. -/
def leafOf (x : ℕ → τ.E) (l : ℕ) : τ.E := half τ 1 (l % 3) (half τ 2 (l / 3 % 3) (half τ 4 (l / 9) x)) 0
theorem J_mul (h) {a0 a1 b0 b1 a b : τ.E} (ha : a = a0 + a1) (hb : b = b0 + b1) :
    J τ h (a0 * b0) (a1 * b1) (a * b) = (a0 + τ.z ^ h * a1) * (b0 + τ.z ^ h * b1) := by
  rw [J, ha, hb, two_mul, pow_add]; linear_combination (τ.z ^ h * (a0 * b0 + a1 * b1)) * two_eq τ
theorem leafSum_mul (x y : ℕ → τ.E) : leafSum τ (fun l => leafOf τ x l * leafOf τ y l) =
    (∑ c ∈ range 8, τ.z ^ c * x c) * ∑ c ∈ range 8, τ.z ^ c * y c := by
  simp only [leafSum, K2, K1, leafOf, half]
  norm_num only [if_true, if_false]
  simp only [J_mul τ 1 rfl rfl]
  rw [J_mul τ 2 (by ring) (by ring), J_mul τ 2 (by ring) (by ring), J_mul τ 2 (by ring) (by ring), J_mul τ 4 (by ring) (by ring)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring
theorem leafSum_add (p q : ℕ → τ.E) : leafSum τ (fun l => p l + q l) = leafSum τ p + leafSum τ q := by
  simp only [leafSum, K2, K1, J]; ring
theorem leafSum_zero : leafSum τ (fun _ => 0) = 0 := by simp [leafSum, K2, K1, J]
theorem leafSum_congr {p q : ℕ → τ.E} (h : ∀ l < 27, p l = q l) : leafSum τ p = leafSum τ q := by
  simp only [leafSum, K2, K1]
  norm_num only
  simp (disch := norm_num) only [h]
theorem leafSum_sum (n : ℕ) (p : ℕ → ℕ → τ.E) : leafSum τ (fun l => ∑ i ∈ range n, p i l) = ∑ i ∈ range n, leafSum τ (p i) := by
  induction n with
  | zero => simpa using leafSum_zero τ
  | succ n ih => simp only [Finset.sum_range_succ, leafSum_add, ih]

end Refine.Pingo.Eng
