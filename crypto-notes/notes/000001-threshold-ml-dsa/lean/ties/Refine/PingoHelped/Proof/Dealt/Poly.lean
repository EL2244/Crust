import Refine.PingoHelped.Statement.DealtFields
import Refine.Pingo.Proof.Engine.Poly
import Refine.Pingo.Proof.Engine.Bits
/-! # Words as polynomials over two elements, and products without carries -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open dealt
open Finset (range)
open Refine.Pingo.Eng (digit_of four_sum Holes or_eq_xor)

namespace Gf
section
variable {R : Type} [CommRing R] (h2 : (2 : R) = 0) (Z : R)

def bit (R : Type) [CommRing R] (x i : ℕ) : R := (x.testBit i).toNat
/-- The first n bits of x as coefficients. -/
def pw (n x : ℕ) : R := ∑ a ∈ range n, bit R x a * Z ^ a
def cls (r x : ℕ) : R := ∑ u ∈ range 32, bit R x (4 * u + r) * Z ^ (4 * u + r)
/-- Every fourth bit of x from bit i on, among 52. -/
def part (x i : ℕ) : ℕ := ∑ s ∈ range 13, (x.testBit (4 * s + i)).toNat * 16 ^ s

theorem pw_zero (n) : pw Z n 0 = 0 := by simp [pw, bit]
theorem cls_zero (r) : cls Z r 0 = 0 := by simp [cls, bit]
theorem bit_high {x n i : ℕ} (h : x < 2 ^ n) (hi : n ≤ i) : bit R x i = 0 := by
  rw [bit, Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) hi))]; simp
theorem pw_short {x n m : ℕ} (h : x < 2 ^ n) (hm : n ≤ m) : pw Z m x = pw Z n x :=
  (Finset.sum_subset (Finset.range_mono hm) fun a _ ha => by rw [bit_high h (by simpa using ha), zero_mul]).symm
theorem pw_congr {x y n : ℕ} (h : ∀ i < n, x.testBit i = y.testBit i) : pw Z n x = pw Z n y :=
  Finset.sum_congr rfl fun a ha => by rw [bit, bit, h a (Finset.mem_range.1 ha)]
theorem pw_filter (n x : ℕ) : ∑ c ∈ range n with x.testBit c, Z ^ c = pw Z n x := by
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun c _ => by unfold bit; cases x.testBit c <;> simp
theorem pw_shift {x n : ℕ} (h : x < 2 ^ n) (k m : ℕ) (hk : n + k ≤ m) : pw Z m (x * 2 ^ k) = Z ^ k * pw Z m x := by
  have e : m = k + (m - k) := by omega
  rw [pw_short Z h (show n ≤ m by omega), ← pw_short Z h (show n ≤ m - k by omega), pw, e, Finset.sum_range_add, Finset.sum_eq_zero, zero_add,
    Nat.add_sub_cancel_left, pw, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [bit, bit, Nat.testBit_mul_two_pow]; simp [pow_add]; ring
  · intro a ha
    rw [bit, Nat.testBit_mul_two_pow]; simp [Finset.mem_range.1 ha |>.not_ge]
theorem pw_split (x k : ℕ) {m : ℕ} (h : x < 2 ^ m) (hk : k ≤ m) : pw Z m x = pw Z m (x % 2 ^ k) + Z ^ k * pw Z m (x / 2 ^ k) := by
  have d : x / 2 ^ k < 2 ^ (m - k) := by rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hk]; exact h
  rw [pw_short Z (Nat.mod_lt _ (by positivity)) hk, pw_short Z d (Nat.sub_le _ _), pw]
  conv_lhs => rw [show m = k + (m - k) by omega]
  rw [Finset.sum_range_add, pw, pw, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun a ha => ?_
  · rw [bit, bit, Nat.testBit_mod_two_pow]; simp [Finset.mem_range.1 ha]
  · rw [bit, bit, Nat.testBit_div_two_pow, pow_add, add_comm a]; ring
include h2
theorem bit_xor (x y i : ℕ) : bit R (x ^^^ y) i = bit R x i + bit R y i := by
  unfold bit; rw [Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> simp
  rw [one_add_one_eq_two, h2]
theorem pw_xor (n x y : ℕ) : pw Z n (x ^^^ y) = pw Z n x + pw Z n y := by simp [pw, bit_xor h2, add_mul, Finset.sum_add_distrib]
theorem cls_xor (r x y : ℕ) : cls Z r (x ^^^ y) = cls Z r x + cls Z r y := by simp [cls, bit_xor h2, add_mul, Finset.sum_add_distrib]
theorem cast_mod (n : ℕ) : ((n % 2 : ℕ) : R) = n := by
  conv_rhs => rw [← Nat.div_add_mod n 2]
  push_cast; rw [h2]; simp

open Polynomial in
/-- The product of two parts has no carry into the next place of its class. -/
theorem cls_mul (x y i j : ℕ) (hi : i < 4) (hj : j < 4) : cls Z ((i + j) % 4) (part x i * 2 ^ i * (part y j * 2 ^ j)) =
    (∑ s ∈ range 13, bit R x (4 * s + i) * Z ^ (4 * s + i)) * ∑ s ∈ range 13, bit R y (4 * s + j) * Z ^ (4 * s + j) := by
  let P (x i : ℕ) : ℕ[X] := ∑ s ∈ range 13, monomial s (x.testBit (4 * s + i)).toNat
  have c1 (x i s) : (P x i).coeff s ≤ 1 := by
    simp only [P, finset_sum_coeff, coeff_monomial, Finset.sum_ite_eq']; split_ifs <;> [exact Bool.toNat_le _; omega]
  have d1 (x i) : (P x i).natDegree ≤ 12 := natDegree_sum_le_of_forall_le _ _ fun s hs =>
    (natDegree_monomial_le _).trans (by have := Finset.mem_range.1 hs; omega)
  have d2 : (P x i * P y j).natDegree < 31 := natDegree_mul_le.trans_lt (by have := d1 x i; have := d1 y j; omega)
  have c2 (u) : (P x i * P y j).coeff u < 16 := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (P x i).coeff a * (P y j).coeff b)]
    have : ∑ a ∈ range u.succ, (P x i).coeff a * (P y j).coeff (u - a) ≤ ∑ a ∈ range u.succ, if a < 13 then 1 else 0 :=
      Finset.sum_le_sum fun a _ => by
        split_ifs with g
        · exact mul_le_one' (c1 ..) (c1 ..)
        · rw [coeff_eq_zero_of_natDegree_lt (by have := d1 x i; omega), zero_mul]
    refine this.trans_lt ?_
    rw [Finset.sum_boole, Nat.cast_id]
    exact (Finset.card_le_card (t := range 13) fun a ha => by simpa using (Finset.mem_filter.1 ha).2).trans_lt (by simp)
  have e1 (x i) : part x i = (P x i).eval 16 := by simp [P, part, eval_finset_sum]
  have e2 (x i) : ∑ s ∈ range 13, bit R x (4 * s + i) * Z ^ (4 * s + i) = Z ^ i * (P x i).eval₂ (Nat.castRingHom R) (Z ^ 4) := by
    simp only [P, eval₂_finset_sum, eval₂_monomial, Finset.mul_sum, bit]
    exact Finset.sum_congr rfl fun s _ => by simp only [eq_natCast, ← pow_mul, pow_add]; ring
  have bt (v) : bit R ((P x i * P y j).eval 16) (4 * v) = if v < 31 then ((P x i * P y j).coeff v : R) else 0 := by
    have := digit_of _ c2 31 v
    rw [← eval_eq_sum_range' d2] at this
    rw [bit, Nat.toNat_testBit, pow_mul, show (2 : ℕ) ^ 4 = 16 from rfl, ← Nat.mod_mod_of_dvd _ (show 2 ∣ 16 by norm_num), this]
    split_ifs
    · exact cast_mod h2 _
    · simp
  rw [e2, e2, mul_mul_mul_comm (Z ^ i), ← pow_add, ← eval₂_mul, eval₂_eq_sum_range' _ d2, e1, e1, mul_mul_mul_comm, ← eval_mul, ← pow_add, cls]
  generalize P x i * P y j = C at bt
  rw [Finset.mul_sum]
  have sh (u) : bit R (C.eval 16 * 2 ^ (i + j)) (4 * u + (i + j) % 4) = if (i + j) / 4 ≤ u then bit R (C.eval 16) (4 * (u - (i + j) / 4)) else 0 := by
    rw [bit, Nat.testBit_mul_two_pow]
    split_ifs with h
    · rw [decide_eq_true (by omega), Bool.true_and, bit]; congr 3; omega
    · rw [decide_eq_false (by omega)]; simp
  simp only [sh, bt]
  by_cases h : i + j < 4
  · rw [Finset.sum_range_succ, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    simp only [Nat.zero_le, if_true, Nat.sub_zero, lt_irrefl, if_false, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun u hu => by rw [if_pos (Finset.mem_range.1 hu)]; simp only [eq_natCast, ← pow_mul, pow_add]; ring
  · rw [Finset.sum_range_succ', show (i + j) / 4 = 1 by omega]
    simp only [Nat.le_add_left, if_true, Nat.add_sub_cancel, Nat.one_le_iff_ne_zero, ne_eq, not_true, if_false, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [if_pos (Finset.mem_range.1 hu), show 4 * (u + 1) + (i + j) % 4 = i + j + 4 * u by omega]
    simp only [eq_natCast, ← pow_mul, pow_add]; ring
/-- The sixteen products of parts, by class, give the product of the words. -/
theorem parts_mul (x y : ℕ) : ∑ r ∈ range 4, ∑ i ∈ range 4,
    cls Z r (part x i * 2 ^ i * (part y ((r + 4 - i) % 4) * 2 ^ ((r + 4 - i) % 4))) = pw Z 52 x * pw Z 52 y := by
  have h (r) (hr : r ∈ range 4) (i) (hi : i ∈ range 4) := (show (i + (r + 4 - i) % 4) % 4 = r by simp at hr hi; omega) ▸
    cls_mul h2 Z x y i ((r + 4 - i) % 4) (by simpa using hi) (by omega)
  rw [pw, pw, show 52 = 4 * 13 from rfl, four_sum, four_sum, Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl (h r hr)]
  simp only [Finset.sum_range_succ _ 3, Finset.sum_range_succ _ 2, Finset.sum_range_succ _ 1, Finset.sum_range_one]
  norm_num only
  ring
omit h2
theorem pw_cls (x : ℕ) : pw Z 128 x = ∑ r ∈ range 4, cls Z r x := four_sum 32 _
theorem part_bit (x i p : ℕ) (hi : i < 4) : (part x i * 2 ^ i).testBit p = (x.testBit p && decide (p % 4 = i ∧ p < 52)) := by
  rw [Nat.testBit_mul_two_pow]
  by_cases h : i ≤ p
  · have d := digit_of (fun s => (x.testBit (4 * s + i)).toNat) (fun s => (Bool.toNat_le _).trans_lt (by norm_num)) 13 ((p - i) / 4)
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
theorem and_holes {x m i : ℕ} (hx : x < 2 ^ 51) (hi : i < 4) (h : Holes m i 64) : x &&& m = part x i * 2 ^ i :=
  Nat.eq_of_testBit_eq fun p => by
    rw [Nat.testBit_and, part_bit x i p hi]
    by_cases c : p < 52
    · rw [h p (by omega)]; simp [c]
    · rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]; simp
theorem pw_holes (x : ℕ) {m r : ℕ} (hr : r < 4) (h : Holes m r 128) : pw Z 128 (x &&& m) = cls Z r x := by
  rw [pw_cls, Finset.sum_eq_single r]
  · refine Finset.sum_congr rfl fun u hu => ?_
    have := Finset.mem_range.1 hu
    rw [bit, bit, Nat.testBit_and, h _ (by omega), decide_eq_true (by omega), Bool.and_true]
  · intro s hs hne
    refine Finset.sum_eq_zero fun u hu => ?_
    have := Finset.mem_range.1 hu
    have := Finset.mem_range.1 hs
    rw [bit, Nat.testBit_and, h _ (by omega), decide_eq_false (by omega)]; simp
  · simp [hr]
theorem holes_wide : ∀ i < 4, Holes ((1229782938247303441 <<< 64 % 2 ^ 128 ||| 1229782938247303441) <<< i % 2 ^ 128) i 128 := by
  unfold Holes; decide +kernel
end

/-! ## The fields B and L -/
open Polynomial AdjoinRoot

abbrev yB : B := root _
abbrev y : L := of _ yB
abbrev Z : L := root _
theorem twoB : (2 : B) = 0 := by
  have := congrArg (algebraMap (ZMod 2) B) (show (2 : ZMod 2) = 0 from rfl)
  rwa [map_ofNat, map_zero] at this
theorem twoL : (2 : L) = 0 := by
  have := congrArg (of (X ^ 51 + X ^ 6 + X ^ 3 + X + 1 : B[X])) twoB
  rwa [map_ofNat, map_zero] at this
theorem relB : yB ^ 5 + yB ^ 2 + 1 = 0 := by
  have := eval₂_root (X ^ 5 + X ^ 2 + 1 : (ZMod 2)[X])
  rwa [eval₂_add, eval₂_add, eval₂_X_pow, eval₂_X_pow, eval₂_one] at this
theorem rely : y ^ 5 + y ^ 2 + 1 = 0 := by simpa using congrArg (of (X ^ 51 + X ^ 6 + X ^ 3 + X + 1 : B[X])) relB
theorem relZ : Z ^ 51 + Z ^ 6 + Z ^ 3 + Z + 1 = 0 := by
  have := eval₂_root (X ^ 51 + X ^ 6 + X ^ 3 + X + 1 : B[X])
  rwa [eval₂_add, eval₂_add, eval₂_add, eval₂_add, eval₂_X_pow, eval₂_X_pow, eval₂_X_pow, eval₂_X, eval₂_one] at this
theorem ofB_eq (n : ℕ) : ofB n = pw yB 5 n := pw_filter _ _ _
theorem ofB_xor (a b : ℕ) : ofB (a ^^^ b) = ofB a + ofB b := by simp only [ofB_eq, pw_xor twoB]
theorem of_ofB (n : ℕ) : (of _ (ofB n) : L) = pw y 5 n := by simp [ofB_eq, pw, bit]
/-- Five words, one for each power of y. -/
def lanes (w : ℕ → ℕ) : L := ∑ c ∈ range 5, y ^ c * pw Z 128 (w c)
theorem ofL_bits (n : ℕ) : ofL n = ∑ c ∈ range 5, ∑ z ∈ range 51, bit L n (51 * c + z) * y ^ c * Z ^ z := by
  rw [ofL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_filter, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => by unfold bit; cases n.testBit (51 * c + z) <;> simp
theorem ofL_lanes {n : ℕ} {w : ℕ → ℕ} (hw : ∀ c < 5, w c < 2 ^ 51) (h : ∀ c < 5, ∀ z < 51, (w c).testBit z = n.testBit (51 * c + z)) :
    ofL n = lanes w := by
  rw [ofL_bits, lanes]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc := Finset.mem_range.1 hc
  rw [pw_short Z (hw c hc) (by norm_num), pw, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z hz => by rw [bit, bit, h c hc z (Finset.mem_range.1 hz)]; ring
theorem ofL_xor (a b : ℕ) : ofL (a ^^^ b) = ofL a + ofL b := by simp only [ofL_bits, bit_xor twoL, add_mul, Finset.sum_add_distrib]

/-- Powers of a root below the degree are independent, and they span. -/
theorem root_free {R : Type} [CommRing R] {g : R[X]} (hg : g.Monic) {d : ℕ} (hd : g.natDegree = d) (a : ℕ → R)
    (h : ∑ i ∈ range d, of g (a i) * root g ^ i = 0) (i : ℕ) (hi : i < d) : a i = 0 := by
  have e : mk g (∑ i ∈ range d, C (a i) * X ^ i) = 0 := by rw [← h]; simp
  have z : ∑ i ∈ range d, C (a i) * X ^ i = (0 : R[X]) := by
    by_contra ne
    refine hg.not_dvd_of_natDegree_lt ne ?_ (mk_eq_zero.1 e)
    refine (natDegree_sum_le_of_forall_le _ _ (n := d - 1) fun j hj => ?_).trans_lt (by omega)
    exact (natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.1 hj; omega)
  have := congrArg (coeff · i) z
  simpa [coeff_X_pow, hi] using this
theorem root_spans {R : Type} [CommRing R] [Nontrivial R] {g : R[X]} (hg : g.Monic) {d : ℕ} (hd : g.natDegree = d) (h0 : 0 < d) (x : AdjoinRoot g) :
    ∃ a : ℕ → R, x = ∑ i ∈ range d, of g (a i) * root g ^ i := by
  obtain ⟨q, rfl⟩ := mk_surjective x
  refine ⟨(q %ₘ g).coeff, ?_⟩
  have l : (q %ₘ g).natDegree < d := hd ▸ natDegree_modByMonic_lt q hg fun e => by rw [e] at hd; simp at hd; omega
  rw [show mk g q = mk g (q %ₘ g) by rw [mk_eq_mk]; exact ⟨q /ₘ g, by linear_combination -modByMonic_add_div q g⟩]
  conv_lhs => rw [as_sum_range_C_mul_X_pow' _ l]
  simp
theorem monicB : (X ^ 5 + X ^ 2 + 1 : (ZMod 2)[X]).Monic ∧ (X ^ 5 + X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 5 := ⟨by monicity!, by compute_degree!⟩
instance : Nontrivial B := AdjoinRoot.nontrivial _ (by rw [degree_eq_natDegree monicB.1.ne_zero, monicB.2]; decide)
theorem monicL : (X ^ 51 + X ^ 6 + X ^ 3 + X + 1 : B[X]).Monic ∧ (X ^ 51 + X ^ 6 + X ^ 3 + X + 1 : B[X]).natDegree = 51 :=
  ⟨by monicity!, by compute_degree!⟩
theorem small_sum (f : ℕ → Bool) : (∑ c ∈ range 5 with f c, yB ^ c) = ∑ c ∈ range 5, of _ ((f c).toNat : ZMod 2) * yB ^ c := by
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun c _ => by cases f c <;> simp
theorem ofL_inj {a b : ℕ} (ha : a < 2 ^ 255) (hb : b < 2 ^ 255) (h : ofL a = ofL b) : a = b := by
  have z : ofL (a ^^^ b) = 0 := by rw [ofL_xor, h, ← two_mul, twoL, zero_mul]
  refine Nat.eq_of_xor_eq_zero (Nat.eq_of_testBit_eq fun i => ?_)
  by_cases hi : i < 255
  · have h1 := root_free monicL.1 monicL.2 _ z (i % 51) (by omega)
    rw [small_sum] at h1
    have h2 := root_free monicB.1 monicB.2 _ h1 (i / 51) (by omega)
    rw [Nat.div_add_mod] at h2
    revert h2
    cases (a ^^^ b).testBit i <;> simp
  · rw [Nat.testBit_lt_two_pow ((Nat.xor_lt_two_pow ha hb).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))), Nat.zero_testBit]
theorem bits_exist (k : ℕ) (f : ℕ → Bool) : ∃ n < 2 ^ k, ∀ i < k, n.testBit i = f i :=
  ⟨Nat.ofBits fun i : Fin k => f i, Nat.ofBits_lt_two_pow _, fun i hi => Nat.testBit_ofBits_lt _ i hi⟩
theorem small_bits (x : B) : ∃ f : ℕ → Bool, x = ∑ c ∈ range 5 with f c, yB ^ c := by
  obtain ⟨a, rfl⟩ := root_spans monicB.1 monicB.2 (by norm_num) x
  refine ⟨fun c => decide (a c = 1), ?_⟩
  rw [small_sum]
  exact Finset.sum_congr rfl fun c _ => by generalize a c = v; revert v; intro v; fin_cases v <;> simp <;> rfl
theorem ofB_onto (x : B) : ∃ n < 32, ofB n = x := by
  obtain ⟨f, rfl⟩ := small_bits x
  obtain ⟨n, hn, h⟩ := bits_exist 5 f
  exact ⟨n, hn, Finset.sum_congr (Finset.filter_congr fun c hc => by rw [h c (Finset.mem_range.1 hc)]) fun _ _ => rfl⟩
theorem ofL_onto (x : L) : ∃ n < 2 ^ 255, ofL n = x := by
  obtain ⟨a, ha⟩ := root_spans monicL.1 monicL.2 (by norm_num) x
  rw [ha]
  choose f hf using fun z => small_bits (a z)
  obtain ⟨n, hn, h⟩ := bits_exist 255 fun i => f (i % 51) (i / 51)
  refine Exists.intro n (And.intro (by exact hn) ?_)
  rw [ofL]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hz := Finset.mem_range.1 hz
  rw [hf z]
  refine congrArg (fun v : B => (of _ v : L) * Z ^ z) ?_
  exact Finset.sum_congr (Finset.filter_congr fun c hc => by
    have := Finset.mem_range.1 hc
    rw [h _ (by omega), show (51 * c + z) % 51 = z by omega, show (51 * c + z) / 51 = c by omega]) fun _ _ => rfl
theorem putL_ofL {n : ℕ} (h : n < 2 ^ 255) : putL (ofL n) = le 32 n := by
  have := epsilon_spec (p := fun m => m < 2 ^ 255 ∧ ofL m = ofL n) ⟨n, h, rfl⟩
  rw [putL, ofL_inj this.1 h this.2]
theorem putL_length (x : L) : (putL x).length = 32 := le_length ..

end Gf
end Refine.PingoHelped.Dealt
