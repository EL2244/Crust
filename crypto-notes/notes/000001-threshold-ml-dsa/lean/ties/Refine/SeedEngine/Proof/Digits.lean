import Refine.SeedEngine.Statement.Arith
import Rust.Std.Spec
/-! # Facts on digits, words and bits -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Rust Finset

theorem digits_eq {R : Type} [CommRing R] (z : R) {n w : ℕ} (h : n < 2 ^ w) :
    digits z n = ∑ i ∈ range w, ((n.testBit i).toNat : R) * z ^ i := by
  have hs : n.size ≤ w := Nat.size_le.2 h
  rw [digits, sum_filter]
  rw [← sum_subset (range_subset_range.2 hs) (f := fun i => ((n.testBit i).toNat : R) * z ^ i)]
  · exact sum_congr rfl fun i _ => by cases n.testBit i <;> simp
  · intro i _ hi
    have : n < 2 ^ i := Nat.size_le.1 (by simpa using hi)
    simp [Nat.testBit_lt_two_pow this]
@[simp] theorem digits_zero {R : Type} [CommRing R] (z : R) : digits z 0 = 0 := by simp [digits]
@[simp] theorem digits_one {R : Type} [CommRing R] (z : R) : digits z 1 = 1 := by
  rw [digits_eq z (w := 1) (by norm_num)]; simp
theorem digits_xor {R : Type} [CommRing R] [CharP R 2] (z : R) (a b : ℕ) : digits z (a ^^^ b) = digits z a + digits z b := by
  have ha : a < 2 ^ (a + b) := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hb : b < 2 ^ (a + b) := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [digits_eq z ha, digits_eq z hb, digits_eq z (Nat.xor_lt_two_pow ha hb), ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> simp [CharTwo.add_self_eq_zero]
theorem digits_add {R : Type} [CommRing R] (z : R) {a k : ℕ} (h : a < 2 ^ k) (b : ℕ) :
    digits z (a + 2 ^ k * b) = digits z a + z ^ k * digits z b := by
  have hb : b < 2 ^ b := Nat.lt_two_pow_self
  have : a + 2 ^ k * b < 2 ^ (k + b) := by rw [pow_add]; nlinarith [Nat.two_pow_pos k]
  rw [digits_eq z this, digits_eq z h, digits_eq z hb, sum_range_add, mul_sum, add_comm a]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    rw [Nat.testBit_two_pow_mul_add _ h, if_pos (by simpa using hi)]
  · refine sum_congr rfl fun i _ => ?_
    rw [Nat.testBit_two_pow_mul_add _ h, if_neg (by omega), Nat.add_sub_cancel_left, pow_add]; ring
theorem digits_shift {R : Type} [CommRing R] (z : R) (a k : ℕ) : digits z (a * 2 ^ k) = digits z a * z ^ k := by
  have := digits_add z (Nat.two_pow_pos k) a
  rw [zero_add, digits_zero, zero_add] at this
  rw [mul_comm a, this, mul_comm]
theorem digits_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (z : R) (n : ℕ) : φ (digits z n) = digits (φ z) n := by
  simp [digits, map_sum]
instance nontrivialK : Nontrivial K := by
  refine AdjoinRoot.nontrivial _ ?_
  have : (Polynomial.X ^ 256 + Polynomial.X ^ 10 + Polynomial.X ^ 5 + Polynomial.X ^ 2 + 1 : Polynomial (ZMod 2)).degree = 256 := by
    compute_degree!
  rw [this]; decide
instance charK : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
@[simp] theorem wide_nil : wide [] = 0 := rfl
theorem wide_cons (x : U64) (l : List U64) : wide (x :: l) = x.val + 2 ^ 64 * wide l := by
  simp [wide, nats, Nat.ofDigits_cons]
theorem wide_lt (l : List U64) : wide l < 2 ^ (64 * l.length) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have : x.val < 2 ^ 64 := x.hBounds
    rw [wide_cons, List.length_cons, mul_add, pow_add, mul_one]; nlinarith
theorem wide_inj {a b : List U64} (h : a.length = b.length) (e : wide a = wide b) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      have hx : x.val < 2 ^ 64 := x.hBounds
      have hy : y.val < 2 ^ 64 := y.hBounds
      rw [wide_cons, wide_cons] at e
      have e1 : x.val = y.val := by omega
      have e2 : wide a = wide b := by omega
      rw [UScalar.eq_of_val_eq e1, ih (by simpa using h) e2]
theorem bit_eq (l : List U64) (i : ℕ) : bit l i = (l[i / 64]!).val.testBit (i % 64) := by
  induction l generalizing i with
  | nil => simp [bit]
  | cons x l ih =>
    have hx : x.val < 2 ^ 64 := x.hBounds
    rw [bit, wide_cons, add_comm, Nat.testBit_two_pow_mul_add _ hx]
    split
    · rename_i h; rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; simp
    · rename_i h
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 64 := ⟨i - 64, by omega⟩
      rw [Nat.add_sub_cancel, Nat.add_div_right _ (by norm_num), Nat.add_mod_right]
      simpa [bit] using ih j
theorem ext_bits {a b : List U64} (h : a.length = b.length) (e : ∀ i < 64 * a.length, bit a i = bit b i) : a = b := by
  refine wide_inj h (Nat.eq_of_testBit_eq fun i => ?_)
  by_cases hi : i < 64 * a.length
  · exact e i hi
  · have p : 2 ^ (64 * a.length) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow ((wide_lt a).trans_le p), Nat.testBit_lt_two_pow ((wide_lt b).trans_le (h ▸ p))]
theorem wide_xor {a b : List U64} (h : a.length = b.length) : wide (List.zipWith (· ^^^ ·) a b) = wide a ^^^ wide b := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_xor]
  show bit _ i = (bit a i ^^ bit b i)
  rw [bit_eq, bit_eq, bit_eq]
  by_cases hi : i / 64 < a.length
  · rw [getElem!_pos _ _ (by simp; omega), getElem!_pos a _ hi, getElem!_pos b _ (h ▸ hi), List.getElem_zipWith, ← Nat.testBit_xor]
    simp
  · rw [getElem!_neg _ _ (by simp; omega), getElem!_neg a _ hi, getElem!_neg b _ (h ▸ hi)]
    simp
theorem mem_members {U j : ℕ} : j ∈ members U ↔ j < 32 ∧ U.testBit j := by simp [members]
end Refine.SeedEngine.Proof
