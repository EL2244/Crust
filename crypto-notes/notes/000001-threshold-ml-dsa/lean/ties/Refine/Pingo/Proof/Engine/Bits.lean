import Refine.Pingo.Proof.Engine.Defs
import Refine.Pingo.Proof.Wire.Bits
/-! # Strings of bytes as strings of bits -/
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

theorem testBit_number (b : Bytes) (i : ℕ) : (number b).testBit i = (b.getD (i / 8) 0).val.testBit (i % 8) := by
  induction b generalizing i with
  | nil => simp [number]
  | cons x b ih =>
    have e : number (x :: b) = 2 ^ 8 * number b + x.val := by simp [number, Nat.ofDigits_cons]; ring
    rw [e, Nat.testBit_two_pow_mul_add _ (by have := x.2; omega)]
    split
    · rw [Nat.div_eq_of_lt ‹_›, Nat.mod_eq_of_lt ‹_›]; rfl
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 8 := ⟨i - 8, by omega⟩
      rw [Nat.add_sub_cancel, ih, Nat.add_div_right _ (by norm_num), Nat.add_mod_right]; rfl
theorem bytes_ext {a b : Bytes} (hl : a.length = b.length) (h : ∀ i < 8 * a.length, (number a).testBit i = (number b).testBit i) : a = b := by
  refine List.ext_getElem hl fun k h1 h2 => Fin.ext (Nat.eq_of_testBit_eq fun j => ?_)
  by_cases hj : j < 8
  · have := h (8 * k + j) (by omega)
    rw [testBit_number, testBit_number, show (8 * k + j) / 8 = k by omega, show (8 * k + j) % 8 = j by omega,
      List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
    exact this
  · have p : 2 ^ 8 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (a[k].2.trans_le p), Nat.testBit_lt_two_pow (b[k].2.trans_le p)]
theorem testBit_le (m N i : ℕ) (h : i < 8 * m) : (number (le m N)).testBit i = N.testBit i := by
  rw [testBit_number, List.getD_eq_getElem _ _ (by simp; omega)]
  simp only [le, List.getElem_map, List.getElem_range, Fin.ofNat, pow256]
  rw [show (256 : ℕ) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp [show i % 8 < 8 by omega, show i % 8 + 8 * (i / 8) = i by omega]
theorem testBit_sum (x : ℕ → ℕ) (hx : ∀ i, x i < 2) (w i : ℕ) : (∑ k ∈ range w, x k * 2 ^ k).testBit i = (decide (i < w) && decide (x i = 1)) := by
  induction w with
  | zero => simp
  | succ w ih =>
    have lt : ∀ w, ∑ k ∈ range w, x k * 2 ^ k < 2 ^ w := fun w => by
      induction w with
      | zero => simp
      | succ w ih => rw [Finset.sum_range_succ, pow_succ]; have := hx w; nlinarith [Nat.two_pow_pos w]
    rw [Finset.sum_range_succ, add_comm, mul_comm, Nat.testBit_two_pow_mul_add _ (lt w)]
    split
    · rw [ih]; simp [show i < w + 1 by omega, *]
    · rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt ‹_›) with rfl | l
      · have := hx w
        rcases (show x w = 0 ∨ x w = 1 by omega) with e | e <;> simp [e]
      · rw [Nat.testBit_lt_two_pow ((hx w).trans_le (by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ (i - w) := Nat.pow_le_pow_right (by norm_num) (by omega)))]
        simp; omega
theorem testBit_putBits (w : ℕ) (x : List ℕ) (hx : ∀ v ∈ x, v < 2) (i : ℕ) (h : i < 8 * ((w + 7) / 8)) :
    (number (putBits (.replicate w 1) x)).testBit i = (decide (i < w) && decide (x[i]! = 1)) := by
  have : ∀ k : ℕ, x[k]! < 2 := fun k => by
    by_cases hk : k < x.length
    · rw [getElem!_pos x k hk]; exact hx _ (List.getElem_mem hk)
    · rw [getElem!_neg x k hk]; decide
  rw [putBits, List.sum_replicate, smul_eq_mul, mul_one, testBit_le _ _ _ h, List.length_replicate,
    Finset.sum_congr rfl (g := fun k => x[k]! * 2 ^ k) fun k hk => by
      rw [List.take_replicate, List.sum_replicate, min_eq_left (Finset.mem_range.1 hk).le, smul_eq_mul, mul_one]]
  exact testBit_sum _ this w i
theorem testBit_xor {a b : Bytes} (h : a.length = b.length) (i : ℕ) :
    (number (List.zipWith (· ^^^ ·) a b)).testBit i = ((number a).testBit i ^^ (number b).testBit i) := by
  simp only [testBit_number]
  by_cases hi : i / 8 < a.length
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (h ▸ hi), List.getElem_zipWith,
      ← Nat.testBit_xor]
    congr 1
    exact Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) (a[i / 8]).2 (b[i / 8]'(h ▸ hi)).2)
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]; simp

end Refine.Pingo.Eng
