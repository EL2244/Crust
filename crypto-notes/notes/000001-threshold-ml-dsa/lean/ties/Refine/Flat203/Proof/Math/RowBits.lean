import Aeneas
import Refine.Flat203.Proof.Math.Listed
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Bitwise
/-! # Fields packed into words -/
namespace Refine.Flat203.RowBits
open Aeneas.Std Finset

/-- Bit b of word j is P at 64 j + b. -/
def Bits (w : List U64) (P : ℕ → Bool) : Prop := ∀ j < w.length, ∀ b < 64, w[j]!.val.testBit b = P (64 * j + b)

theorem Bits.congr {w P Q} (h : Bits w P) (e : ∀ k < 64 * w.length, P k = Q k) : Bits w Q :=
  fun j hj b hb => (h j hj b hb).trans (e _ (by omega))

theorem Bits.zero (n : ℕ) : Bits (List.replicate n 0#u64) fun _ => false := fun j hj b _ => by
  rw [getElem!_pos _ j hj, List.getElem_replicate]; exact Nat.zero_testBit b

/-- The field v, shifted to bit a, is or-ed into two words. -/
theorem Bits.put {w P} (h : Bits w P) (a v : ℕ) (hv : v < 2 ^ 64) (hl : a / 64 + 1 < w.length) (x y : U64)
    (hx : x.val = w[a / 64]!.val ||| v <<< (a % 64) % 2 ^ 64) (hy : y.val = w[a / 64 + 1]!.val ||| (v <<< (a % 64)) >>> 64) :
    Bits ((w.set (a / 64) x).set (a / 64 + 1) y) fun k => P k || (decide (a ≤ k) && v.testBit (k - a)) := by
  intro j hj b hb
  simp only [List.length_set] at hj
  have high (i : ℕ) (hi : 64 ≤ i) : v.testBit i = false :=
    Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right (by omega) hi))
  rw [getElem!_pos _ j (by simpa using hj), List.getElem_set, List.getElem_set]
  split_ifs with c d
  · subst c
    rw [hy, Nat.testBit_or, h _ hl b hb, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    congr 2
    · exact decide_eq_decide.2 (by omega)
    · congr 1; omega
  · subst d
    rw [hx, Nat.testBit_or, h _ hj b hb, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, decide_eq_true hb, Bool.true_and]
    congr 2
    · exact decide_eq_decide.2 (by omega)
    · congr 1; omega
  · rw [← getElem!_pos w j hj, h j hj b hb]
    by_cases e : a ≤ 64 * j + b
    · simp [high (64 * j + b - a) (by omega)]
    · simp [e]

/-- The shifted field fits in 128 bits, and its upper part in 64. -/
theorem shift_lt {v s : ℕ} (hv : v < 2 ^ 64) (hs : s < 64) : v <<< s < 2 ^ 128 ∧ (v <<< s) >>> 64 < 2 ^ 64 := by
  have : v <<< s < 2 ^ 128 := by
    rw [Nat.shiftLeft_eq]
    calc v * 2 ^ s < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hv (Nat.pow_lt_pow_right (by omega) hs)
      _ = 2 ^ 128 := by norm_num
  exact ⟨this, by rw [Nat.shiftRight_eq_div_pow]; omega⟩

theorem sum_bits (Q : ℕ → Bool) : ∀ n, (∑ b ∈ range n, if Q b then 2 ^ b else 0) < 2 ^ n ∧
    ∀ i, (∑ b ∈ range n, if Q b then 2 ^ b else 0).testBit i = (decide (i < n) && Q i)
  | 0 => by simp
  | n + 1 => by
    obtain ⟨h1, h2⟩ := sum_bits Q n
    rw [sum_range_succ]
    refine ⟨by split <;> omega, fun i => ?_⟩
    cases e : Q n
    · rw [if_neg (by simp), Nat.add_zero, h2]
      by_cases c : i = n
      · simp [c, e]
      · congr 1; exact decide_eq_decide.2 (by omega)
    · rw [if_pos rfl, Nat.add_comm]
      rcases lt_trichotomy i n with c | rfl | c
      · rw [Nat.testBit_two_pow_add_gt c, h2]; congr 1; exact decide_eq_decide.2 (by omega)
      · rw [Nat.testBit_two_pow_add_eq, h2]; simp [e]
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show _ < 2 ^ (n + 1) by omega) (Nat.pow_le_pow_right (by omega) c))]
        simp; omega

/-- A word is the sum of its bits. -/
theorem Bits.word {w P} (h : Bits w P) {j : ℕ} (hj : j < w.length) :
    w[j]!.val = ∑ b ∈ range 64, if P (64 * j + b) then 2 ^ b else 0 := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [(sum_bits (fun b => P (64 * j + b)) 64).2]
  by_cases c : i < 64
  · simp only [c, decide_true, Bool.true_and]; exact h j hj i c
  · have : w[j]!.val < 2 ^ 64 := w[j]!.hBounds
    rw [Nat.testBit_lt_two_pow (this.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))]; simp [c]

/-! ## The fields of a row -/

open Refine.Flat203.Reg (bitOf modOf)
/-- The first bit of field c, and the bits of the fields below c. -/
def startOf (c : ℕ) : ℕ := if c < 148 then 23 * c else 3404 + 41 * (c - 148)
@[inherit_doc startOf]
def upTo (v : ℕ → ℕ) (c k : ℕ) : Bool := decide (k < startOf c) && bitOf v k

theorem upTo_zero (v k) : upTo v 0 k = false := by simp [upTo, startOf]
theorem upTo_all (v k) : upTo v 276 k = bitOf v k := by
  unfold upTo startOf bitOf
  split_ifs <;> simp <;> omega
theorem upTo_succ {v : ℕ → ℕ} {c : ℕ} (hc : c < 276) (hv : v c < modOf c) (k : ℕ) :
    (upTo v c k || (decide (startOf c ≤ k) && (v c).testBit (k - startOf c))) = upTo v (c + 1) k := by
  have high (w i : ℕ) (h : modOf c ≤ 2 ^ w) (hi : w ≤ i) : (v c).testBit i = false :=
    Nat.testBit_lt_two_pow (hv.trans_le (h.trans (Nat.pow_le_pow_right (by omega) hi)))
  have next : startOf (c + 1) = startOf c + if c < 148 then 23 else 41 := by unfold startOf; split_ifs <;> omega
  unfold upTo
  by_cases lo : k < startOf c
  · simp [lo, Nat.not_le.2 lo, show k < startOf (c + 1) by omega]
  · by_cases hi : k < startOf (c + 1)
    · simp only [lo, hi, Nat.not_lt.1 lo, decide_true, decide_false, Bool.false_and, Bool.false_or, Bool.true_and]
      unfold bitOf
      by_cases s : c < 148
      · rw [if_pos s] at next
        have st : startOf c = 23 * c := if_pos s
        rw [if_pos (by omega), show k / 23 = c by omega, show k % 23 = k - startOf c by omega]
      · rw [if_neg s] at next
        have st : startOf c = 3404 + 41 * (c - 148) := if_neg s
        rw [if_neg (by omega), decide_eq_true (by omega), Bool.true_and, show 148 + (k - 3404) / 41 = c by omega,
          show (k - 3404) % 41 = k - startOf c by omega]
    · simp only [lo, hi, decide_false, Bool.false_and, Bool.false_or]
      by_cases s : c < 148
      · rw [high 23 _ (by rw [modOf, if_pos s]; norm_num) (by rw [if_pos s] at next; omega), Bool.and_false]
      · rw [high 41 _ (by rw [modOf, if_neg s]; norm_num) (by rw [if_neg s] at next; omega), Bool.and_false]

end Refine.Flat203.RowBits
