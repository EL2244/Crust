import ExactSeeds.Statement.Sorting
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Count
/-! # Rows of counts, symmetric forms and the count of a block -/
namespace ExactSeeds.Proof.Sorter
open Finset ExactSeeds.Sorter
open scoped BigOperators

theorem bit_cases (x : Bit) : x = 0 ∨ x = 1 := by revert x; decide
theorem add_self (x : Bit) : x + x = 0 := by revert x; decide
theorem one_ne : (1 : Bit) ≠ 0 := by decide

/-- The row of the count `N`. -/
def only (N : ℕ) : Row := fun k => if N = k then 1 else 0

theorem unit_eq : unit = only 0 := by funext k; simp [unit, only, eq_comm]
theorem sum_only_mul (s : Finset ℕ) (N : ℕ) (x : Row) : ∑ r ∈ s, only N r * x r = if N ∈ s then x N else 0 := by
  simp [only]
theorem sum_only (s : Finset ℕ) (N : ℕ) : ∑ r ∈ s, only N r = if N ∈ s then 1 else 0 := by
  simp [only]
theorem upto_only (N r : ℕ) : upto (only N) r = if N ≤ r then 1 else 0 := by
  simp [upto, sum_only]
theorem above_only (cap N r : ℕ) : above cap (only N) r = if r < N ∧ N ≤ cap then 1 else 0 := by
  simp [above, sum_only]
theorem upto_zero (r : ℕ) : upto 0 r = 0 := by simp [upto]
theorem above_zero (cap r : ℕ) : above cap 0 r = 0 := by simp [above]
theorem conv_only (cap a b : ℕ) : conv cap (only a) (only b) = if a + b ≤ cap then only (a + b) else 0 := by
  funext s
  simp only [conv, sum_only_mul, mem_range]
  by_cases h : a + b = s
  · subst h; split_ifs <;> simp_all [only]
  · have : ∀ (_ : a < s + 1), b ≠ s - a := fun _ => by omega
    split_ifs <;> simp_all [only]
theorem conv_zero_left (cap : ℕ) (b : Row) : conv cap 0 b = 0 := by funext s; simp [conv]
theorem conv_zero_right (cap : ℕ) (a : Row) : conv cap a 0 = 0 := by funext s; simp [conv]
/-- A completed row is the row of `N`, if its other entries are. -/
theorem fill_only {n N : ℕ} {x : Row} (hN : N < n) (h : ∀ r, 0 < r → r < n → x r = only N r) : fill 1 n x = only N := by
  funext r
  unfold fill
  split_ifs with h0 h1
  · rw [sum_congr rfl fun s hs => h s (mem_Ico.1 hs).1 (mem_Ico.1 hs).2, sum_only, h0]
    by_cases hz : N = 0
    · simp [hz, only]
    · rw [if_pos (mem_Ico.2 ⟨by omega, hN⟩), add_self]; simp [only, hz]
  · exact h r (by omega) h1
  · have : N ≠ r := by omega
    simp [only, this]
theorem fill_zero {n : ℕ} {x : Row} (h : ∀ r, 0 < r → r < n → x r = 0) : fill 0 n x = 0 := by
  funext r
  unfold fill
  split_ifs with h0 h1
  · rw [sum_eq_zero fun s hs => h s (mem_Ico.1 hs).1 (mem_Ico.1 hs).2]; simp
  · exact h r (by omega) h1
  · rfl

/-! ## Counts -/

theorem ones_eq (φ : Row) (n : ℕ) : ones φ n = Nat.count (φ · = 1) n := (Nat.count_eq_card_filter_range _ _).symm
theorem ones_zero (φ : Row) : ones φ 0 = 0 := by simp [ones]
theorem ones_succ (φ : Row) (n : ℕ) : ones φ (n + 1) = ones φ n + if φ n = 1 then 1 else 0 := by
  simp only [ones_eq, Nat.count_succ]
theorem ones_add (φ : Row) (a b : ℕ) : ones φ (a + b) = ones φ a + ones (fun t => φ (a + t)) b := by
  simp only [ones_eq, Nat.count_add]
theorem ones_mono (φ : Row) {a b : ℕ} (h : a ≤ b) : ones φ a ≤ ones φ b := by
  simp only [ones_eq]; exact Nat.count_monotone _ h
theorem ones_le (φ : Row) (n : ℕ) : ones φ n ≤ n := by
  simpa [ones] using card_filter_le (range n) (φ · = 1)
theorem ones_lt (φ : Row) {a b : ℕ} (ha : φ a = 1) (h : a < b) : ones φ a < ones φ b := by
  simp only [ones_eq]; exact Nat.count_strict_mono ha h
theorem ones_congr {φ ψ : Row} {n : ℕ} (h : ∀ t < n, φ t = ψ t) : ones φ n = ones ψ n := by
  unfold ones; congr 1; exact filter_congr fun t ht => by rw [h t (mem_range.1 ht)]

/-! ## Binomial coefficients modulo 2 -/

/-- The row of `C(N, r)` modulo 2. -/
def binom (N : ℕ) : Row := fun r => (N.choose r : Bit)

theorem conv_binom {cap a b : ℕ} (h : a + b ≤ cap) : conv cap (binom a) (binom b) = binom (a + b) := by
  funext s
  unfold conv binom
  split_ifs with hs
  · rw [Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ fun i j => a.choose i * b.choose j]; push_cast; rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
theorem syms_eq (f : Row) (n : ℕ) : syms f n = binom (ones f n) := by
  induction n with
  | zero => funext r; cases r <;> simp [syms, prefixes, unit, binom, ones_zero]
  | succ n ih =>
    have h1 : (fun r => if r = 0 then 1 else if r = 1 then f n else 0) = binom (if f n = 1 then 1 else 0) := by
      funext r
      rcases bit_cases (f n) with h | h <;> rcases r with _ | _ | r <;> simp [h, binom, Nat.choose_eq_zero_of_lt]
    have := ones_le f n
    rw [ones_succ, ← conv_binom (cap := n + 1) (by split_ifs <;> omega), ← ih, ← h1]; rfl
/-- Lucas's theorem modulo 2. -/
theorem lucas (N r w : ℕ) (h : r < 2 ^ w) : binom N r = ∏ i ∈ range w with r.testBit i, bits N i := by
  have := Choose.choose_modEq_choose_mul_prod_range_choose (n := N) (k := r) (p := 2) w
  rw [Nat.div_eq_of_lt h, Nat.choose_zero_right] at this
  have h2 := (ZMod.intCast_eq_intCast_iff _ _ 2).2 this
  push_cast at h2
  rw [binom, h2, one_mul, prod_filter]
  refine prod_congr rfl fun i _ => ?_
  simp only [bits, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (N / 2 ^ i) with a | a <;> rcases Nat.mod_two_eq_zero_or_one (r / 2 ^ i) with b | b <;>
    simp [a, b]
theorem binom_and (r k : ℕ) : binom r k = if r &&& k = k then 1 else 0 := by
  rw [lucas r k k Nat.lt_two_pow_self]
  split_ifs with h
  · refine prod_eq_one fun i hi => ?_
    have := congrArg (·.testBit i) h
    simp only [Nat.testBit_and, (mem_filter.1 hi).2, Bool.and_true] at this
    simp [bits, this]
  · by_contra hne
    refine h (Nat.eq_of_testBit_eq fun i => ?_)
    by_cases hk : k.testBit i
    · have hi : i < k := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.ge_two_pow_of_testBit hk)
      have := prod_ne_zero_iff.1 hne i (mem_filter.2 ⟨mem_range.2 hi, hk⟩)
      by_cases hr : r.testBit i <;> simp_all [bits]
    · simp [hk]
theorem hot_binom {d N : ℕ} (h : N ≤ d) : hot d (binom N) = only N := by
  funext k
  have h1 : hot d (binom N) k = ((∑ r ∈ range (d + 1), N.choose r * r.choose k : ℕ) : Bit) := by
    rw [hot, sum_filter]; push_cast
    refine sum_congr rfl fun r _ => ?_
    have := binom_and r k
    unfold binom at this ⊢
    rw [this]; split_ifs <;> simp
  have h2 : ∑ r ∈ range (d + 1), N.choose r * r.choose k = N.choose k * 2 ^ (N - k) := by
    by_cases hk : k ≤ N
    · have : ∑ r ∈ range (d + 1), N.choose r * r.choose k = ∑ r ∈ Ico k (N + 1), N.choose r * r.choose k := by
        refine (sum_subset (fun r hr => ?_) fun r _ hr => ?_).symm
        · simp only [mem_Ico, mem_range] at hr ⊢; omega
        · simp only [mem_Ico, not_and_or, not_le, not_lt] at hr
          rcases hr with hr | hr
          · simp [Nat.choose_eq_zero_of_lt hr]
          · simp [Nat.choose_eq_zero_of_lt (show N < r by omega)]
      rw [this, sum_Ico_eq_sum_range, ← Nat.sum_range_choose, mul_sum, show N + 1 - k = N - k + 1 by omega]
      refine sum_congr rfl fun r _ => ?_
      rw [Nat.choose_mul (Nat.le_add_right k r), Nat.add_sub_cancel_left]
    · rw [Nat.choose_eq_zero_of_lt (show N < k by omega), zero_mul]
      refine sum_eq_zero fun r _ => ?_
      by_cases hr : r ≤ N
      · simp [Nat.choose_eq_zero_of_lt (show r < k by omega)]
      · simp [Nat.choose_eq_zero_of_lt (show N < r by omega)]
  rw [h1, h2, only]
  rcases lt_trichotomy N k with hk | hk | hk
  · simp [Nat.choose_eq_zero_of_lt hk, hk.ne]
  · simp [hk]
  · have : ((2 : ℕ) : Bit) = 0 := by decide
    push_cast at this ⊢
    simp [this, hk.ne', show N - k ≠ 0 by omega]
theorem hot_syms {d n : ℕ} (f : Row) (h : n ≤ d) : hot d (syms f n) = only (ones f n) := by
  rw [syms_eq, hot_binom ((ones_le f n).trans h)]
theorem esymm_eq (f : Row) (n r : ℕ) : ∑ A ∈ powersetCard r (range n), ∏ t ∈ A, f t = binom (ones f n) r := by
  rw [binom, ones, ← card_powersetCard]
  have : ∀ A : Finset ℕ, ∏ t ∈ A, f t = if ∀ t ∈ A, f t = 1 then 1 else 0 := fun A => by
    split_ifs with h
    · exact prod_eq_one h
    · push Not at h
      obtain ⟨t, ht, h⟩ := h
      exact prod_eq_zero ht ((bit_cases _).resolve_right h)
  simp only [this, sum_boole]
  congr 2
  ext A
  simp only [mem_filter, mem_powersetCard, subset_iff]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨fun x hx => ⟨a hx, c x hx⟩, b⟩, fun ⟨a, b⟩ => ⟨⟨fun x hx => (a hx).1, b⟩, fun x hx => (a hx).2⟩⟩

theorem digits_eq (f : Row) : digits f = bits (ones f 8) := by
  have h : ∀ a b c d e g h i : Bit, ∀ k < 4, digits (fun | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => g | 6 => h | _ => i) k =
      bits (a.val + b.val + c.val + d.val + e.val + g.val + h.val + i.val) k := by decide +kernel
  have hv : ∀ x : Bit, (if x = 1 then 1 else 0) = x.val := by decide
  funext k
  by_cases hk : k < 4
  · have := h (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) k hk
    simp only [ones_succ, ones_zero, hv, zero_add]
    exact this
  · have : (ones f 8).testBit k = false :=
      Nat.testBit_lt_two_pow ((ones_le f 8).trans_lt (lt_of_lt_of_le (by norm_num : 8 < 2 ^ 4) (Nat.pow_le_pow_right two_pos (by omega))))
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
    simp [bits, this, digits]
theorem count_eq (cap : ℕ) (f : Row) : count cap f = if ones f 8 ≤ cap then only (ones f 8) else 0 := by
  have : hot 8 (forms (digits f)) = only (ones f 8) := by
    rw [← hot_binom (ones_le f 8)]
    funext k
    refine sum_congr rfl fun r hr => ?_
    rw [forms, digits_eq, lucas _ r 4 (by have := mem_range.1 (mem_filter.1 hr).1; omega)]
  funext k
  simp only [count, this]
  split_ifs <;> simp [only] <;> omega
end ExactSeeds.Proof.Sorter

namespace ExactSeeds.Proof
open ExactSeeds.Sorter Proof.Sorter
theorem symmetric : Symmetric := fun f n =>
  ⟨fun r => by rw [syms_eq, esymm_eq], fun r w h => by rw [syms_eq, lucas _ _ _ h], fun d k h => by rw [hot_syms f h]; rfl⟩
theorem block : Block := fun f => ⟨digits_eq f, fun cap k => by
  rw [count_eq]; by_cases h : ones f 8 = k
  · subst h; split_ifs <;> simp_all [only]
  · split_ifs <;> simp_all [only]⟩
end ExactSeeds.Proof
