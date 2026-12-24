import LowerBounds.Copies.Proof.Linear
/-! # The stages, with their constants checked in whole numbers -/
namespace LowerBounds.Copies
open Finset Real

/-- The number of binary digits of `n`, by `k` halvings of the range, for `n < 2^(2^k)`. -/
def digits : ℕ → ℕ → ℕ
  | 0, n => if n < 2 then 1 else n
  | k + 1, n => if n < 2 ^ 2 ^ k then digits k n else 2 ^ k + digits k (n / 2 ^ 2 ^ k)

theorem lt_digits : ∀ k n, n < 2 ^ digits k n
  | 0, n => by rw [digits]; split_ifs; exacts [by omega, Nat.lt_two_pow_self]
  | k + 1, n => by
    rw [digits]; split_ifs
    · exact lt_digits k n
    · rw [pow_add, mul_comm]; exact (Nat.div_lt_iff_lt_mul (by positivity)).1 (lt_digits k _)

theorem digits_pos (k n : ℕ) : 0 < digits k n := by
  induction k generalizing n with
  | zero => rw [digits]; split_ifs <;> omega
  | succ k ih => rw [digits]; split_ifs; exacts [ih n, Nat.add_pos_right _ (ih _)]

/-- An upper bound on `4000 log₂ (4000 / p)`. -/
def bitsLost (p : ℕ) : ℕ := digits 16 (4000 ^ 4000 / p ^ 4000)
/-- An upper bound on 4000 times the binary entropy of `p / 4000`. -/
def bitsNeeded (p : ℕ) : ℕ := digits 16 (4000 ^ 4000 / (p ^ p * (4000 - p) ^ (4000 - p)))
/-- A lower bound on the rounds that the stages below `p` give, in units of `g / 10^9`. -/
def banked (p : ℕ) : ℕ := ∑ i ∈ range p, 10 ^ 9 * (bitsNeeded (i + 2) - bitsNeeded (i + 1)) / bitsLost (i + 1)

theorem stages_mono : ∀ i < 1998, bitsLost (i + 2) ≤ bitsLost (i + 1) ∧ bitsNeeded (i + 1) ≤ bitsNeeded (i + 2) := by
  decide +kernel
theorem stages_end : 350000000 ≤ banked 1998 ∧ bitsNeeded 1999 = 4000 ∧ 4000 ≤ bitsLost 1999 := by decide +kernel

theorem log_le_digits {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    log x ≤ (digits 16 (x / y) : ℝ) * log 2 + log y := by
  have h1 : x ≤ 2 ^ digits 16 (x / y) * y := ((Nat.div_lt_iff_lt_mul hy).1 (lt_digits _ _)).le
  rw [← log_pow, ← log_mul (by positivity) (by positivity)]
  exact log_le_log (by positivity) (by exact_mod_cast h1)

attribute [local irreducible] digits

theorem lost_le {p : ℕ} (hp : 0 < p) : exp (-(bitsLost p * log 2 / 4000)) ≤ p / 4000 := by
  have h := log_le_digits (x := 4000 ^ 4000) (y := p ^ 4000) (by positivity) (by positivity)
  rw [← bitsLost, Nat.cast_pow, Nat.cast_pow, log_pow, log_pow] at h
  rw [← le_log_iff_exp_le (by positivity), log_div (by positivity) (by norm_num)]
  push_cast at h
  linarith

theorem needed_le {p : ℕ} (hp : 0 < p) (h2 : p < 2000) :
    log (1 + (p : ℝ) / (4000 - p)) - p / 4000 * log (p / (4000 - p)) ≤ bitsNeeded p * log 2 / 4000 := by
  have h0 : 0 < 4000 - p := by omega
  have h := log_le_digits (x := 4000 ^ 4000) (y := p ^ p * (4000 - p) ^ (4000 - p)) (by positivity) (by positivity)
  have hp' : (p : ℝ) < 2000 := by exact_mod_cast h2
  have h3 : (0 : ℝ) < 4000 - p := by linarith
  rw [← bitsNeeded, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow, Nat.cast_sub (by omega)] at h
  rw [show 1 + (p : ℝ) / (4000 - p) = 4000 / (4000 - p) by field_simp; ring, log_div (by norm_num) h3.ne',
    log_div (by positivity) h3.ne']
  push_cast at h
  linarith

theorem bitsLost_pos (p : ℕ) : (0 : ℝ) < bitsLost p := by exact_mod_cast digits_pos _ _

attribute [local irreducible] bitsLost bitsNeeded

variable {α : Type} [DecidableEq α] [Fintype α] [Nonempty α]

theorem lasts_stage : ∀ i ≤ 1998, Lasts α fun s => Fintype.card α * (banked i / 10 ^ 9) +
    (s - Fintype.card α * (bitsNeeded (i + 1) * log 2 / 4000)) / (bitsLost (i + 1) * log 2 / 4000) := by
  have l2 : 0 < log 2 := log_pos one_lt_two
  have key : ∀ i ≤ 1998, ∀ {φ : ℝ → ℝ}, Lasts α φ → _ → _ := fun i hi φ hφ => by
    have h1 : ((i + 1 : ℕ) : ℝ) < 2000 := by exact_mod_cast (by omega : i + 1 < 2000)
    have h2 : (0 : ℝ) < (i + 1 : ℕ) := by positivity
    exact hφ.stage (b := Fintype.card α * (banked i / 10 ^ 9)) (div_pos h2 (by linarith))
      ((div_lt_one (by linarith)).2 (by linarith)) (by have := bitsLost_pos (i + 1); positivity)
      (needed_le (p := i + 1) (by omega) (by omega)) (lost_le (p := i + 1) (by omega))
  intro i hi
  induction i with
  | zero =>
    refine key 0 hi (φ := fun _ => 0) (fun V n s hs hV => ?_) fun s hs => ?_
    · obtain rfl : V = 0 := by
        have : (V : ℝ) < (1 : ℕ) := by simpa using hV
        exact Nat.lt_one_iff.1 (by exact_mod_cast this)
      exact_mod_cast (exp_pos s).trans_le hs
    · have := bitsLost_pos (0 + 1)
      simp only [banked, range_zero, sum_empty, Nat.cast_zero, zero_div, mul_zero, zero_add] at this ⊢
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  | succ i ih =>
    refine key (i + 1) hi (ih (by omega)) fun s hs => ?_
    obtain ⟨m1, m2⟩ := stages_mono i (by omega)
    have a1 := bitsLost_pos (i + 1)
    have a2 := bitsLost_pos (i + 1 + 1)
    have m1' : (bitsLost (i + 1 + 1) : ℝ) ≤ bitsLost (i + 1) := by exact_mod_cast m1
    have h1 : (banked (i + 1) : ℝ) / 10 ^ 9 ≤ banked i / 10 ^ 9 +
        (bitsNeeded (i + 1 + 1) - bitsNeeded (i + 1)) / bitsLost (i + 1) := by
      rw [banked, sum_range_succ, ← banked, Nat.cast_add, add_div]
      refine add_le_add_right ((div_le_div_of_nonneg_right Nat.cast_div_le (by positivity)).trans (le_of_eq ?_)) _
      rw [Nat.cast_mul, Nat.cast_sub m2]; push_cast; field_simp; ring
    set g : ℝ := ((Fintype.card α : ℕ) : ℝ)
    have hg : 0 ≤ g := by positivity
    have h2 : (s - g * (bitsNeeded (i + 1 + 1) * log 2 / 4000)) / (bitsLost (i + 1 + 1) * log 2 / 4000) ≤
        (s - g * (bitsNeeded (i + 1 + 1) * log 2 / 4000)) / (bitsLost (i + 1) * log 2 / 4000) := by
      rw [← neg_le_neg_iff, ← neg_div, ← neg_div]
      exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by gcongr)
    have h3 : (s - g * (bitsNeeded (i + 1) * log 2 / 4000)) / (bitsLost (i + 1) * log 2 / 4000) =
        (s - g * (bitsNeeded (i + 1 + 1) * log 2 / 4000)) / (bitsLost (i + 1) * log 2 / 4000) +
          g * ((bitsNeeded (i + 1 + 1) - bitsNeeded (i + 1)) / bitsLost (i + 1)) := by field_simp; ring
    have h4 := mul_le_mul_of_nonneg_left h1 hg
    simp only [h3]
    linarith

theorem chain_linear {V : ℕ} (hV : 20 * V < 7 * Fintype.card α) : Chain α V (2 ^ (Fintype.card α - 1)) := by
  have l2 : 0 < log 2 := log_pos one_lt_two
  obtain ⟨e1, e2, e3⟩ := stages_end
  have hg : 0 < Fintype.card α := Fintype.card_pos
  refine lasts_stage 1998 le_rfl V _ ((Fintype.card α - 1 : ℕ) * log 2) ?_ ?_
  · rw [← log_pow, exp_log (by positivity)]; push_cast; rfl
  · have f1 : (350000000 : ℝ) ≤ banked 1998 := by exact_mod_cast e1
    have f3 : (4000 : ℝ) ≤ bitsLost (1998 + 1) := by exact_mod_cast e3
    have f4 : (20 : ℝ) * V < 7 * Fintype.card α := by exact_mod_cast hV
    have f2 : bitsNeeded (1998 + 1) = 4000 := e2
    generalize banked 1998 = b at *
    generalize bitsLost (1998 + 1) = a at *
    simp only [f2, Nat.cast_sub hg]
    set g : ℝ := ((Fintype.card α : ℕ) : ℝ)
    have hg' : 0 ≤ g := by positivity
    have h1 : (((g - (1 : ℕ)) * log 2 - g * ((4000 : ℕ) * log 2 / 4000)) / (a * log 2 / 4000)) = -(4000 / a) := by
      have : (a : ℝ) ≠ 0 := by linarith
      push_cast; field_simp; ring
    have h2 : (4000 : ℝ) / a ≤ 1 := (div_le_one (by linarith)).2 f3
    have h3 : g * (350000000 / 10 ^ 9) ≤ g * (b / 10 ^ 9) := by gcongr
    rw [h1]; linarith

theorem unclockedLinear : UnclockedLinear := by
  intro N f V hf hV rule hr
  obtain ⟨C, -, hC⟩ := exists_subset_card_eq (s := (univ : Finset (Fin N))) (n := f) (by simp; omega)
  have hα : Fintype.card {x : Fin N // x ∉ C} = N - f := by simp [hC]
  have : Nonempty {x : Fin N // x ∉ C} := Fintype.card_pos_iff.1 (by omega)
  exact blocks_of_chain hf hC (hα ▸ chain_linear (hα ▸ hV)) rule hr
end LowerBounds.Copies
