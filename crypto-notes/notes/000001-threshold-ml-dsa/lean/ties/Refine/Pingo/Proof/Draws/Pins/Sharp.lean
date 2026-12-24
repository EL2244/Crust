import Pingo.Scores.Proof.Fixed.Threshold
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
/-! # Sharp rational bounds on the root of π/2, the exponential and the tail of chi -/
noncomputable section
namespace Refine.Pingo.Pn
open Real Finset Filter _root_.Glaze _root_.Pingo.Scores _root_.Pingo.Scores.Proof

/-- The first n terms of the series of arctan. -/
def atanPart (x : ℚ) (n : ℕ) : ℚ := ∑ i ∈ range n, (-1) ^ i * (x ^ (2 * i + 1) / (2 * i + 1 : ℕ))
theorem atan_mem {x : ℚ} (h0 : 0 ≤ x) (h1 : x < 1) (k : ℕ) : (atanPart x (2 * k) : ℝ) ≤ arctan x ∧ arctan x ≤ atanPart x (2 * k + 1) := by
  have x0 : (0 : ℝ) ≤ x := Rat.cast_nonneg.2 h0
  have x1 : (x : ℝ) < 1 := by exact_mod_cast h1
  have s := (hasSum_arctan (x := x) (by rwa [norm_eq_abs, abs_of_nonneg x0])).tendsto_sum_nat
  simp only [mul_div_assoc] at s
  have a : Antitone fun n : ℕ => (x : ℝ) ^ (2 * n + 1) / (2 * n + 1 : ℕ) := antitone_nat_of_succ_le fun n =>
    div_le_div₀ (by positivity) (pow_le_pow_of_le_one x0 x1.le (by omega)) (by positivity) (by exact_mod_cast (by omega))
  have c (n) : (atanPart x n : ℝ) = ∑ i ∈ range n, (-1) ^ i * ((x : ℝ) ^ (2 * i + 1) / (2 * i + 1 : ℕ)) := by
    simp only [atanPart, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast]
  exact ⟨c _ ▸ a.alternating_series_le_tendsto s k, c _ ▸ a.tendsto_le_alternating_series s k⟩

def rootLo : ℚ := 2013998168659913558321481494811848284991174521260469242931310 / 2 ^ 200
def rootHi : ℚ := 2013998168659913558321481494811848284991174521260469242931311 / 2 ^ 200
theorem root_sharp : (rootLo : ℝ) ≤ √(π / 2) ∧ √(π / 2) ≤ rootHi := by
  obtain ⟨a1, a2⟩ := atan_mem (x := 5⁻¹) (by norm_num) (by norm_num) 25
  obtain ⟨b1, b2⟩ := atan_mem (x := 239⁻¹) (by norm_num) (by norm_num) 10
  have m := four_mul_arctan_inv_5_sub_arctan_inv_239
  have c1 := (Rat.cast_le (K := ℝ)).2 (show rootLo ^ 2 ≤ 2 * (4 * atanPart 5⁻¹ (2 * 25) - atanPart 239⁻¹ (2 * 10 + 1)) by decide +kernel)
  have c2 := (Rat.cast_le (K := ℝ)).2 (show 2 * (4 * atanPart 5⁻¹ (2 * 25 + 1) - atanPart 239⁻¹ (2 * 10)) ≤ rootHi ^ 2 by decide +kernel)
  have p : (0 : ℝ) ≤ rootHi := Rat.cast_nonneg.2 (by decide +kernel)
  rw [Rat.cast_inv, Rat.cast_ofNat] at a1 a2 b1 b2
  simp only [Rat.cast_pow, Rat.cast_mul, Rat.cast_sub, Rat.cast_ofNat] at c1 c2
  exact ⟨le_sqrt_of_sq_le (by linarith), sqrt_le_iff.2 ⟨p, by linarith⟩⟩

def terms (y : ℚ) : ℚ := ∑ i ∈ range 30, y ^ i / i.factorial
/-- Twelve squarings, each rounded down or up at 256 bits. -/
def down (y : ℚ) : ℚ := (⌊y * 2 ^ 256⌋ : ℚ) / 2 ^ 256
def up (y : ℚ) : ℚ := (⌈y * 2 ^ 256⌉ : ℚ) / 2 ^ 256
def lo (x : ℚ) : ℚ := (fun y => down (y ^ 2))^[12] (down (terms (x / 4096)))
def hi (x : ℚ) : ℚ := (fun y => up (y ^ 2))^[12] (up (terms (x / 4096) + 2 * ((x / 4096) ^ 30 / Nat.factorial 30)))
theorem down_mem {y : ℚ} (h : 0 ≤ y) : 0 ≤ down y ∧ down y ≤ y :=
  ⟨div_nonneg (by exact_mod_cast Int.floor_nonneg.2 (by positivity)) (by positivity), by
    rw [down, div_le_iff₀ (by positivity)]; exact Int.floor_le _⟩
theorem le_up (y : ℚ) : y ≤ up y := by rw [up, le_div_iff₀ (by positivity)]; exact Int.le_ceil _
theorem downs {a : ℚ} {z : ℝ} (h0 : 0 ≤ a) (h : (a : ℝ) ≤ z) : ∀ n, 0 ≤ (fun y => down (y ^ 2))^[n] a ∧
    (((fun y => down (y ^ 2))^[n] a : ℚ) : ℝ) ≤ z ^ 2 ^ n
  | 0 => ⟨h0, by simpa using h⟩
  | n + 1 => by
    obtain ⟨p, q⟩ := downs h0 h n
    rw [Function.iterate_succ_apply', pow_succ 2 n, pow_mul]
    refine ⟨(down_mem (sq_nonneg _)).1, (Rat.cast_le.2 (down_mem (sq_nonneg _)).2).trans ?_⟩
    rw [Rat.cast_pow]; exact pow_le_pow_left₀ (Rat.cast_nonneg.2 p) q 2
theorem ups {a : ℚ} {z : ℝ} (h0 : 0 ≤ z) (h : z ≤ a) : ∀ n, z ^ 2 ^ n ≤ (((fun y => up (y ^ 2))^[n] a : ℚ) : ℝ)
  | 0 => by simpa using h
  | n + 1 => by
    rw [Function.iterate_succ_apply', pow_succ 2 n, pow_mul]
    refine le_trans ?_ (Rat.cast_le.2 (le_up _))
    rw [Rat.cast_pow]; exact pow_le_pow_left₀ (by positivity) (ups h0 h n) 2
theorem lo_le {x : ℚ} (h : 0 ≤ x) : (lo x : ℝ) ≤ exp x := by
  have s : 0 ≤ terms (x / 4096) := sum_nonneg fun i _ => by positivity
  have b : ((terms (x / 4096) : ℚ) : ℝ) ≤ exp (x / 4096) := by
    rw [terms]; push_cast
    exact sum_le_exp_of_nonneg (div_nonneg (Rat.cast_nonneg.2 h) (by norm_num)) 30
  rw [exp_split]
  exact (downs (down_mem s).1 ((Rat.cast_le.2 (down_mem s).2).trans b) 12).2
theorem le_hi {x : ℚ} (h : 0 ≤ x) (h' : x ≤ 4096) : exp x ≤ (hi x : ℝ) := by
  have x0 : (0 : ℝ) ≤ x / 4096 := div_nonneg (Rat.cast_nonneg.2 h) (by norm_num)
  have b : exp (x / 4096) ≤ ((terms (x / 4096) + 2 * ((x / 4096) ^ 30 / Nat.factorial 30) : ℚ) : ℝ) := by
    rw [terms, Rat.cast_add, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast]
    simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat]
    refine (exp_bound' x0 (by rw [div_le_one (by norm_num)]; exact_mod_cast h') (n := 30) (by norm_num)).trans (add_le_add_right ?_ _)
    have f : (0 : ℝ) < Nat.factorial 30 := Nat.cast_pos.2 (Nat.factorial_pos _)
    generalize (Nat.factorial 30 : ℝ) = F at f
    have := pow_nonneg x0 30
    generalize ((x : ℝ) / 4096) ^ 30 = w at this
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) f]; push_cast; nlinarith [mul_nonneg this f.le]
  rw [exp_split]
  exact ups (exp_pos _).le (b.trans (Rat.cast_le.2 (le_up _))) 12

theorem tail_lt' {r t : ℚ} (h : 2 ≤ r) (t0 : 0 ≤ t) (c : poly r 128 + odds 128 < t * odds 128 * rootLo * lo (r ^ 2 / 2)) : tail 257 r < t := by
  have r2 : (2 : ℝ) ≤ r := by exact_mod_cast h
  have o : (0 : ℝ) < odds 128 := Rat.cast_pos.2 (odds_pos _)
  have t0' : (0 : ℝ) ≤ t := Rat.cast_nonneg.2 t0
  have p : (0 : ℝ) ≤ rootLo := Rat.cast_nonneg.2 (by decide +kernel)
  have c' := (Rat.cast_lt (K := ℝ)).2 c
  have e := lo_le (x := r ^ 2 / 2) (by positivity)
  push_cast at c' e
  rw [tail_part (by linarith), div_lt_iff₀ (chiTotal_pos (by norm_num)), upperPart_even r 128, chiTotal_eq]
  have u := mul_le_mul_of_nonneg_left (upperPart_zero_mem r2).2 o.le
  have k : poly r 128 + odds 128 < t * (odds 128 * √(π / 2)) * exp ((r : ℝ) ^ 2 / 2) :=
    c'.trans_le (by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_left e (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left root_sharp.1 (by positivity)) (exp_pos _).le))
  have := mul_lt_mul_of_pos_right k (exp_pos (-(r : ℝ) ^ 2 / 2))
  rw [mul_assoc, ← exp_add, show (r : ℝ) ^ 2 / 2 + -(r : ℝ) ^ 2 / 2 = 0 by ring, exp_zero, mul_one] at this
  linarith
theorem lt_tail' {r t : ℚ} (h : 2 ≤ r) (h' : r ≤ 64) (t0 : 0 ≤ t) (c : t * odds 128 * rootHi * hi (r ^ 2 / 2) < poly r 128) : t < tail 257 r := by
  have r2 : (2 : ℝ) ≤ r := by exact_mod_cast h
  have o : (0 : ℝ) < odds 128 := Rat.cast_pos.2 (odds_pos _)
  have t0' : (0 : ℝ) ≤ t := Rat.cast_nonneg.2 t0
  have p := (sqrt_nonneg _).trans root_sharp.2
  have c' := (Rat.cast_lt (K := ℝ)).2 c
  have e := le_hi (x := r ^ 2 / 2) (by positivity) (by nlinarith)
  push_cast at c' e
  rw [tail_part (by linarith), lt_div_iff₀ (chiTotal_pos (by norm_num)), upperPart_even r 128, chiTotal_eq]
  have u := mul_nonneg o.le (upperPart_zero_mem r2).1
  have k : t * (odds 128 * √(π / 2)) * exp ((r : ℝ) ^ 2 / 2) < poly r 128 :=
    lt_of_le_of_lt (by rw [← mul_assoc]; gcongr; exacts [root_sharp.2]) c'
  have := mul_lt_mul_of_pos_right k (exp_pos (-(r : ℝ) ^ 2 / 2))
  rw [mul_assoc, ← exp_add, show (r : ℝ) ^ 2 / 2 + -(r : ℝ) ^ 2 / 2 = 0 by ring, exp_zero, mul_one] at this
  linarith
end Refine.Pingo.Pn
