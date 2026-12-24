import Cost.Proof.Leak.Moved
/-! # The exponential by its series, at 640 places -/
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 2000
namespace Cost.Leak
open Classical Common Flurry Finset Function
open Common.Gauss Real
open scoped ENNReal
theorem div_lower (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b - 1 ≤ (a / b : ℕ) ∧ ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b := by
  refine ⟨?_, Nat.cast_div_le⟩
  have := Nat.lt_div_mul_add (a := a) hb
  have h : (a : ℝ) ≤ (a / b : ℕ) * b + b := by exact_mod_cast this.le
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  rw [sub_le_iff_le_add, div_le_iff₀ b0]; linarith
theorem cast640 : ((2 ^ 640 : ℕ) : ℝ) = 2 ^ 640 := by rw [Nat.cast_pow, Nat.cast_ofNat]
theorem series_near (y : ℕ) {S η : ℝ} (hS : S = 2 ^ 640) (hη : η = y / S) (small : η ≤ 1 / 64) (i : ℕ) :
    S * (η ^ i / i.factorial) - 3 ≤ (series y i).1 ∧ ((series y i).1 : ℝ) ≤ S * (η ^ i / i.factorial) ∧
    |((series y i).2.1 : ℝ) - (series y i).2.2 - S * ∑ k ∈ range (i + 1), (-η) ^ k / k.factorial| ≤ 3 * i := by
  have S0 : 0 < S := by rw [hS]; positivity
  have η0 : 0 ≤ η := by rw [hη]; positivity
  induction i with
  | zero =>
    have c : ((2 ^ 640 : ℕ) : ℝ) = S := cast640.trans hS.symm
    change _ ≤ ((2 ^ 640 : ℕ) : ℝ) ∧ ((2 ^ 640 : ℕ) : ℝ) ≤ _ ∧ |((2 ^ 640 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) - _| ≤ _
    rw [c]; simp
  | succ i ih =>
    obtain ⟨lo, hi, sum⟩ := ih
    obtain ⟨t, ht⟩ : ∃ t, t = (series y i).1 * y / 2 ^ 640 / (i + 1) := ⟨_, rfl⟩
    have e : t = (series y i).1 * y / (2 ^ 640 * (i + 1)) := by rw [ht, Nat.div_div_eq_div_mul]
    have d := div_lower ((series y i).1 * y) (2 ^ 640 * (i + 1)) (by positivity)
    rw [← e] at d
    have i0 : (0 : ℝ) < i + 1 := by positivity
    have q : (((series y i).1 * y : ℕ) : ℝ) / ((2 ^ 640 * (i + 1) : ℕ) : ℝ) = (series y i).1 * (η / (i + 1)) := by
      rw [Nat.cast_mul, Nat.cast_mul, cast640, ← hS, hη]; push_cast; field_simp
    have r : S * (η ^ (i + 1) / (i + 1).factorial) = S * (η ^ i / i.factorial) * (η / (i + 1)) := by
      rw [Nat.factorial_succ]; push_cast; have : (0 : ℝ) < i.factorial := by positivity
      field_simp; ring
    have k0 : 0 ≤ η / (i + 1) := by positivity
    have k1 : η / (i + 1) ≤ 1 / 64 := (div_le_self η0 (by linarith [Nat.cast_nonneg (α := ℝ) i])).trans small
    rw [q] at d
    have lo' : S * (η ^ (i + 1) / (i + 1).factorial) - 3 ≤ t := by rw [r]; nlinarith [mul_le_mul_of_nonneg_right lo k0]
    have hi' : (t : ℝ) ≤ S * (η ^ (i + 1) / (i + 1).factorial) := by rw [r]; nlinarith [mul_le_mul_of_nonneg_right hi k0]
    have s : series y (i + 1) = (t, if i % 2 = 0 then (series y i).2.1 else (series y i).2.1 + t,
        if i % 2 = 0 then (series y i).2.2 + t else (series y i).2.2) := by rw [ht]; rfl
    rw [s]
    refine ⟨lo', hi', ?_⟩
    rw [sum_range_succ, mul_add]
    rw [abs_le] at sum ⊢
    push_cast
    by_cases p : i % 2 = 0
    · have : (-η) ^ (i + 1) = -η ^ (i + 1) := Odd.neg_pow (by rw [Nat.odd_iff]; omega) η
      simp only [if_pos p, this, neg_div, mul_neg]; push_cast at *; constructor <;> linarith
    · have : (-η) ^ (i + 1) = η ^ (i + 1) := Even.neg_pow (by rw [Nat.even_iff]; omega) η
      simp only [if_neg p, this]; push_cast at *; constructor <;> linarith
theorem squared_near (e : ℕ) {S x B : ℝ} (hS : S = 2 ^ 640) (he : e ≤ 2 ^ 640) (x0 : 0 ≤ x) (x1 : x ≤ 1) (h : |(e : ℝ) - S * x| ≤ B) (i : ℕ) :
    squared i e ≤ 2 ^ 640 ∧ |(squared i e : ℝ) - S * x ^ 2 ^ i| ≤ 2 ^ i * (B + 1) - 1 := by
  have S0 : 0 < S := by rw [hS]; positivity
  induction i with
  | zero => exact ⟨he, by simpa [squared] using h⟩
  | succ i ih =>
    obtain ⟨le, near⟩ := ih
    change squared i e * squared i e / 2 ^ 640 ≤ _ ∧ |((squared i e * squared i e / 2 ^ 640 : ℕ) : ℝ) - _| ≤ _
    generalize squared i e = f at *
    refine ⟨Nat.div_le_of_le_mul (Nat.mul_le_mul le le), ?_⟩
    have d := div_lower (f * f) (2 ^ 640) (by positivity)
    have f1 : (f : ℝ) ≤ S := by rw [hS]; exact_mod_cast le
    have f0 : (0 : ℝ) ≤ f := Nat.cast_nonneg _
    have c : ((2 ^ 640 : ℕ) : ℝ) = S := cast640.trans hS.symm
    rw [c, Nat.cast_mul] at d
    rw [pow_succ 2 i, pow_mul, pow_succ' (2 : ℝ) i, mul_assoc]
    have y0 : 0 ≤ x ^ 2 ^ i := by positivity
    have y1 : x ^ 2 ^ i ≤ 1 := pow_le_one₀ x0 x1
    generalize x ^ 2 ^ i = z at *
    generalize (2 : ℝ) ^ i * (B + 1) = D at *
    have key : |(f : ℝ) * f / S - S * z ^ 2| ≤ 2 * (D - 1) := by
      rw [show (f : ℝ) * f / S - S * z ^ 2 = (f - S * z) * ((f + S * z) / S) by field_simp; ring, abs_mul]
      have : |((f : ℝ) + S * z) / S| ≤ 2 := by
        rw [abs_of_nonneg (by positivity), div_le_iff₀ S0]; nlinarith
      nlinarith [abs_nonneg ((f : ℝ) - S * z)]
    rw [abs_le] at key ⊢
    constructor <;> linarith [d.1, d.2]
theorem exp_lip {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : |exp (-a) - exp (-b)| ≤ |a - b| := by
  wlog h : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a]; exact this hb ha (by linarith)
  have e : exp (-b) = exp (-a) * exp (-(b - a)) := by rw [← exp_add]; ring_nf
  have l := add_one_le_exp (-(b - a))
  have u : exp (-(b - a)) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have v : exp (-a) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have p := exp_pos (-a)
  rw [abs_of_nonneg (by rw [e]; nlinarith), abs_of_nonpos (by linarith), e]; nlinarith
theorem expNeg_near (x : ℕ) : expNeg x ≤ 2 ^ 640 ∧ (x ≤ 2 ^ 650 → |(expNeg x : ℝ) - 2 ^ 640 * exp (-(x / 2 ^ 640))| ≤ 2 ^ 24) := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 2 ^ 640 := ⟨_, rfl⟩
  have S0 : 0 < S := by rw [hS]; positivity
  obtain ⟨y, hy⟩ : ∃ y, y = min x (2 ^ 650) / 2 ^ 16 := ⟨_, rfl⟩
  have y1 : y ≤ 2 ^ 634 := hy ▸ Nat.div_le_of_le_mul ((min_le_right _ _).trans (by norm_num))
  let η : ℝ := y / S
  have η0 : 0 ≤ η := by positivity
  have small : η ≤ 1 / 64 := by
    have : (y : ℝ) ≤ 2 ^ 634 := by exact_mod_cast y1
    rw [div_le_iff₀ S0, hS]; linarith [show (2 : ℝ) ^ 634 = 1 / 64 * 2 ^ 640 by norm_num]
  have s := (series_near y hS rfl small 64).2.2
  have b := Real.exp_bound (x := -η) (by rw [abs_neg, abs_of_nonneg η0]; linarith) (n := 65) (by decide)
  have b' : S * (|(-η)| ^ 65 * ((Nat.succ 65 : ℕ) / ((Nat.factorial 65 : ℕ) * (65 : ℕ)))) ≤ 1 := by
    have : |(-η)| ^ 65 ≤ (1 / 64) ^ 65 := by rw [abs_neg, abs_of_nonneg η0]; gcongr
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (by positivity)) S0.le).trans ?_
    rw [hS]; norm_num [Nat.factorial]
  have e1 : exp (-η) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have near : |(((series y 64).2.1 : ℝ) - (series y 64).2.2) - S * exp (-η)| ≤ 193 := by
    have := mul_le_mul_of_nonneg_left b S0.le
    rw [← abs_of_pos S0, ← abs_mul, abs_of_pos S0, mul_sub] at this
    rw [abs_le] at s this ⊢
    push_cast at *; constructor <;> linarith
  have one : |((min ((series y 64).2.1 - (series y 64).2.2) (2 ^ 640) : ℕ) : ℝ) - S * exp (-η)| ≤ 193 := by
    have p := mul_pos S0 (exp_pos (-η)); have p' := mul_le_mul_of_nonneg_left e1 S0.le
    generalize (series y 64).2.1 = E at *; generalize (series y 64).2.2 = O at *
    have c : ((2 ^ 640 : ℕ) : ℝ) = S := cast640.trans hS.symm
    rw [abs_le] at near ⊢
    rw [Nat.cast_min, c]
    rcases le_total O E with h | h
    · rw [Nat.cast_sub h]; rcases le_total ((E : ℝ) - O) S with k | k
      · rw [min_eq_left k]; exact near
      · rw [min_eq_right k]; constructor <;> linarith
    · have : (E : ℝ) ≤ O := by exact_mod_cast h
      rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, min_eq_left S0.le]; constructor <;> linarith
  have sq := squared_near _ hS (min_le_right _ _) (exp_pos _).le e1 one 16
  have e : expNeg x = squared 16 (min ((series y 64).2.1 - (series y 64).2.2) (2 ^ 640)) := by rw [hy]; rfl
  rw [e]
  refine ⟨sq.1, fun hx => ?_⟩
  rw [min_eq_left hx] at hy
  have d := div_lower x (2 ^ 16) (by positivity)
  rw [← hy] at d
  have lip := exp_lip (a := (2 ^ 16 : ℕ) * η) (b := x / S) (by positivity) (by positivity)
  have gap : S * |((2 ^ 16 : ℕ) : ℝ) * η - x / S| ≤ 2 ^ 16 := by
    rw [← abs_of_pos S0, ← abs_mul, abs_of_pos S0, show S * (((2 ^ 16 : ℕ) : ℝ) * η - x / S) = 2 ^ 16 * y - x by simp only [η]; push_cast; field_simp; ring, abs_le]
    push_cast at d; constructor <;> linarith [d.1, d.2]
  have pw : exp (-η) ^ 2 ^ 16 = exp (-((2 ^ 16 : ℕ) * η)) := by rw [← exp_nat_mul]; ring_nf
  have s2 := sq.2
  rw [pw] at s2
  rw [← hS]
  have t := mul_le_mul_of_nonneg_left lip S0.le
  have t' := t.trans gap
  rw [← abs_of_pos S0, ← abs_mul, abs_of_pos S0, mul_sub] at t'
  refine (abs_sub_le _ _ _).trans ((add_le_add s2 t').trans (by norm_num))
end Cost.Leak
