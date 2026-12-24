import LowerBounds.Aggregate.Sharp.Proof.Poisson
/-! # The Poisson tail at 56 is below a line through the origin

Write the load as `V = s² / 1536`. A Poisson variable of mean `s + 0.7 V` is 56 or more with chance at most `0.341 V`. For `s ≤ 20` one
term of the series bounds the tail, for `s ≥ 67.2` the line passes 1, and between them the kernel checks 472 intervals of length
1/10 in exact arithmetic. -/
noncomputable section
namespace LowerBounds.Aggregate.Sharp
open Classical Finset Real
set_option exponentiation.threshold 7000

/-- The series of `exp x` from above. -/
theorem exp_le {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (h : 2 * x ≤ n + 1) : exp x ≤ E n x + x ^ n / n.factorial * 2 := by
  have c := Complex.exp_bound' (x := (x : ℂ)) (n := n) (by
    rw [Complex.norm_real, norm_of_nonneg hx, div_le_iff₀ (by positivity)]; push_cast; linarith)
  rw [Complex.norm_real, norm_of_nonneg hx, show Complex.exp x - ∑ m ∈ range n, (x : ℂ) ^ m / m.factorial =
    ((exp x - E n x : ℝ) : ℂ) by simp [E], Complex.norm_real] at c
  linarith [le_abs_self (exp x - E n x), norm_eq_abs (exp x - E n x)]

/-- A bit of mean `p ≤ 0.3835` is dominated by a Poisson variable of mean `p + 0.7 p²`. -/
theorem bit_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 0.3835) : p ≤ 1 - exp (-(p + 0.7 * p ^ 2)) := by
  have t0 : 0 ≤ p + 0.7 * p ^ 2 := by positivity
  have h := sum_le_exp_of_nonneg t0 4
  simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial] at h
  have k : ∀ n : ℕ, p ^ n ≤ 0.3835 ^ n := fun n => pow_le_pow_left₀ h0 h1 n
  have q : 0 ≤ 1 / 5 - p / 3 - 163 / 600 * p ^ 2 - 7 / 20 * p ^ 3 - 1127 / 6000 * p ^ 4 - 343 / 6000 * p ^ 5 := by
    have := k 2; have := k 3; have := k 4; have := k 5
    norm_num at *; linarith
  rw [le_sub_comm, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by linarith))
  push_cast
  nlinarith [mul_nonneg (sq_nonneg p) q]

/-- `D^m m!` times the first `m + 1` terms of the series at `a / D`. -/
def terms (a D : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => terms a D m * (D * (m + 1)) + a ^ (m + 1)

theorem terms_eq (a : ℕ) {D : ℕ} (hD : 0 < D) : ∀ m, E (m + 1) (a / D) = terms a D m / (D ^ m * m.factorial)
  | 0 => by simp [E, terms]
  | m + 1 => by
    have ih := terms_eq a hD m
    have : (0 : ℝ) < D := by exact_mod_cast hD
    have := (Nat.factorial_pos m).ne'
    rw [E, sum_range_succ, ← E, ih, terms, Nat.factorial_succ]
    rw [div_pow]; push_cast; field_simp; ring

/-- The check for `s` between `i / 10` and `(i + 1) / 10`. -/
def check (i : ℕ) : Bool :=
  let a := 153600 * (i + 1) + 7 * (i + 1) ^ 2
  (153600000 - 341 * i ^ 2) * (terms a 1536000 140 + a ^ 140) * Nat.factorial 55 ≤
    153600000 * terms a 1536000 55 * 1536000 ^ 85 * Nat.factorial 140

theorem checks_cut {s n : ℕ} (m : ℕ) (h : m ≤ n) (a : (List.range' s m).all check = true)
    (b : (List.range' (s + m) (n - m)).all check = true) : (List.range' s n).all check = true := by
  rw [← Nat.add_sub_cancel' h, ← List.range'_append_1, List.all_append, a, b, Bool.and_self]

theorem checks : (List.range' 200 472).all check = true := by
  iterate 15 refine checks_cut 30 (by decide) (by decide +kernel) ?_
  decide +kernel

theorem of_check {a i t u : ℕ} (hi : 341 * i ^ 2 ≤ 153600000) (ha : a ≤ 70 * 1536000)
    (t1 : E (140 + 1) (a / ((1536000 : ℕ) : ℝ)) = t / (((1536000 : ℕ) : ℝ) ^ 140 * (140 : ℕ).factorial))
    (t2 : E (55 + 1) (a / ((1536000 : ℕ) : ℝ)) = u / (((1536000 : ℕ) : ℝ) ^ 55 * (55 : ℕ).factorial))
    (c : (153600000 - 341 * i ^ 2) * (t + a ^ 140) * Nat.factorial 55 ≤ 153600000 * u * 1536000 ^ 85 * Nat.factorial 140) :
    1 - 0.341 * ((i / 10 : ℝ) ^ 2 / 1536) ≤ below (a / ((1536000 : ℕ) : ℝ)) 56 := by
  have c' := (Nat.cast_le (α := ℝ)).2 c
  clear c
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hi, Nat.cast_pow] at c'
  have x0 : (0 : ℝ) ≤ (a : ℝ) / ((1536000 : ℕ) : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have v := exp_le x0 (n := 140) (by
    have : (a : ℝ) ≤ 70 * 1536000 := by exact_mod_cast ha
    clear c' t1 t2
    push_cast; linarith)
  rw [E, sum_range_succ, ← E] at t1
  have v' : exp (a / ((1536000 : ℕ) : ℝ)) ≤ (t + (a : ℝ) ^ 140) / (((1536000 : ℕ) : ℝ) ^ 140 * (140 : ℕ).factorial) := by
    rw [add_div, ← t1, ← div_div, ← div_pow]
    exact v.trans (le_of_eq (by rw [mul_two, add_assoc]))
  have l : 1 - 0.341 * ((i / 10 : ℝ) ^ 2 / 1536) =
      (((153600000 : ℕ) : ℝ) - ((341 : ℕ) : ℝ) * (i : ℝ) ^ 2) / (153600000 : ℕ) := by push_cast; ring
  have l0 : (0 : ℝ) ≤ ((153600000 : ℕ) : ℝ) - ((341 : ℕ) : ℝ) * (i : ℝ) ^ 2 := sub_nonneg.2 (by exact_mod_cast hi)
  rw [below, exp_neg, le_inv_mul_iff₀ (exp_pos _), l, t2]
  refine (mul_le_mul_of_nonneg_right v' (div_nonneg l0 (Nat.cast_nonneg _))).trans ?_
  have f1 : (0 : ℝ) < (55 : ℕ).factorial := Nat.cast_pos.2 (Nat.factorial_pos _)
  have f2 : (0 : ℝ) < (140 : ℕ).factorial := Nat.cast_pos.2 (Nat.factorial_pos _)
  have d0 : (0 : ℝ) < ((1536000 : ℕ) : ℝ) := Nat.cast_pos.2 (by norm_num)
  have k0 : (0 : ℝ) < ((153600000 : ℕ) : ℝ) := Nat.cast_pos.2 (by norm_num)
  clear v v' t1 t2 l x0
  generalize ((1536000 : ℕ) : ℝ) = d at *
  generalize ((153600000 : ℕ) : ℝ) = k at *
  generalize (((55 : ℕ).factorial : ℕ) : ℝ) = f at *
  generalize (((140 : ℕ).factorial : ℕ) : ℝ) = g at *
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity), show d ^ 140 = d ^ 85 * d ^ 55 from pow_add d 85 55]
  have := mul_le_mul_of_nonneg_right c' (pow_pos d0 55).le
  calc _ = _ := by ring
    _ ≤ _ := this
    _ = _ := by ring

theorem on_grid {i : ℕ} (h0 : 200 ≤ i) (h1 : i < 672) :
    1 - 0.341 * ((i / 10 : ℝ) ^ 2 / 1536) ≤ below ((i + 1) / 10 + 0.7 * (((i + 1) / 10 : ℝ) ^ 2 / 1536)) 56 := by
  have hi : 341 * i ^ 2 ≤ 153600000 := by nlinarith
  have ha : 153600 * (i + 1) + 7 * (i + 1) ^ 2 ≤ 70 * 1536000 := by nlinarith
  rw [show ((i + 1) / 10 + 0.7 * (((i + 1) / 10 : ℝ) ^ 2 / 1536)) =
    ((153600 * (i + 1) + 7 * (i + 1) ^ 2 : ℕ) : ℝ) / ((1536000 : ℕ) : ℝ) by push_cast; ring]
  have c := List.all_eq_true.1 checks i (List.mem_range'_1.2 ⟨h0, by omega⟩)
  simp only [check, decide_eq_true_eq] at c
  exact of_check hi ha (terms_eq _ (by norm_num) 140) (terms_eq _ (by norm_num) 55) c

/-- **The tail.** -/
theorem tail {s : ℝ} (hs : 0 ≤ s) : 1 - 0.341 * (s ^ 2 / 1536) ≤ below (s + 0.7 * (s ^ 2 / 1536)) 56 := by
  have x0 : 0 ≤ s + 0.7 * (s ^ 2 / 1536) := by positivity
  rcases le_total s 20 with h | h
  · have x1 : s + 0.7 * (s ^ 2 / 1536) ≤ 1.01 * s := by nlinarith
    have u := exp_le x0 (n := 56) (by push_cast; linarith)
    have p : (s + 0.7 * (s ^ 2 / 1536)) ^ 56 / (56 : ℕ).factorial * 2 ≤ 0.341 * (s ^ 2 / 1536) := by
      have p1 := pow_le_pow_left₀ x0 x1 56
      have p2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs h 54) (sq_nonneg s)
      rw [mul_pow, show s ^ 56 = s ^ 2 * s ^ 54 from pow_add s 2 54] at p1
      generalize (s + 0.7 * (s ^ 2 / 1536)) ^ 56 = y at *
      generalize s ^ 2 * s ^ 54 = z at *
      have := sq_nonneg s
      norm_num [Nat.factorial] at *
      linarith
    have e1 : 1 ≤ exp (s + 0.7 * (s ^ 2 / 1536)) := one_le_exp x0
    have c0 : 0 ≤ 0.341 * (s ^ 2 / 1536) := by positivity
    rw [below, exp_neg, le_inv_mul_iff₀ (exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_right e1 c0]
  rcases le_or_gt 67.2 s with h' | h'
  · exact le_trans (by nlinarith) (mul_nonneg (exp_pos _).le (sum_nonneg fun _ _ => by positivity))
  have i0 : (⌊10 * s⌋₊ : ℝ) ≤ 10 * s := Nat.floor_le (by positivity)
  have i1 : 10 * s < ⌊10 * s⌋₊ + 1 := Nat.lt_floor_add_one _
  have g := on_grid (i := ⌊10 * s⌋₊) (Nat.le_floor (by push_cast; linarith)) ((Nat.floor_lt (by positivity)).2 (by
    push_cast; linarith))
  have n0 : (0 : ℝ) ≤ ⌊10 * s⌋₊ := Nat.cast_nonneg _
  generalize (⌊10 * s⌋₊ : ℝ) = i at *
  exact le_trans (by nlinarith) (g.trans (below_anti 56 x0 (by nlinarith)))
end LowerBounds.Aggregate.Sharp
