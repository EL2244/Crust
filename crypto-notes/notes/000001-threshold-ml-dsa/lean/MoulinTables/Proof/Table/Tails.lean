import MoulinTables.Proof.Table.Place

/-! # The total of the tilt, the far end and the lack -/
noncomputable section
namespace MoulinTables.Moment
open Common Common.Gauss Finset Real Classical
open MoulinCores (bits exp_le_bits bits_le_exp bits_natCast exp_sub_exp_le one_sub_sum_le_prod)
open scoped ENNReal
variable (r : Row)

theorem step_ge : 32990 ≤ r.step₁ ∧ 5498 ≤ r.step₂ := by cases r <;> norm_num [Row.step₁, Row.step₂, Row.k₁, Row.k₂, Row.n]
theorem step₁_pos : 0 < r.step₁ := by linarith [(step_ge r).1]
theorem step₂_pos : 0 < r.step₂ := by linarith [(step_ge r).2]
/-- `B²/2`. -/
def spread : ℝ := 3140 ^ 2 / (2 * r.v₁ * r.step₁ ^ 2)
theorem logRatio_eq (ν x : Pair) :
    logRatio r ν x = ∑ i, ratioAt r.v₁ r.step₁ (ν.1 i) (x.1 i) + ∑ i, ratioAt r.v₂ r.step₂ (ν.2 i) (x.2 i) := by
  simp only [logRatio, ratioAt, ← sum_div, sum_neg_distrib, sum_add_distrib, ← mul_sum]
  push_cast; ring
theorem exp_logRatio (ν x : Pair) (s : ℝ) : ENNReal.ofReal (exp (s * logRatio r ν x)) =
    (∏ i, .ofReal (exp (s * ratioAt r.v₁ r.step₁ (ν.1 i) (x.1 i)))) * ∏ i, .ofReal (exp (s * ratioAt r.v₂ r.step₂ (ν.2 i) (x.2 i))) := by
  rw [logRatio_eq, mul_add, mul_sum, mul_sum, exp_add, exp_sum, exp_sum, ENNReal.ofReal_mul (prod_nonneg fun _ _ => (exp_pos _).le),
    ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le]
theorem mean_table_prod (f : Fin (5 * 256) → ℤ → ℝ≥0∞) (g : Fin (6 * 256) → ℤ → ℝ≥0∞) :
    mean r.table (fun x => (∏ i, f i (x.1 i)) * ∏ i, g i (x.2 i)) =
      (∏ i, mean (Row.signed r.wideMasses) (f i)) * ∏ i, mean (Row.signed r.narrowMasses) (g i) := by
  rw [Row.table, mean_indep₂]
  simp only [mean_mul, mean_mul_const, mean_each_prod]

variable {r} {ν : Pair} (h : ShortShift ν)
include h
theorem sum_half_le : ∑ i, half r.v₁ r.step₁ (ν.1 i) + ∑ i, half r.v₂ r.step₂ (ν.2 i) ≤ spread r := by
  have h1 : ∑ i, (ν.1 i : ℝ) ^ 2 + 12 * ∑ i, (ν.2 i : ℝ) ^ 2 ≤ 3140 ^ 2 := by exact_mod_cast h.1
  have e : 2 * r.v₂ * r.step₂ ^ 2 = 2 * r.v₁ * r.step₁ ^ 2 / 12 := by
    cases r <;> norm_num [Row.step₁, Row.step₂, Row.k₁, Row.k₂, Row.n, Row.v₁, Row.v₂]
  have := (under_wide r).pos; have := step₁_pos r
  simp only [half, ← sum_div, spread, e]
  rw [div_div_eq_mul_div, ← add_div]; gcongr; linarith
theorem half_small : (∀ i, half r.v₁ r.step₁ (ν.1 i) ≤ 9 / 10 ^ 5) ∧ ∀ i, half r.v₂ r.step₂ (ν.2 i) ≤ 9 / 10 ^ 5 := by
  have sq {n : ℤ} (a : |n| ≤ (196 : ℕ)) : (n : ℝ) ^ 2 ≤ 196 ^ 2 := by
    have : |(n : ℝ)| ≤ 196 := by exact_mod_cast a
    rw [← sq_abs]; gcongr
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have := sq (size_le_iff_abs.1 h.2.1 i)
    refine (div_le_div_of_nonneg_right this (by have := (under_wide r).pos; positivity)).trans ?_
    cases r <;> norm_num [Row.step₁, Row.k₁, Row.k₂, Row.n, Row.v₁, Row.v₂]
  · have := sq (size_le_iff_abs.1 h.2.2 i)
    refine (div_le_div_of_nonneg_right this (by have := (under_narrow r).pos; positivity)).trans ?_
    cases r <;> norm_num [Row.step₂, Row.k₂, Row.n, Row.v₂]
/-- The moments of the log-ratio lie under those of a normal value with mean `-B²/2` and variance `B²`. -/
theorem table_mgf {s : ℝ} (hs : 0 ≤ s * (s - 1)) :
    mean r.table (fun x => .ofReal (exp (s * logRatio r ν x))) ≤ .ofReal (exp (s * (s - 1) * spread r)) := by
  simp only [exp_logRatio]
  rw [mean_table_prod r (fun i x => .ofReal (exp (s * ratioAt r.v₁ r.step₁ (ν.1 i) x))) fun i x => .ofReal (exp (s * ratioAt r.v₂ r.step₂ (ν.2 i) x))]
  refine (mul_le_mul' (prod_le_prod' fun i _ => (under_wide r).mgf (step₁_pos r) _ s)
    (prod_le_prod' fun i _ => (under_narrow r).mgf (step₂_pos r) _ s)).trans ?_
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le,
    ← ENNReal.ofReal_mul (prod_nonneg fun _ _ => (exp_pos _).le), ← exp_sum, ← exp_sum, ← exp_add, ← mul_sum, ← mul_sum, ← mul_add]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (mul_le_mul_of_nonneg_left (sum_half_le h) hs))
omit h

theorem level_mem (r : Row) : let l : ℝ := match r with | .three => 0.53212 | .twoSmall => 0.564666 | _ => 0.531538
    l ≤ r.level ∧ r.level ≤ l + 0.000002 := by
  have a : 1.63299316 ≤ √(8 / 3 : ℝ) ∧ √(8 / 3 : ℝ) ≤ 1.63299317 := ⟨le_sqrt_of_sq_le (by norm_num), sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩⟩
  have b : 1.5055453 ≤ √(6.8 / 3 : ℝ) ∧ √(6.8 / 3 : ℝ) ≤ 1.50554531 := ⟨le_sqrt_of_sq_le (by norm_num), sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩⟩
  cases r <;> simp only [Row.level, Row.v₁, Row.v₂, Row.step₁, Row.k₁, Row.k₂, Row.n] <;>
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)] <;> generalize √(8 / 3 : ℝ) = x at * <;>
    generalize √(6.8 / 3 : ℝ) = y at * <;> norm_num <;> constructor <;> linarith [a.1, a.2, b.1, b.2]
theorem bits_fourteen : bits 14 = 1 / 16384 := by have := bits_natCast 14; norm_num at this ⊢; exact this

theorem far_bits (r : Row) : bits r.farBits ≤ bits 160 :=
  rpow_le_rpow_of_exponent_le one_le_two (by cases r <;> norm_num [Row.farBits])

variable {ω₀ : ℝ} (hω : ω₀ ≤ r.mostWide)
include hω
theorem farEnd_nonneg : 0 ≤ r.farEnd ω₀ := by
  have l := level_mem r
  cases r <;> norm_num [Row.farEnd, Row.top, Row.circle, Row.cells, Row.k₀, Row.mostWide, Row.v₁, Row.v₂, Row.step₁, Row.k₁, Row.k₂, Row.n,
    bits_fourteen] at l hω ⊢ <;> linarith [l.2]
include h
/-- The chance of the far end. -/
theorem far_le : r.table.toOuterMeasure {x | logRatio r ν x < -r.farEnd ω₀} ≤ .ofReal (bits r.farBits) := by
  set l : ℝ := match r with | .twoSmall => 242 | .three => 256 | .two => 463 | .twoFine => 545 with hl
  have l0 : 0 ≤ l := by cases r <;> norm_num [hl]
  have m := table_mgf (r := r) h (s := -l) (by nlinarith)
  have c := chernoff r.table (fun x => -logRatio r ν x) (T := r.farEnd ω₀) l0 (by simpa only [mul_neg, neg_mul] using m)
  rw [← mean_ind]
  refine (mean_ind_mono _ fun x _ hx => by linarith).trans (c.trans (ENNReal.ofReal_le_ofReal (exp_le_bits (by cases r <;> norm_num [Row.farBits]) ?_)))
  have lv := level_mem r
  cases r <;> norm_num [hl, Row.farBits, spread, Row.farEnd, Row.top, Row.circle, Row.cells, Row.k₀, Row.mostWide, Row.v₁, Row.v₂, Row.step₁, Row.k₁, Row.k₂,
    Row.n, bits_fourteen] at lv hω ⊢ <;> linarith [lv.2]
omit h hω

theorem lack_numbers {u a b : ℝ} (hu : 149 ≤ u) (ha : a ≤ 4.9 - 47.2034 ∧ (u < 158 → a ≤ 4.75 - 47.2034)) (ha' : a ≤ 4.81 - 47.2034 ∨ b ≤ -9 - 47.2034)
    (hb : b ≤ -1.75 - 47.2034) : exp a / u + exp b + bits 160 ≤ bits 68.1 := by
  have e := exp_le_bits (x := 68.1) (y := -47.2034) (by norm_num) (by norm_num)
  have p := exp_pos (-47.2034 : ℝ)
  have t : exp 1 ^ 5 ≤ 2.7182818286 ^ 5 := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 5
  have big {x y c : ℝ} (hx : 0 ≤ x) (hc : 148.414 ≤ c * (1 + x + x ^ 2 / 2)) (c0 : 0 ≤ c) (hy : y ≤ 5 - x - 47.2034) : exp y ≤ c * exp (-47.2034) := by
    have q := quadratic_le_exp_of_nonneg hx
    have s : exp (5 - x) * exp x = exp 1 ^ 5 := by rw [← exp_add, ← Real.exp_nat_mul]; norm_num
    have : exp (5 - x) ≤ c := le_of_mul_le_mul_right (by rw [s]; nlinarith) (exp_pos x)
    calc exp y ≤ exp (5 - x + -47.2034) := exp_le_exp.2 (by linarith)
      _ ≤ _ := by rw [exp_add]; gcongr
  have small {x y c : ℝ} (hx : 0 ≤ x) (hc : 1 ≤ c * (1 + x + x ^ 2 / 2 + x ^ 3 / 6)) (c0 : 0 ≤ c) (hy : y ≤ -x - 47.2034) :
      exp y ≤ c * exp (-47.2034) := by
    have q := sum_le_exp_of_nonneg hx 4
    simp only [sum_range_succ, sum_range_zero, Nat.factorial] at q
    have : exp (-x) ≤ c := by rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]; norm_num at q; nlinarith
    calc exp y ≤ exp (-x + -47.2034) := exp_le_exp.2 (by linarith)
      _ ≤ _ := by rw [exp_add]; gcongr
  have h3 := (bits_le_exp (x := 160) (y := -30 - 47.2034) (by norm_num) (by norm_num)).trans
    (small (x := 30) (c := 0.001) (by norm_num) (by norm_num) (by norm_num) le_rfl)
  have h2 := small (x := 1.75) (c := 0.194) (by norm_num) (by norm_num) (by norm_num) hb
  by_cases h : u < 158
  · have := big (x := 0.25) (c := 116) (by norm_num) (by norm_num) (by norm_num) (by linarith [ha.2 h] : a ≤ _)
    have h4 : exp a / u ≤ 0.78 * exp (-47.2034) := by rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  rcases ha' with k | k
  · have := big (x := 0.19) (c := 123) (by norm_num) (by norm_num) (by norm_num) (by linarith : a ≤ _)
    have h4 : exp a / u ≤ 0.78 * exp (-47.2034) := by rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  · have := big (x := 0.1) (c := 135) (by norm_num) (by norm_num) (by norm_num) (by linarith [ha.1] : a ≤ _)
    have h4 : exp a / u ≤ 0.86 * exp (-47.2034) := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have := small (x := 9) (c := 0.01) (by norm_num) (by norm_num) (by norm_num) k
    linarith

include h hω
/-- The lack. -/
theorem lack_le : lack r ν ω₀ ≤ .ofReal (bits 68.1) := by
  set u : ℝ := match r with | .twoSmall => 149 | _ => 158 with hu
  set s : ℝ := match r with | .three => 170 | .twoSmall => 161 | _ => 183 with hs
  have u0 : 149 ≤ u := by cases r <;> norm_num [hu]
  have s0 : 0 ≤ s := by cases r <;> norm_num [hs]
  set a := r.level - bits 14 with ha
  have m1 := table_mgf (r := r) h (s := u + 1) (by nlinarith)
  have m2 := table_mgf (r := r) h (s := s + 1) (by nlinarith)
  have c1 : 0 ≤ exp (-1 - u * a) / u := by positivity
  calc lack r ν ω₀ ≤ mean r.table fun x => .ofReal (exp (-1 - u * a) / u) * .ofReal (exp ((u + 1) * logRatio r ν x)) +
        .ofReal (exp (-(s * r.topEnd))) * .ofReal (exp ((s + 1) * logRatio r ν x)) + ind (logRatio r ν x < -r.farEnd ω₀) := by
        refine mean_mono _ fun x _ => ?_
        rw [add_assoc, ← ENNReal.ofReal_mul c1, ← ENNReal.ofReal_mul (exp_pos _).le]
        refine add_le_add (ENNReal.ofReal_le_ofReal (exp_sub_exp_le (by linarith) _ _)) ?_
        split_ifs with hx
        · exact zero_le
        · by_cases hf : logRatio r ν x < -r.farEnd ω₀
          · rw [ind_pos hf]
            exact le_add_left (ENNReal.ofReal_le_one.2 (exp_le_one_iff.2 (by linarith [farEnd_nonneg hω])))
          · have : r.topEnd < logRatio r ν x := not_le.1 fun e => hx ⟨not_lt.1 hf, e⟩
            refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
            rw [← exp_add]; exact exp_le_exp.2 (by nlinarith)
    _ ≤ .ofReal (exp (-1 - u * a) / u) * .ofReal (exp ((u + 1) * (u + 1 - 1) * spread r)) +
        .ofReal (exp (-(s * r.topEnd))) * .ofReal (exp ((s + 1) * (s + 1 - 1) * spread r)) + .ofReal (bits 160) := by
        rw [mean_add, mean_add, mean_mul, mean_mul, mean_ind]
        gcongr
        exact (far_le h hω).trans (ENNReal.ofReal_le_ofReal (far_bits r))
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul c1, ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (MoulinCores.bits_pos _).le, div_mul_eq_mul_div, ← exp_add, ← exp_add]
        have lv := level_mem r
        refine ENNReal.ofReal_le_ofReal (lack_numbers u0 ⟨?_, fun k => ?_⟩ ?_ ?_) <;>
        cases r <;> norm_num [hu, hs, ha, spread, Row.topEnd, Row.circle, Row.cells, Row.k₀, Row.v₁, Row.v₂, Row.step₁, Row.k₁, Row.k₂, Row.n,
          bits_fourteen] at lv ⊢ <;> first | linarith [lv.1] | (norm_num [hu] at k; done) | (left; linarith [lv.1]) | (right; linarith [lv.1])

end MoulinTables.Moment
