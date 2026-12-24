import LatticeFold.Extraction
/-! Rerunning the prover until it has been accepted many times. -/
open Finset QuantumRewinding
noncomputable section
namespace LatticeFold
open Classical Sets Run

/-- Pr[Bin(M, e) ≥ j]: the chance that M independent runs, each accepted with probability e, have a j-th acceptance. -/
def kept (M j : ℕ) (e : ℝ) : ℝ := ∑ i ∈ range (M + 1), if j ≤ i then e ^ i * (1 - e) ^ (M - i) * M.choose i else 0
/-- M_s = ⌈1.05·2¹⁶/s⌉. -/
def tries (s : ℝ) : ℕ := ⌈1.05 * 2 ^ 16 / s⌉₊
/-- The chance that a run is kept, given the keys. -/
def keptAt (s e : ℝ) : ℝ := kept (tries s) (2 ^ 16) e

variable {M j : ℕ} {e t s : ℝ}
theorem tilt (M : ℕ) (e t : ℝ) : ∑ i ∈ range (M + 1), t ^ i * (e ^ i * (1 - e) ^ (M - i) * M.choose i) = (1 + e * (t - 1)) ^ M := by
  rw [show 1 + e * (t - 1) = t * e + (1 - e) by ring, add_pow]
  exact sum_congr rfl fun i _ => by rw [mul_pow]; ring
theorem term_nn (e0 : 0 ≤ e) (e1 : e ≤ 1) (i : ℕ) : 0 ≤ e ^ i * (1 - e) ^ (M - i) * M.choose i := by
  have := sub_nonneg.2 e1; positivity
theorem kept_nn (e0 : 0 ≤ e) (e1 : e ≤ 1) : 0 ≤ kept M j e :=
  sum_nonneg fun i _ => by split_ifs; exacts [term_nn e0 e1 i, le_rfl]
theorem kept_rest (M j : ℕ) (e : ℝ) :
    1 - kept M j e = ∑ i ∈ range (M + 1), if j ≤ i then 0 else e ^ i * (1 - e) ^ (M - i) * M.choose i := by
  have := tilt M e 1
  simp only [one_pow, one_mul, sub_self, mul_zero, add_zero] at this
  rw [sub_eq_iff_eq_add, kept, ← sum_add_distrib]
  refine this.symm.trans ?_
  exact sum_congr rfl fun i _ => by split_ifs <;> simp
theorem kept_le (e0 : 0 ≤ e) (e1 : e ≤ 1) : kept M j e ≤ 1 :=
  sub_nonneg.1 ((kept_rest M j e).symm ▸ sum_nonneg fun i _ => by split_ifs; exacts [le_rfl, term_nn e0 e1 i])
theorem pow_exp (x : ℝ) (h : 0 ≤ 1 + x) (M : ℕ) : (1 + x) ^ M ≤ Real.exp (M * x) := by
  rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ h (by linarith [Real.add_one_le_exp x]) M
theorem low_tail (e0 : 0 ≤ e) (e1 : e ≤ 1) (t0 : 0 < t) (t1 : t ≤ 1) :
    t ^ j * (1 - kept M j e) ≤ Real.exp (M * (e * (t - 1))) := by
  refine le_trans ?_ (pow_exp _ (by nlinarith) M)
  rw [kept_rest, mul_sum, ← tilt]
  refine sum_le_sum fun i _ => ?_
  have := term_nn (M := M) e0 e1 i
  split_ifs with k
  · rw [mul_zero]; positivity
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one t0.le t1 (not_le.1 k).le) this
theorem high_tail (e0 : 0 ≤ e) (e1 : e ≤ 1) (t1 : 1 ≤ t) (j0 : 0 < j) :
    t ^ j * kept M j e ≤ e * t * M * Real.exp (M * (e * (t - 1))) := by
  have a1 : 1 ≤ 1 + e * (t - 1) := by nlinarith
  have a : t ^ j * kept M j e ≤ (1 + e * (t - 1)) ^ M - (1 - e) ^ M := by
    rw [le_sub_iff_add_le, ← tilt, kept, mul_sum, sum_range_succ', sum_range_succ', if_neg (by omega)]
    simp only [mul_zero, add_zero, pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    refine add_le_add (sum_le_sum fun i _ => ?_) le_rfl
    have := term_nn (M := M) e0 e1 (i + 1)
    split_ifs with k
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ t1 k) this
    · rw [mul_zero]; positivity
  have b := (le_abs_self _).trans (abs_pow_sub_pow_le (1 + e * (t - 1)) (1 - e) M)
  rw [show 1 + e * (t - 1) - (1 - e) = e * t by ring, abs_of_nonneg (by positivity), abs_of_nonneg (by linarith),
    abs_of_nonneg (by linarith), max_eq_left (by linarith)] at b
  exact a.trans (b.trans (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ a1 (Nat.sub_le M 1)).trans
    (pow_exp _ (by linarith) M)) (by positivity)))

theorem keptAt_high (s0 : 0 < s) (es : s ≤ e) (e1 : e ≤ 1) : 401 / 402 ≤ keptAt s e := by
  have a := low_tail (M := tries s) (j := 2 ^ 16) (s0.le.trans es) e1 (t := 20 / 21) (by norm_num) (by norm_num)
  have m : 1.05 * 2 ^ 16 ≤ tries s * e :=
    ((div_le_iff₀ s0).1 (Nat.le_ceil _)).trans (mul_le_mul_of_nonneg_left es (Nat.cast_nonneg _))
  have b : Real.exp (-0.049) ≤ 20 / 21 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.049 by norm_num)]
  have c := pow_le_pow_left₀ (Real.exp_pos _).le b (2 ^ 16)
  rw [← Real.exp_nat_mul] at c
  generalize (20 / 21 : ℝ) ^ 2 ^ 16 = z at a c
  have d := (mul_le_mul_of_nonneg_right c (sub_nonneg.2 (kept_le (M := tries s) (j := 2 ^ 16) (s0.le.trans es) e1))).trans a
  rw [← le_div_iff₀' (Real.exp_pos _), ← Real.exp_sub] at d
  have f : Real.exp (-65) ≤ 1 / 402 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 65 by norm_num)]
  have := d.trans ((Real.exp_le_exp.2 (by push_cast; nlinarith)).trans f)
  unfold keptAt; linarith
theorem keptAt_low (s0 : 0 < s) (s1 : s ≤ 1) (e0 : 0 ≤ e) (es : 1.11 * e ≤ s) : keptAt s e / e ≤ 1 / 2 ^ 80 / s := by
  rcases e0.eq_or_lt with rfl | ep
  · rw [div_zero]; positivity
  have a := high_tail (M := tries s) (j := 2 ^ 16) e0 (by linarith) (t := 1.05) (by norm_num) (by norm_num)
  have m : (tries s : ℝ) * s ≤ 1.05 * 2 ^ 16 + 1 := by
    have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (show 0 ≤ 1.05 * 2 ^ 16 / s by positivity)).le s0.le
    rw [add_mul, div_mul_cancel₀ _ s0.ne'] at this
    unfold tries; linarith
  have m' : (tries s : ℝ) * e ≤ 61995 := by nlinarith [Nat.cast_nonneg (α := ℝ) (tries s)]
  have b : Real.exp (2 / 41) ≤ 1.05 := by
    rw [← Real.le_log_iff_exp_le (by norm_num)]
    have := Real.le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 0.05 by norm_num)
    norm_num at this ⊢; exact this
  have c := pow_le_pow_left₀ (Real.exp_pos _).le b (2 ^ 16)
  rw [← Real.exp_nat_mul] at c
  generalize (1.05 : ℝ) ^ 2 ^ 16 = z at a c
  have d := (mul_le_mul_of_nonneg_right c (kept_nn (M := tries s) (j := 2 ^ 16) e0 (by linarith))).trans a
  rw [← le_div_iff₀' (Real.exp_pos _), mul_div_assoc, ← Real.exp_sub] at d
  have f : Real.exp (-97) ≤ 1 / 2 ^ 97 := by
    rw [Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (by positivity) ((pow_le_pow_left₀ (by norm_num)
      (show 2 ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]) 97).trans_eq ?_)
    rw [← Real.exp_nat_mul]; norm_num
  have g := d.trans (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 (by push_cast; nlinarith)).trans f) (by positivity))
  rw [div_le_div_iff₀ ep s0]
  unfold keptAt
  nlinarith [mul_le_mul_of_nonneg_right g s0.le, mul_le_mul_of_nonneg_left m e0]

variable {K : Type} [Fintype K] {w : K → ℝ} {f : K → ℝ} {b : ℝ}
theorem admissible_core (l : Law w) (f1 : ∀ κ, 0 ≤ f κ ∧ f κ ≤ 1) (b0 : 0 < b) (hb : b ≤ mean w f) :
    ∃ s, b / 2 ≤ s ∧ s ≤ 1 ∧ b / (2.01 * Real.log (2 / b)) ≤ s * mean w fun κ => keptAt s (f κ) := by
  have b1 : b ≤ 1 := hb.trans (l.le fun κ => (f1 κ).2)
  have h1 : b / 2 ≤ 1 := by linarith
  have L0 : 0 < Real.log (2 / b) := Real.log_pos (by rw [lt_div_iff₀ b0]; linarith)
  by_contra! k
  set c := b / (2.005 * Real.log (2 / b)) with hc
  let ind : K → ℝ → ℝ := fun κ => Set.indicator {x | x ≤ f κ} fun _ => 1
  have anti : ∀ κ, Antitone (ind κ) := fun κ x y h => by
    simp only [ind, Set.indicator_apply, Set.mem_setOf_eq]
    split_ifs with p q <;> first | linarith | exact absurd (h.trans p) q
  have ii : ∀ κ, IntervalIntegrable (fun x => w κ * ind κ x) MeasureTheory.volume (b / 2) 1 := fun κ =>
    ((anti κ).intervalIntegrable).const_mul _
  have a : ∀ κ, f κ ≤ b / 2 + ∫ x in (b / 2)..1, ind κ x := fun κ => by
    rcases le_total (f κ) (b / 2) with p | p
    · exact p.trans (le_add_of_nonneg_right (intervalIntegral.integral_nonneg h1 fun x _ =>
        Set.indicator_nonneg (fun _ _ => zero_le_one) x))
    · rw [intervalIntegral.integral_indicator ⟨p, (f1 κ).2⟩]; simp
  have d := hb.trans (l.mono a)
  rw [mean_add, l.const, mean] at d
  simp only [← intervalIntegral.integral_const_mul] at d
  rw [← intervalIntegral.integral_finsetSum fun κ _ => ii κ] at d
  have i2 : IntervalIntegrable (fun x : ℝ => c * x⁻¹) MeasureTheory.volume (b / 2) 1 :=
    (intervalIntegral.intervalIntegrable_inv (f := fun x => x) (fun x hx => by
      rw [Set.uIcc_of_le h1] at hx; exact ne_of_gt (by linarith [hx.1])) continuousOn_id).const_mul c
  have i1 : IntervalIntegrable (fun x => ∑ κ, w κ * ind κ x) MeasureTheory.volume (b / 2) 1 := by
    have := IntervalIntegrable.sum univ fun κ _ => ii κ
    rwa [Finset.sum_fn] at this
  have g := intervalIntegral.integral_mono_on h1 i1 i2 fun x hx => by
    have x0 : 0 < x := by linarith [hx.1]
    have p : 401 / 402 * ∑ κ, w κ * ind κ x ≤ mean w fun κ => keptAt x (f κ) := by
      rw [← mean, ← mean_mul]
      refine l.mono fun κ => ?_
      simp only [ind, Set.indicator_apply, Set.mem_setOf_eq]
      split_ifs with p
      · simpa using keptAt_high x0 p (f1 κ).2
      · rw [mul_zero]; exact kept_nn (f1 κ).1 (f1 κ).2
    have q := (mul_le_mul_of_nonneg_left p x0.le).trans (k x hx.1 hx.2).le
    rw [← div_eq_mul_inv, le_div_iff₀ x0, show c = 402 / 401 * (b / (2.01 * Real.log (2 / b))) by rw [hc]; field_simp; norm_num]
    linarith
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos (by linarith) one_pos, one_div_div,
    show c * Real.log (2 / b) = 200 / 401 * b by rw [hc]; field_simp; norm_num] at g
  have := d.trans (add_le_add le_rfl g)
  linarith
theorem mass_le (l : Law w) (f1 : ∀ κ, 0 ≤ f κ ∧ f κ ≤ 1) (s0 : 0 < s) (s1 : s ≤ 1)
    (hP : 1 / 2 ^ 73 ≤ mean w fun κ => keptAt s (f κ)) :
    ∑ κ, w κ * (keptAt s (f κ) / f κ) ≤ 1.12 / s * mean w fun κ => keptAt s (f κ) := by
  have a : mean w (fun κ => keptAt s (f κ) / f κ) ≤ mean w fun κ => 1.11 / s * keptAt s (f κ) + 1 / 2 ^ 80 / s :=
    l.mono fun κ => by
      have n : 0 ≤ keptAt s (f κ) := kept_nn (f1 κ).1 (f1 κ).2
      rcases le_total (1.11 * f κ) s with p | p
      · exact (keptAt_low s0 s1 (f1 κ).1 p).trans (le_add_of_nonneg_left (by positivity))
      · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) s0]; nlinarith
  rw [mean_add, mean_mul, l.const] at a
  refine a.trans ?_
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) s0.le
theorem admissible_big (b0 : 1 / 2 ^ 64 ≤ b) (b1 : b ≤ 1) {P : ℝ} (s1 : s ≤ 1) (P0 : 0 ≤ P)
    (h : b / (2.01 * Real.log (2 / b)) ≤ s * P) : 1 / 2 ^ 73 ≤ P := by
  have bp : 0 < b := lt_of_lt_of_le (by positivity) b0
  have L0 : 0 < Real.log (2 / b) := Real.log_pos (by rw [lt_div_iff₀ bp]; linarith)
  have L1 : Real.log (2 / b) ≤ 65 := by
    refine (Real.log_le_log (by positivity) (show 2 / b ≤ 2 ^ 65 by rw [div_le_iff₀ bp]; linarith)).trans ?_
    rw [Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
  rw [div_le_iff₀ (by positivity)] at h
  nlinarith [mul_le_mul (mul_le_of_le_one_left P0 s1) L1 L0.le P0]
end LatticeFold
