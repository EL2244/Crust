import QuantumRewinding.ScalarEstimates
/-! Scalar part of Dephase: the sine window. -/
open Finset Real
noncomputable section
namespace QuantumRewinding

/-- μ_j = √(2/n) sin(πj/n). -/
def win (n j : ℕ) : ℝ := √(2 / n) * sin (π * j / n)
/-- exp(ix). -/
def cis (x : ℝ) : ℂ := Complex.exp (x * Complex.I)
theorem cis_norm (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I x
theorem cis_add (x y : ℝ) : cis (x + y) = cis x * cis y := by
  simp only [cis, ← Complex.exp_add]; congr 1; push_cast; ring
theorem cis_pow (x : ℝ) (j : ℕ) : cis x ^ j = cis (j * x) := by
  simp only [cis, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
theorem cis_eq (x : ℝ) : cis x = (cos x : ℂ) + Complex.I * (sin x : ℂ) := by
  rw [cis, Complex.exp_mul_I]; push_cast; ring
theorem one_sub_cis (x : ℝ) : ‖1 - cis x‖ ^ 2 = 2 - 2 * cos x := by
  rw [Complex.sq_norm, Complex.normSq_apply, cis_eq]
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  nlinarith [sin_sq_add_cos_sq x]

theorem parseval {n : ℕ} {w : ℂ} (hw : IsPrimitiveRoot w n) (h1 : ‖w‖ = 1) (a : ℕ → ℂ) :
    ∑ g ∈ range n, ‖∑ j ∈ range n, a j * (w ^ g) ^ j‖ ^ 2 = n * ∑ j ∈ range n, ‖a j‖ ^ 2 := by
  have w0 : w ≠ 0 := fun e => by simp [e] at h1
  have cw : starRingEnd ℂ w = w⁻¹ := (Complex.inv_eq_conj h1).symm
  have orth : ∀ j ∈ range n, ∀ k ∈ range n,
      ∑ g ∈ range n, (w ^ j * w⁻¹ ^ k) ^ g = if j = k then (n : ℂ) else 0 := fun j hj k hk => by
    split_ifs with e
    · subst e; simp [w0]
    · have x1 : (w ^ j * w⁻¹ ^ k) ^ n = 1 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j, mul_comm k, pow_mul, pow_mul, inv_pow, hw.pow_eq_one]; simp
      have ne : w ^ j * w⁻¹ ^ k - 1 ≠ 0 := fun z => e (hw.pow_inj (mem_range.1 hj) (mem_range.1 hk) (by
        rw [sub_eq_zero, inv_pow, mul_inv_eq_one₀ (pow_ne_zero _ w0)] at z; exact z))
      have := geom_sum_mul (w ^ j * w⁻¹ ^ k) n
      rw [x1, sub_self] at this
      exact (mul_eq_zero.1 this).resolve_right ne
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj', map_sum, map_mul, map_pow, cw, sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm, sum_congr rfl (g := fun k => a j * starRingEnd ℂ (a k) * if j = k then (n : ℂ) else 0)
    fun k hk => ?_]
  · simp [mem_range.1 hj, mul_comm]
  · rw [← orth j hj k hk, mul_sum]
    exact sum_congr rfl fun g _ => by rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]; ring

theorem sin_pi_div {n : ℕ} (hn : 2 ≤ n) : 0 < sin (2 * (π / (2 * n))) := by
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have e : 2 * (π / (2 * n)) = π / n := by field_simp
  rw [e]
  exact sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self pi_pos (by linarith))
theorem win_zero (n : ℕ) : win n 0 = 0 := by simp [win]
theorem win_top {n : ℕ} (hn : 2 ≤ n) : win n n = 0 := by
  have n0 : (n : ℝ) ≠ 0 := by positivity
  rw [win, mul_div_assoc, div_self n0]; simp
theorem shift_sum {M : Type} [AddCommGroup M] {n : ℕ} (t : ℕ → M) (h0 : t 0 = 0) (hn : t n = 0) :
    ∑ j ∈ range n, t (j + 1) = ∑ j ∈ range n, t j := by
  have a := sum_range_succ t n
  rw [sum_range_succ', h0, hn] at a
  simpa using a
theorem win_sq {n : ℕ} (hn : 2 ≤ n) : ∑ j ∈ range n, win n j ^ 2 = 1 := by
  have n0 : (0 : ℝ) < n := by positivity
  have s := sin_pi_div hn
  have c := ssum_closed n (π / (2 * n))
  have e : (4 * (n : ℝ) + 2) * (π / (2 * n)) = 2 * (π / (2 * n)) + 2 * π := by field_simp; ring
  rw [e, sin_add_two_pi] at c
  have c2 : ssum n (π / (2 * n)) = n / 2 := mul_left_cancel₀ s.ne' (by linarith)
  rw [← shift_sum (fun j => win n j ^ 2) (by simp [win_zero]) (by simp [win_top hn])]
  simp only [win, mul_pow, sq_sqrt (show (0 : ℝ) ≤ 2 / n by positivity), ← mul_sum]
  have : ∑ j ∈ range n, sin (π * ((j + 1 : ℕ) : ℝ) / n) ^ 2 = ssum n (π / (2 * n)) :=
    sum_congr rfl fun j _ => by congr 2; field_simp
  rw [this, c2]; field_simp
theorem csum_closed (n : ℕ) (x : ℝ) :
    4 * sin (2 * x) * ∑ j ∈ range n, cos ((2 * j + 1) * x) ^ 2 = 2 * n * sin (2 * x) + sin (4 * n * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    set y := (2 * (n : ℝ) + 1) * x with hy
    have e1 : 4 * (n : ℝ) * x = 2 * y - 2 * x := by rw [hy]; ring
    have e2 : 4 * ((n + 1 : ℕ) : ℝ) * x = 2 * y + 2 * x := by rw [hy]; push_cast; ring
    rw [e1, e2, sin_sub, sin_add, cos_two_mul y]
    push_cast; ring
/-- Σ (μ_(j+1) − μ_j)² = 4 sin²(π/2n). -/
theorem win_diff {n : ℕ} (hn : 2 ≤ n) :
    ∑ j ∈ range n, (win n (j + 1) - win n j) ^ 2 = 4 * sin (π / (2 * n)) ^ 2 := by
  have n0 : (0 : ℝ) < n := by positivity
  have s := sin_pi_div hn
  have c := csum_closed n (π / (2 * n))
  have e : 4 * (n : ℝ) * (π / (2 * n)) = 2 * π := by field_simp; ring
  rw [e, sin_two_pi] at c
  have c2 : ∑ j ∈ range n, cos ((2 * j + 1) * (π / (2 * n))) ^ 2 = n / 2 := mul_left_cancel₀ s.ne' (by linarith)
  have t : ∀ j : ℕ, (win n (j + 1) - win n j) ^ 2
      = 2 / n * (4 * sin (π / (2 * n)) ^ 2) * cos ((2 * j + 1) * (π / (2 * n))) ^ 2 := fun j => by
    have e1 : π * ((j + 1 : ℕ) : ℝ) / n = (2 * j + 1) * (π / (2 * n)) + π / (2 * n) := by push_cast; field_simp; ring
    have e2 : π * (j : ℝ) / n = (2 * j + 1) * (π / (2 * n)) - π / (2 * n) := by field_simp; ring
    rw [win, win, ← mul_sub, mul_pow, sq_sqrt (show (0 : ℝ) ≤ 2 / n by positivity), e1, e2, sin_add, sin_sub]
    ring
  simp only [t, ← mul_sum, c2]; field_simp

/-- exp(−2πi/n). -/
def root (n : ℕ) : ℂ := cis (-(2 * π / n))
theorem root_prim {n : ℕ} (hn : 2 ≤ n) : IsPrimitiveRoot (root n) n := by
  have := (Complex.isPrimitiveRoot_exp n (by omega)).inv
  rw [← Complex.exp_neg] at this
  convert this using 1
  rw [root, cis]; congr 1; push_cast; ring
/-- Amplitude of the outcome g on the eigenvalue exp(2iθ), up to the factor n^(-1/2). -/
def amp1 (n : ℕ) (θ : ℝ) (g : ℕ) : ℂ := ∑ j ∈ range n, (win n j * cis ((2 * j + 1) * θ)) * (root n ^ g) ^ j
theorem amp1_sum {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) : ∑ g ∈ range n, ‖amp1 n θ g‖ ^ 2 = n := by
  simp only [amp1, parseval (root_prim hn) (cis_norm _), norm_mul, cis_norm, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, win_sq hn]
theorem amp1_var {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) :
    ∑ g ∈ range n, ‖amp1 n θ g‖ ^ 2 * (sin (π * g / n) ^ 2 - sin θ ^ 2) ^ 2 ≤ n * (π / (2 * n)) ^ 2 := by
  have n0 : (0 : ℝ) < n := by positivity
  have P := parseval (root_prim hn) (cis_norm _) fun j => ((win n (j + 1) - win n j : ℝ) : ℂ) * cis ((2 * j + 3) * θ)
  simp only [norm_mul, cis_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, win_diff hn] at P
  have key : ∀ g : ℕ, ‖amp1 n θ g‖ ^ 2 * (sin (π * g / n) ^ 2 - sin θ ^ 2) ^ 2 ≤
      ‖∑ j ∈ range n, ((win n (j + 1) - win n j : ℝ) : ℂ) * cis ((2 * j + 3) * θ) * (root n ^ g) ^ j‖ ^ 2 / 4 := by
    intro g
    have s := shift_sum (n := n) (fun j : ℕ => (win n j * cis ((2 * j + 1) * θ)) * (root n ^ g) ^ j)
      (by simp [win_zero]) (by simp [win_top hn])
    have e : amp1 n θ g * (1 - cis (2 * θ) * root n ^ g) = root n ^ g *
        ∑ j ∈ range n, ((win n (j + 1) - win n j : ℝ) : ℂ) * cis ((2 * j + 3) * θ) * (root n ^ g) ^ j := by
      rw [mul_sub, mul_one]
      nth_rw 1 [amp1]
      rw [← s, amp1, sum_mul, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      have a1 : (2 * ((j + 1 : ℕ) : ℝ) + 1) * θ = (2 * j + 1) * θ + 2 * θ := by push_cast; ring
      have a2 : (2 * (j : ℝ) + 3) * θ = (2 * j + 1) * θ + 2 * θ := by ring
      rw [a1, a2, cis_add]; push_cast; ring
    have r : root n ^ g = cis (-(2 * (π * g / n))) := by rw [root, cis_pow]; congr 1; ring
    have e2 := congrArg (fun z => ‖z‖ ^ 2) e
    simp only [norm_mul, mul_pow] at e2
    rw [show ‖root n ^ g‖ = 1 by rw [r, cis_norm], one_pow, one_mul] at e2
    rw [← e2, r, ← cis_add, one_sub_cis, mul_div_assoc (‖amp1 n θ g‖ ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [← sub_eq_add_neg, cos_sub, sin_sq_eq_half_sub, sin_sq_eq_half_sub]
    nlinarith [sin_sq_add_cos_sq (2 * θ), sin_sq_add_cos_sq (2 * (π * g / n)),
      sq_nonneg (sin (2 * θ) - sin (2 * (π * g / n)))]
  refine (sum_le_sum fun g _ => key g).trans ?_
  rw [← sum_div, P]
  have : sin (π / (2 * n)) ^ 2 ≤ (π / (2 * n)) ^ 2 := sin_sq_le_sq
  nlinarith

end QuantumRewinding
