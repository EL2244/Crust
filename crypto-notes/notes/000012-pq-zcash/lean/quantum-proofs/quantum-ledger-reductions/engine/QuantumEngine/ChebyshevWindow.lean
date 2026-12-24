import QuantumRewinding.SineWindow
/-! Scalar facts: the Chebyshev window of Cut and one try of Amp. -/
open Finset Real QuantumRewinding Polynomial
noncomputable section
namespace QueryEngine

/-- P_N(u) with P_N(exp 2ix) = exp(iNx) T_N(β cos x). -/
def chP (β : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => C (β / 2) * (1 + X)
  | N + 2 => C β * (1 + X) * chP β (N + 1) - X * chP β N
theorem chP_deg (β : ℝ) : ∀ N, (chP β N).natDegree ≤ N
  | 0 => by simp [chP]
  | 1 => by rw [chP]; compute_degree
  | N + 2 => by
    have a := chP_deg β (N + 1)
    have b := chP_deg β N
    have c : (C β * (1 + X) : ℝ[X]).natDegree ≤ 1 := by compute_degree
    rw [chP]
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans ?_))
    have := natDegree_X_le (R := ℝ); omega
theorem one_add_cis (x : ℝ) : 1 + cis (2 * x) = cis x * (2 * cos x : ℝ) := by
  have : (sin x : ℂ) ^ 2 + (cos x : ℂ) ^ 2 = 1 := by exact_mod_cast sin_sq_add_cos_sq x
  rw [two_mul, cis_add, cis_eq, Complex.ofReal_mul, Complex.ofReal_ofNat]
  linear_combination (sin x : ℂ) ^ 2 * Complex.I_mul_I - this
theorem chP_cis (β x : ℝ) : ∀ N : ℕ, aeval (cis (2 * x)) (chP β N) = cis x ^ N * ((Chebyshev.T ℝ N).eval (β * cos x) : ℝ)
  | 0 => by simp [chP]
  | 1 => by
    simp only [chP, map_mul, map_add, map_one, aeval_X, aeval_C, one_add_cis, Nat.cast_one, Chebyshev.T_one, eval_X,
      Complex.coe_algebraMap, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  | N + 2 => by
    have t := Chebyshev.T_add_two ℝ N
    simp only [chP, map_mul, map_add, map_sub, map_one, aeval_X, aeval_C, one_add_cis, chP_cis β x (N + 1), chP_cis β x N,
      Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, t, eval_sub, eval_mul, eval_X, eval_ofNat,
      Complex.coe_algebraMap, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat]
    rw [two_mul x, cis_add]; ring
theorem cos_exp {x : ℝ} (h0 : 0 ≤ x) (h1 : x < π / 2) : cos x * exp (x ^ 2 / 2) ≤ 1 := by
  have d : ∀ y, HasDerivAt (fun y => cos y * exp (y ^ 2 / 2)) (exp (y ^ 2 / 2) * (y * cos y - sin y)) y := fun y => by
    have := (hasDerivAt_cos y).mul (((hasDerivAt_pow 2 y).div_const 2).exp)
    convert this using 1; simp; ring
  have a := antitoneOn_of_deriv_nonpos (convex_Icc 0 x) (f := fun y => cos y * exp (y ^ 2 / 2)) (by fun_prop)
    (fun y _ => (d y).differentiableAt.differentiableWithinAt) fun y hy => by
      rw [interior_Icc] at hy
      have c : 0 < cos y := cos_pos_of_mem_Ioo ⟨by linarith [hy.1, pi_pos], hy.2.trans h1⟩
      have t := le_tan hy.1.le (hy.2.trans h1)
      rw [tan_eq_sin_div_cos, le_div_iff₀ c] at t
      rw [(d y).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith)
  simpa using a ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
theorem T_peak {Δ : ℝ} (h0 : 0 ≤ Δ) (h1 : Δ < π / 2) (N : ℕ) : exp (N * Δ) / 2 ≤ (Chebyshev.T ℝ N).eval (cos Δ)⁻¹ := by
  have c : 0 < cos Δ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩
  have b : cosh Δ ≤ (cos Δ)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ c]
    nlinarith [cos_exp h0 h1, cosh_le_exp_half_sq Δ]
  have b1 : 1 ≤ (cos Δ)⁻¹ := (one_le_cosh Δ).trans b
  rw [← cosh_arcosh b1] at b ⊢
  rw [Chebyshev.T_real_cosh]
  have e : cosh (N * Δ) ≤ cosh ((N : ℤ) * arcosh (cos Δ)⁻¹) := by
    rw [cosh_le_cosh] at b ⊢
    rw [abs_mul, abs_mul, Int.cast_natCast]
    exact mul_le_mul_of_nonneg_left b (abs_nonneg _)
  rw [cosh_eq] at e
  linarith [exp_pos (-(N * Δ))]

/-- The squared length of the coefficient vector, and the window w/‖w‖. -/
def chN (Δ : ℝ) (N : ℕ) : ℝ := ∑ j ∈ range (N + 1), (chP (cos Δ)⁻¹ N).coeff j ^ 2
def chW (Δ : ℝ) (N j : ℕ) : ℝ := (chP (cos Δ)⁻¹ N).coeff j / √(chN Δ N)
theorem chN_low {Δ : ℝ} (h0 : 0 ≤ Δ) (h1 : Δ < π / 2) (N : ℕ) : exp (2 * N * Δ) / (4 * (N + 1)) ≤ chN Δ N := by
  have e := chP_cis (cos Δ)⁻¹ 0 N
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (chP_deg _ N))] at e
  simp only [cis, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_pow, cos_zero, mul_one, one_mul,
    Complex.real_smul] at e
  have e' : ∑ j ∈ range (N + 1), (chP (cos Δ)⁻¹ N).coeff j = (Chebyshev.T ℝ N).eval (cos Δ)⁻¹ := by exact_mod_cast e
  have cs := sq_sum_le_card_mul_sum_sq (s := range (N + 1)) (f := fun j => (chP (cos Δ)⁻¹ N).coeff j)
  have p := pow_le_pow_left₀ (by positivity) (T_peak h0 h1 N) 2
  rw [e', card_range] at cs
  rw [div_le_iff₀ (by positivity), chN, show 2 * N * Δ = N * Δ + N * Δ by ring, exp_add]
  push_cast at cs
  nlinarith
theorem chN_pos {Δ : ℝ} (h0 : 0 ≤ Δ) (h1 : Δ < π / 2) (N : ℕ) : 0 < chN Δ N :=
  lt_of_lt_of_le (by positivity) (chN_low h0 h1 N)
theorem chW_sq {Δ : ℝ} (h0 : 0 ≤ Δ) (h1 : Δ < π / 2) {N n : ℕ} (hn : N < n) : ∑ j ∈ range n, chW Δ N j ^ 2 = 1 := by
  have p := chN_pos h0 h1 N
  simp only [chW, div_pow, sq_sqrt p.le, ← sum_div]
  rw [div_eq_one_iff_eq p.ne', chN]
  refine (sum_subset (range_subset_range.2 hn) fun j _ hj => ?_).symm
  rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (chP_deg _ N) (by simpa using hj))]; simp
theorem chW_top (Δ : ℝ) {N j : ℕ} (h : N < j) : chW Δ N j = 0 := by
  rw [chW, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (chP_deg _ N) h), zero_div]

/-- Amplitude of the outcome g on the eigenvalue exp(2iθ), up to n^(-1/2) and a phase. -/
def ampw (w : ℕ → ℝ) (n : ℕ) (θ : ℝ) (g : ℕ) : ℂ := ∑ j ∈ range n, (w j * cis ((2 * j + 1) * θ)) * (root n ^ g) ^ j
theorem ampw_sum {w : ℕ → ℝ} {n : ℕ} (hn : 2 ≤ n) (hw : ∑ j ∈ range n, w j ^ 2 = 1) (θ : ℝ) :
    ∑ g ∈ range n, ‖ampw w n θ g‖ ^ 2 = n := by
  simp only [ampw, parseval (root_prim hn) (cis_norm _), norm_mul, cis_norm, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, hw]
theorem ampw_far {Δ : ℝ} (h0 : 0 ≤ Δ) (h1 : Δ < π / 2) {N n : ℕ} (hn : N < n) (θ : ℝ) (g : ℕ)
    (far : |cos (θ - π * g / n)| ≤ cos Δ) : ‖ampw (chW Δ N) n θ g‖ ^ 2 ≤ 4 * (N + 1) * exp (-(2 * N * Δ)) := by
  have c : 0 < cos Δ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩
  have p := chN_pos h0 h1 N
  have e := chP_cis (cos Δ)⁻¹ (θ - π * g / n) N
  rw [aeval_eq_sum_range' (lt_of_le_of_lt (chP_deg _ N) hn)] at e
  have e2 : ampw (chW Δ N) n θ g = (((√(chN Δ N))⁻¹ : ℝ) : ℂ) * cis θ *
      ∑ j ∈ range n, (chP (cos Δ)⁻¹ N).coeff j • cis (2 * (θ - π * g / n)) ^ j := by
    rw [ampw, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have : cis ((2 * j + 1) * θ) * (root n ^ g) ^ j = cis θ * cis (2 * (θ - π * g / n)) ^ j := by
      simp only [root, cis_pow, ← cis_add]; congr 1; ring
    rw [mul_assoc, this, chW, Complex.real_smul, div_eq_mul_inv, Complex.ofReal_mul]; ring
  have t := Chebyshev.abs_eval_T_real_le_one N (x := (cos Δ)⁻¹ * cos (θ - π * g / n)) (by
    rw [abs_mul, abs_of_pos (inv_pos.2 c), inv_mul_le_iff₀ c, mul_one]; exact far)
  have t2 := pow_le_pow_left₀ (abs_nonneg _) t 2
  rw [e2, e]
  simp only [norm_mul, norm_pow, cis_norm, one_pow, mul_one, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  rw [sq_abs, inv_pow, sq_sqrt p.le]
  refine (mul_le_mul_of_nonneg_left t2 (by positivity)).trans ?_
  rw [one_pow, mul_one, exp_neg, ← div_eq_mul_inv, ← inv_div]
  exact inv_anti₀ (by positivity) (chN_low h0 h1 N)
theorem angle_le {a b : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ π / 2) (b0 : 0 ≤ b) (b1 : b ≤ π / 2) (h : sin a ^ 2 ≤ sin b ^ 2) :
    a ≤ b := by
  have p := pi_pos
  have := (pow_le_pow_iff_left₀ (sin_nonneg_of_nonneg_of_le_pi a0 (by linarith))
    (sin_nonneg_of_nonneg_of_le_pi b0 (by linarith)) two_ne_zero).1 h
  exact (strictMonoOn_sin.le_iff_le ⟨by linarith, a1⟩ ⟨by linarith, b1⟩).1 this
theorem cos_far {a θ θc Δ : ℝ} (t0 : 0 ≤ θ) (t1 : θ ≤ π / 2) (c0 : 0 ≤ θc) (c1 : θc ≤ π / 2) (d : 0 ≤ Δ)
    (h : (θ + Δ ≤ θc ∧ sin θc ^ 2 ≤ sin a ^ 2) ∨ (θc + Δ ≤ θ ∧ sin a ^ 2 ≤ sin θc ^ 2)) : |cos (θ - a)| ≤ cos Δ := by
  have p := pi_pos
  obtain ⟨b, b0, b1, e⟩ := exists_angle (sq_nonneg (sin a)) (sin_sq_le_one a)
  have s : |sin a| = sin b := by
    rw [← abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi b0 (by linarith)), ← sq_eq_sq_iff_abs_eq_abs, e]
  have c : |cos a| = cos b := by
    rw [← abs_of_nonneg (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) b1), ← sq_eq_sq_iff_abs_eq_abs,
      cos_sq', cos_sq', e]
  have k : |cos (θ - a)| ≤ cos (θ - b) := by
    rw [cos_sub, cos_sub]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, s, c, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi t0 (by linarith)),
      abs_of_nonneg (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) t1)]
  refine k.trans ?_
  rw [e] at h
  rcases h with h | h
  · have := angle_le c0 c1 b0 b1 h.2
    rw [← cos_neg]
    exact cos_le_cos_of_nonneg_of_le_pi d (by linarith) (by linarith [h.1])
  · have := angle_le b0 b1 c0 c1 h.2
    exact cos_le_cos_of_nonneg_of_le_pi d (by linarith) (by linarith [h.1])

/-- One try multiplies the good part by a number whose mean square is g1. -/
def g1 (m : ℕ) (σ : ℝ) : ℝ := (∑ j ∈ range m, (rotc σ (1, 1) j).2 ^ 2) / m
theorem g1_nonneg (m : ℕ) (σ : ℝ) : 0 ≤ g1 m σ := by unfold g1; positivity
theorem g1_trig {m : ℕ} (hm : 0 < m) (θ : ℝ) :
    g1 m (sin θ ^ 2) * sin θ ^ 2 = 1 - (∑ j ∈ range m, cos ((2 * j + 1) * θ) ^ 2) / m := by
  have m0 : (m : ℝ) ≠ 0 := by positivity
  rw [g1, div_mul_eq_mul_div, sum_mul, eq_sub_iff_add_eq, ← add_div, ← sum_add_distrib, div_eq_one_iff_eq m0,
    sum_congr rfl (g := fun _ => (1 : ℝ)) fun j _ => by rw [← mul_pow, (rotc_trig1 θ j).2, sin_sq_add_cos_sq]]
  simp
theorem sin_mul_le (θ : ℝ) (k : ℕ) : |sin (k * θ)| ≤ k * |sin θ| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, sin_add, add_mul, one_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ih
    · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)
theorem g1_le (m : ℕ) {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) : g1 m σ * σ ≤ 4 * m ^ 2 * σ := by
  obtain ⟨θ, -, -, rfl⟩ := exists_angle h0 h1
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [g1]
  rw [g1, div_mul_eq_mul_div, sum_mul, div_le_iff₀ (by positivity)]
  refine (sum_le_card_nsmul _ _ (4 * m ^ 2 * sin θ ^ 2) fun j hj => ?_).trans_eq (by rw [card_range, nsmul_eq_mul]; ring)
  have a := pow_le_pow_left₀ (abs_nonneg _) (sin_mul_le θ (2 * j + 1)) 2
  have jm : (j : ℝ) + 1 ≤ m := by exact_mod_cast mem_range.1 hj
  rw [mul_pow, sq_abs, sq_abs] at a
  push_cast at a
  rw [← mul_pow, (rotc_trig1 θ j).2]
  refine a.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith
theorem g1_one {m : ℕ} (hm : 0 < m) {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) : g1 m σ * σ ≤ 1 := by
  obtain ⟨θ, -, -, rfl⟩ := exists_angle h0 h1
  rw [g1_trig hm]; exact sub_le_self _ (by positivity)
/-- A try succeeds with chance at least 1/4 if 2σm² ≥ 1. -/
theorem g1_low {m : ℕ} {σ : ℝ} (h1 : σ ≤ 1) (h : 1 ≤ 2 * σ * m ^ 2) : 1 / 4 ≤ g1 m σ * σ := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; norm_num at h)
  have m0 : (0 : ℝ) < m := by positivity
  have h0 : 0 < σ := by by_contra c; push Not at c; nlinarith [mul_nonneg (neg_nonneg.2 c) (sq_nonneg (m : ℝ))]
  have p := pi_pos
  obtain ⟨θ, t0, t1, rfl⟩ := exists_angle h0.le h1
  rw [g1_trig hm]
  suffices ∑ j ∈ range m, cos ((2 * j + 1) * θ) ^ 2 ≤ 3 / 4 * m by
    rw [← div_le_iff₀ m0] at this; linarith
  rcases t1.eq_or_lt with rfl | t1'
  · rw [sum_eq_zero fun j _ => by
      rw [show (2 * (j : ℝ) + 1) * (π / 2) = π / 2 + j * π by ring, cos_add_nat_mul_pi]; simp]
    positivity
  have t0' : 0 < θ := t0.lt_of_ne (by rintro rfl; simp at h0)
  have s : 0 < sin (2 * θ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have c := csum_closed m θ
  suffices sin (4 * m * θ) ≤ m * sin (2 * θ) by
    by_contra k; push Not at k; nlinarith
  by_cases k : 1 ≤ m * sin (2 * θ)
  · exact (sin_le_one _).trans k
  push Not at k
  have q : π / 4 ≤ θ := by
    by_contra q; push Not at q
    have c2 : 0 ≤ cos (2 * θ) := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
    rw [cos_two_mul] at c2
    have : (m * sin (2 * θ)) ^ 2 < 1 := by nlinarith [mul_pos m0 s]
    rw [sin_two_mul] at this
    nlinarith [mul_nonneg c2 (show 0 ≤ 2 * sin θ ^ 2 * m ^ 2 by positivity)]
  have j1 : 2 / π * (π - 2 * θ) ≤ sin (2 * θ) := by
    rw [← sin_pi_sub]; exact mul_le_sin (by linarith) (by linarith)
  have h2 : 2 * m * (π - 2 * θ) ≤ π := by
    have a : m * (2 / π * (π - 2 * θ)) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left j1 m0.le) k.le
    have b : m * (2 / π * (π - 2 * θ)) = (2 * m * (π - 2 * θ)) / π := by field_simp
    rwa [b, div_le_one p] at a
  have := sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by positivity) (by linarith)) h2
  rw [show 2 * m * (π - 2 * θ) = m * (2 * π) - 4 * m * θ by ring, sin_nat_mul_two_pi_sub] at this
  nlinarith [mul_pos m0 s]

end QueryEngine
