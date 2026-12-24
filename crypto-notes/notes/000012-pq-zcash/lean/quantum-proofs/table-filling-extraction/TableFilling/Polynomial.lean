import TableFilling.Model
/-! Lemma 2, and the test as a function of the clock operator. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace TableFilling
open Classical Fmt

section scalar
open Real
theorem sinh_ratio {s a : ℝ} (s0 : 0 ≤ s) (sa : s ≤ a) (n : ℕ) : sinh (n * s) * sinh a ≤ sinh (n * a) * sinh s := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a0 := s0.trans sa
    have c1 : cosh s ≤ cosh a := cosh_le_cosh.2 (by rwa [abs_of_nonneg s0, abs_of_nonneg a0])
    have c2 : cosh (n * s) ≤ cosh (n * a) := cosh_le_cosh.2 (by
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]; gcongr)
    have p1 := sinh_nonneg_iff.2 s0; have p2 := sinh_nonneg_iff.2 a0
    have p3 := sinh_nonneg_iff.2 (show 0 ≤ n * a by positivity)
    push_cast; rw [add_mul, add_mul, one_mul, one_mul, sinh_add, sinh_add]
    nlinarith [mul_le_mul ih c1 (cosh_pos s).le (mul_nonneg p3 p1), mul_le_mul_of_nonneg_right c2 (mul_nonneg p1 p2)]
theorem anti {f f' : ℝ → ℝ} {s a : ℝ} (sa : s ≤ a) (h : ∀ x, HasDerivAt f (f' x) x) (p : ∀ x, s ≤ x → x ≤ a → f' x ≤ 0) :
    f a ≤ f s :=
  antitoneOn_of_deriv_nonpos (convex_Icc s a) (fun y _ => (h y).continuousAt.continuousWithinAt)
    (fun y _ => (h y).differentiableAt.differentiableWithinAt)
    (fun y hy => by rw [(h y).deriv]; exact p y (interior_subset hy).1 (interior_subset hy).2) ⟨le_rfl, sa⟩ ⟨sa, le_rfl⟩ sa
/-- The tangent at ξ = 0. -/
theorem tangent {s a : ℝ} (s0 : 0 ≤ s) (sa : s ≤ a) (L : ℕ) :
    (cosh (L * a) ^ 2 - cosh (L * s) ^ 2) * sinh (2 * a) ≤ L * sinh (L * (2 * a)) * (cosh a ^ 2 - cosh s ^ 2) := by
  have := anti (f := fun x => cosh (L * x) ^ 2 * sinh (2 * a) - L * sinh (L * (2 * a)) * cosh x ^ 2)
    (f' := fun x => L * (sinh (L * (2 * x)) * sinh (2 * a) - sinh (L * (2 * a)) * sinh (2 * x))) sa (fun x => by
      refine (((((hasDerivAt_id x).const_mul (L : ℝ)).cosh.pow 2).mul_const (sinh (2 * a))).sub
        (((hasDerivAt_cosh x).pow 2).const_mul (L * sinh (L * (2 * a))))).congr_deriv ?_
      rw [show L * (2 * x) = 2 * (L * x) by ring, sinh_two_mul (L * x), sinh_two_mul x]; simp; ring)
    fun x a b => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (sub_nonpos.2 (sinh_ratio (by linarith) (by linarith) L))
  linarith
theorem sq_gap {s a : ℝ} (s0 : 0 ≤ s) (sa : s ≤ a) : cosh a ^ 2 - cosh s ^ 2 ≤ (a ^ 2 - s ^ 2) * cosh a ^ 2 := by
  have := anti (f := fun x => cosh x ^ 2 - x ^ 2 * cosh a ^ 2) (f' := fun x => 2 * (cosh x * sinh x - x * cosh a ^ 2)) sa
    (fun x => by
      refine (((hasDerivAt_cosh x).pow 2).sub (((hasDerivAt_id x).pow 2).mul_const (cosh a ^ 2))).congr_deriv ?_
      simp; ring) fun x b c => by
      have x0 := s0.trans b
      have c1 : cosh x ≤ cosh a := cosh_le_cosh.2 (by rwa [abs_of_nonneg x0, abs_of_nonneg (x0.trans c)])
      have t := anti (f := fun y => sinh y - y * cosh y) (f' := fun y => -(y * sinh y)) x0 (fun y => by
        refine ((hasDerivAt_sinh y).sub ((hasDerivAt_id y).mul (hasDerivAt_cosh y))).congr_deriv ?_; simp)
        fun y d _ => neg_nonpos.2 (mul_nonneg d (sinh_nonneg_iff.2 d))
      simp only [sinh_zero, zero_mul, sub_zero] at t
      have := cosh_pos x
      nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ this.le c1 2) x0, mul_le_mul_of_nonneg_left t this.le]
  linarith
variable {A : ℝ} {L : ℕ}
theorem tail_pt (A2 : 2 ≤ A) {X : ℝ} (X0 : 0 ≤ X) (X1 : X ≤ A ^ 2) : X * sinh √(A ^ 2 - X) ^ 2 / cosh A ^ 2 ≤ A / 2.718 := by
  have A0 : 0 < A := by linarith
  have u1 : √(A ^ 2 - X) ≤ A - X / (2 * A) := sqrt_le_iff.2 ⟨by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]; nlinarith, by
    have : (A - X / (2 * A)) ^ 2 = A ^ 2 - X + (X / (2 * A)) ^ 2 := by field_simp; ring
    rw [this]; linarith [sq_nonneg (X / (2 * A))]⟩
  have a : sinh √(A ^ 2 - X) ≤ exp (-(X / (2 * A))) * cosh A := by
    have := exp_le_exp.2 u1
    rw [sub_eq_neg_add A, exp_add] at this
    rw [sinh_eq, cosh_eq]
    nlinarith [exp_pos (-√(A ^ 2 - X)), mul_pos (exp_pos (-(X / (2 * A)))) (exp_pos (-A))]
  have b := pow_le_pow_left₀ (sinh_nonneg_iff.2 (sqrt_nonneg _)) a 2
  rw [mul_pow, ← exp_nat_mul, show ((2 : ℕ) : ℝ) * -(X / (2 * A)) = -(X / A) by push_cast; field_simp] at b
  have c : X * exp (-(X / A)) ≤ A / 2.718 := by
    have d := add_one_le_exp (X / A - 1)
    have e1 : exp (X / A - 1) * exp 1 * exp (-(X / A)) = 1 := by rw [← exp_add, ← exp_add]; simp
    have e2 := exp_one_gt_d9
    have p := exp_pos (-(X / A))
    have : X / A * exp (-(X / A)) * exp 1 ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right d (mul_pos p (exp_pos 1)).le]
    have q : 0 ≤ X / A * exp (-(X / A)) := by positivity
    rw [show X * exp (-(X / A)) = A * (X / A * exp (-(X / A))) by field_simp, le_div_iff₀ (by norm_num)]
    nlinarith
  rw [div_le_iff₀ (by have := cosh_pos A; positivity)]
  nlinarith [mul_le_mul_of_nonneg_left b X0, mul_le_mul_of_nonneg_right c (sq_nonneg (cosh A))]
theorem le_tailc (A2 : 2 ≤ A) {X : ℝ} (X0 : 0 ≤ X) (X1 : X ≤ A ^ 2) : X * sinh √(A ^ 2 - X) ^ 2 / cosh A ^ 2 ≤ tailc A :=
  le_csSup ⟨A / 2.718, by rintro _ ⟨Y, h, rfl⟩; exact tail_pt A2 h.1 h.2⟩ ⟨X, ⟨X0, X1⟩, rfl⟩
theorem tailc_le (A2 : 2 ≤ A) : 0 ≤ tailc A ∧ tailc A ≤ A / 2.718 :=
  ⟨by simpa using le_tailc A2 le_rfl (sq_nonneg A),
    csSup_le ⟨_, 0, ⟨le_rfl, sq_nonneg A⟩, rfl⟩ (by rintro _ ⟨Y, h, rfl⟩; exact tail_pt A2 h.1 h.2)⟩
theorem tanh_lo {x : ℝ} (h : 2 ≤ x) : 0.96 ≤ tanh x := by
  have a : (7 : ℝ) ≤ exp x := le_trans (by
    have := exp_one_gt_d9; rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]; nlinarith) (exp_le_exp.2 h)
  have b : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
  have c := exp_pos (-x)
  rw [tanh_eq_sinh_div_cosh, le_div_iff₀ (cosh_pos x), sinh_eq, cosh_eq]
  nlinarith
theorem tanh_mid {x : ℝ} (x0 : 0 ≤ x) : x / (1 + x) ≤ tanh x := by
  have a := add_one_le_exp (2 * x)
  have b : exp (2 * x) * exp (-x) = exp x := by rw [← exp_add]; ring_nf
  have c := exp_pos (-x)
  rw [tanh_eq_sinh_div_cosh, div_le_div_iff₀ (by linarith) (cosh_pos x), sinh_eq, cosh_eq]
  nlinarith [mul_le_mul_of_nonneg_right a c.le]
theorem slope_le (A2 : 2 ≤ A) (AL : A ≤ L) : 0 ≤ slope L A ∧ slope L A ≤ L * (L / A + 1) := by
  have L0 : (0 : ℝ) < L := by linarith
  have A0 : 0 < A := by linarith
  have m := tanh_mid (show 0 ≤ A / L by positivity)
  have p : 0 < A / L / (1 + A / L) := by positivity
  have t := tanh_lo A2
  refine ⟨div_nonneg (by positivity) (by linarith), ?_⟩
  rw [slope, div_le_iff₀ (by linarith)]
  have e : (L / A + 1) * (A / L / (1 + A / L)) = 1 := by field_simp
  have := mul_le_mul_of_nonneg_left m (show 0 ≤ L / A + 1 by positivity)
  nlinarith [tanh_lt_one A]
/-- Lemma 2, with 1 − ξ = y² and ρ = 1 − Y_L. -/
theorem step_bounds (A2 : 2 ≤ A) (AL : A ≤ L) {y : ℝ} (y1 : y ^ 2 ≤ 1) {ρ : ℝ}
    (hρ : ρ = ((cosh A)⁻¹ * (Polynomial.Chebyshev.T ℝ L).eval (cosh (A / L) * y)) ^ 2) :
    ρ ≤ 1 ∧ 1 - ρ ≤ slope L A * (1 - y ^ 2) ∧ (1 - y ^ 2) * (ρ - 1 / cosh A ^ 2) ≤ tailc A / L ^ 2 := by
  have L0 : (0 : ℝ) < L := by linarith
  have A0 : 0 < A := by linarith
  have cA := one_le_cosh A
  have c0 := (tailc_le A2).1
  obtain ⟨a, ha⟩ : ∃ a, a = A / L := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; positivity
  have La : L * a = A := by rw [ha]; field_simp
  have ca := cosh_pos a
  have sa := sinh_pos_iff.2 a0
  rw [slope]; rw [← ha] at hρ ⊢
  have ξ0 := sub_nonneg.2 y1
  rcases le_total ((cosh a * y) ^ 2) 1 with c | c
  · have t := Polynomial.Chebyshev.abs_eval_T_real_le_one (L : ℤ) (show |cosh a * y| ≤ 1 from (sq_le_one_iff_abs_le_one _).1 c)
    have r : ρ ≤ 1 / cosh A ^ 2 := by
      rw [hρ, mul_pow, inv_pow, one_div]
      exact mul_le_of_le_one_right (by positivity) ((sq_le_one_iff_abs_le_one _).2 t)
    have r0 : 0 ≤ ρ := by rw [hρ]; positivity
    refine ⟨r.trans (by rw [div_le_one (by positivity)]; nlinarith), ?_,
      le_trans (mul_nonpos_of_nonneg_of_nonpos ξ0 (sub_nonpos.2 r)) (by positivity)⟩
    have m := tanh_mid a0.le
    have p : 0 < a / (1 + a) := by positivity
    have k : tanh a ^ 2 ≤ 1 - y ^ 2 := by
      rw [tanh_eq_sinh_div_cosh, div_pow, div_le_iff₀ (by positivity), sinh_sq]; nlinarith
    have tA := tanh_lo A2
    have l : (10 / 9 : ℝ) ≤ L * tanh a := by
      by_cases g : a ≤ 0.8
      · refine le_trans ?_ (mul_le_mul_of_nonneg_left m L0.le)
        rw [← mul_div_assoc, La, le_div_iff₀ (by linarith)]; linarith
      · have := tanh_mid (show (0 : ℝ) ≤ 0.8 by norm_num)
        have e8 : (4 : ℝ) ≤ exp (2 * a) := le_trans (by
          have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.8 by norm_num)
          rw [show (1.6 : ℝ) = 0.8 + 0.8 by norm_num, exp_add]; nlinarith) (exp_le_exp.2 (show (1.6 : ℝ) ≤ 2 * a by linarith))
        have b : exp (2 * a) * exp (-a) = exp a := by rw [← exp_add]; ring_nf
        have c := exp_pos (-a)
        have : 0.6 ≤ tanh a := by
          rw [tanh_eq_sinh_div_cosh, le_div_iff₀ ca, sinh_eq, cosh_eq]; nlinarith
        nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    have t0 : 0 < tanh a := by linarith
    nlinarith [mul_le_mul_of_nonneg_left k (show 0 ≤ L * tanh A by positivity), mul_le_mul l tA (by norm_num) (by linarith),
      mul_nonneg r0 t0.le]
  · have z1 : 1 ≤ |cosh a * y| := (one_le_sq_iff_one_le_abs _).1 c
    obtain ⟨s, s0, hs⟩ : ∃ s, 0 ≤ s ∧ cosh s = |cosh a * y| := ⟨arcosh _, arcosh_nonneg z1, cosh_arcosh z1⟩
    have e : cosh s ^ 2 = cosh a ^ 2 * y ^ 2 := by rw [hs, sq_abs, mul_pow]
    have sa' : s ≤ a := by
      have : cosh s ≤ cosh a := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (cosh a)]) ca.le |>.2
      have := cosh_le_cosh.1 this
      rwa [abs_of_nonneg s0, abs_of_nonneg a0.le] at this
    have r : ρ * cosh A ^ 2 = cosh (L * s) ^ 2 := by
      have t := Polynomial.Chebyshev.T_real_cosh s L
      have : (Polynomial.Chebyshev.T ℝ L).eval (cosh a * y) ^ 2 = cosh (L * s) ^ 2 := by
        rcases abs_cases (cosh a * y) with g | g
        · rw [← g.1, ← hs, t]; simp
        · rw [show cosh a * y = -cosh s by rw [hs, g.1, neg_neg], Polynomial.Chebyshev.T_eval_neg, t, mul_pow]
          simp [show ((-1 : ℝ) ^ L) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul]; simp]
      rw [hρ, mul_pow, this]; field_simp
    have c2 : cosh (L * s) ≤ cosh A := cosh_le_cosh.2 (by
      rw [abs_of_nonneg (by positivity), abs_of_nonneg A0.le, ← La]; gcongr)
    have C0 : 0 < cosh A ^ 2 := by positivity
    refine ⟨le_of_mul_le_mul_right (by rw [r, one_mul]; exact pow_le_pow_left₀ (cosh_pos _).le c2 2) C0, ?_, ?_⟩
    · have t := tangent s0 sa' L
      rw [show L * (2 * a) = 2 * A by rw [← La]; ring, La, ← r, e, sinh_two_mul, sinh_two_mul] at t
      rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, show L * (sinh A / cosh A) / (sinh a / cosh a) * (1 - y ^ 2)
        = L * sinh A * cosh a * (1 - y ^ 2) / (cosh A * sinh a) by field_simp, le_div_iff₀ (by positivity)]
      refine le_of_mul_le_mul_right ?_ (show 0 < 2 * cosh a * cosh A by positivity)
      linarith
    · have g := sq_gap s0 sa'
      have g2 : 1 - y ^ 2 ≤ a ^ 2 - s ^ 2 := le_of_mul_le_mul_right (by rw [e] at g; linarith) (show 0 < cosh a ^ 2 by positivity)
      have X1 : (L * s) ^ 2 ≤ A ^ 2 - L ^ 2 * (1 - y ^ 2) := by rw [← La]; nlinarith [sq_nonneg (L : ℝ)]
      have t := le_tailc A2 (X := L ^ 2 * (1 - y ^ 2)) (by positivity) (by linarith [sq_nonneg (L * s)])
      have m := pow_le_pow_left₀ (sinh_nonneg_iff.2 (by positivity)) (sinh_le_sinh.2 (le_sqrt_of_sq_le X1)) 2
      rw [le_div_iff₀ (by positivity)]
      refine le_trans ?_ t
      rw [le_div_iff₀ C0, show (1 - y ^ 2) * (ρ - 1 / cosh A ^ 2) * L ^ 2 * cosh A ^ 2
        = L ^ 2 * (1 - y ^ 2) * (ρ * cosh A ^ 2 - 1) by field_simp, r, ← sinh_sq]
      exact mul_le_mul_of_nonneg_left m (by positivity)
end scalar

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {H : E →ₗ[ℂ] E} (hH : Pos H) (h1 : ∀ x, ev H x ≤ 0.999 * ‖x‖ ^ 2) {L : ℕ} {A : ℝ} (A2 : 2 ≤ A) (AL : A ≤ L)
theorem reject_fn : IsFn H (fun σ => (((Real.cosh A)⁻¹ * (Polynomial.Chebyshev.T ℝ L).eval (Real.cosh (A / L) * (1 - 2 * σ)) : ℝ) : ℂ))
    (reject L A H) := fun σ v hv => by
  have : (((Real.cosh (A / L) : ℝ) : ℂ) • (1 - 2 * H)) v = ((Real.cosh (A / L) * (1 - 2 * σ) : ℝ) : ℂ) • v := by
    simp only [two_mul, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply, hv, Module.End.one_apply]
    push_cast; module
  rw [reject, LinearMap.smul_apply, Module.End.aeval_apply_of_mem_apply_eq_smul this, smul_smul,
    ← Polynomial.Chebyshev.complex_ofReal_eval_T, ← Complex.ofReal_mul]
include hH h1 A2 AL
theorem reject_spec (x : E) : ∃ ρ : Ix E → ℝ, ‖reject L A H x‖ ^ 2 = ∑ i, ρ i * co hH.sym x i ∧ ∀ i, 0 ≤ el hH.sym i ∧
    ρ i ≤ 1 ∧ 1 - ρ i ≤ 4 * slope L A * el hH.sym i ∧
    (0 < el hH.sym i → ρ i ≤ 1 / Real.cosh A ^ 2 + tailc A / (4 * L ^ 2) * (1 / el hH.sym i + 1000)) := by
  refine ⟨_, (reject_fn (L := L) (A := A)).norm hH.sym x, fun i => ?_⟩
  have l0 : 0 ≤ el hH.sym i := by rw [el_eq]; exact hH.nonneg _
  have l1 : el hH.sym i ≤ 0.999 := by have := h1 (eb hH.sym i); rwa [← el_eq, eb_norm, mul_one] at this
  generalize el hH.sym i = l at *
  obtain ⟨a, b, c⟩ := step_bounds A2 AL (y := 1 - 2 * l) (by nlinarith) rfl
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have s0 := (slope_le A2 AL).1
  refine ⟨l0, a, b.trans (by nlinarith [mul_nonneg s0 (sq_nonneg l)]), fun p => ?_⟩
  have i := Short.inv_s p l1
  have t0 := (tailc_le A2).1
  have L0 : (0 : ℝ) < L := by linarith
  have q : 0 < l * (1 - l) := mul_pos p (by linarith)
  rw [← sub_le_iff_le_add']
  refine le_of_mul_le_mul_left ?_ q
  rw [show tailc A / L ^ 2 = 4 * (tailc A / (4 * L ^ 2)) by field_simp] at c
  nlinarith [mul_le_mul_of_nonneg_left i (show 0 ≤ tailc A / (4 * L ^ 2) by positivity)]
theorem reject_le (x : E) : ‖reject L A H x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  obtain ⟨ρ, a, b⟩ := reject_spec hH h1 A2 AL x
  rw [a, ← sum_co hH.sym]
  exact sum_le_sum fun i _ => mul_le_of_le_one_left (co_nonneg _ _ _) (b i).2.1
theorem reject_first (x : E) : ‖x‖ ^ 2 - ‖reject L A H x‖ ^ 2 ≤ 4 * slope L A * ev H x := by
  obtain ⟨ρ, a, b⟩ := reject_spec hH h1 A2 AL x
  rw [a, ← sum_co hH.sym, ← sum_sub_distrib, (isFn_self (X := H)).ev hH.sym, mul_sum]
  exact sum_le_sum fun i _ => by nlinarith [mul_le_mul_of_nonneg_right (b i).2.2.1 (co_nonneg hH.sym x i)]
theorem reject_second (x : E) {R : ℝ} (R0 : 0 ≤ R) (hR : ∀ ψ, (⟪ψ, x⟫_ℂ).re ^ 2 ≤ R * ev H ψ) :
    ‖reject L A H x‖ ^ 2 ≤ ‖x‖ ^ 2 / Real.cosh A ^ 2 + tailc A / (4 * L ^ 2) * (R + 1000 * ‖x‖ ^ 2) := by
  obtain ⟨ρ, a, b⟩ := reject_spec hH h1 A2 AL x
  have t0 : 0 ≤ tailc A / (4 * L ^ 2) := by have := (tailc_le A2).1; positivity
  have key : ∀ g : ℝ → ℝ, (∑ i, g (el hH.sym i) * co hH.sym x i) ^ 2
      ≤ R * ∑ i, el hH.sym i * (g (el hH.sym i) ^ 2 * co hH.sym x i) := fun g => by
    obtain ⟨G, hG⟩ := exists_fn hH.sym fun σ => (g σ : ℂ)
    have := hR (G x)
    rw [re_symm, show (⟪x, G x⟫_ℂ).re = ev G x from rfl, hG.ev hH.sym, (isFn_self (X := H)).ev hH.sym] at this
    simpa only [hG.co hH.sym, Complex.norm_real, Real.norm_eq_abs, sq_abs] using this
  have z : ∀ i, el hH.sym i = 0 → co hH.sym x i = 0 := fun i h => by
    have k := key fun σ => if σ = 0 then 1 else 0
    rw [sum_eq_zero (f := fun i => el hH.sym i * _) fun i _ => by split_ifs with c <;> simp [c], mul_zero] at k
    have := (sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (by split_ifs <;> norm_num) (co_nonneg _ _ _)).1
      (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm k (sq_nonneg _))) i (mem_univ _)
    simpa [h] using this
  have p : ∑ i, 1 / el hH.sym i * co hH.sym x i ≤ R := by
    have k := key fun σ => 1 / σ
    rw [sum_congr rfl (f := fun i => el hH.sym i * _) (g := fun i => 1 / el hH.sym i * co hH.sym x i) fun i _ => by
      by_cases c : el hH.sym i = 0
      · simp [c]
      · field_simp] at k
    by_contra c; push Not at c; nlinarith
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_left p _) t0) _)
  rw [a, ← sum_co hH.sym, sum_div, mul_sum, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rcases (b i).1.eq_or_lt with c | c
  · simp [z i c.symm]
  · exact (mul_le_mul_of_nonneg_right ((b i).2.2.2 c) (co_nonneg hH.sym x i)).trans_eq (by ring)

end TableFilling
