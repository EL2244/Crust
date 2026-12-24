import Mathlib
/-! the short test a_L: three inequalities, every L ≥ 2, every θ with sin²θ ≤ .999. -/
open Finset Real
namespace Short
noncomputable def a (L : ℕ) (θ : ℝ) : ℝ := 1 - ‖(∑ n ∈ range L, Complex.exp (4 * n * θ * Complex.I)) / L‖^2
noncomputable def vt (L : ℕ) : ℝ := 4 * ((L:ℝ)^2 - 1) / 3
theorem up {f f' : ℝ → ℝ} (h : ∀ x, HasDerivAt f (f' x) x) (p : ∀ x, 0 ≤ x → 0 ≤ f' x) (z : f 0 = 0) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f x := by
  have := monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ)) (f := f) (fun y _ => (h y).continuousAt.continuousWithinAt)
    (fun y _ => (h y).differentiableAt.differentiableWithinAt)
    (fun y hy => by rw [(h y).deriv]; exact p y (interior_subset hy))
  simpa [z] using this (Set.mem_Ici.2 le_rfl) hx hx
theorem s3 : ∀ x : ℝ, 0 ≤ x → 0 ≤ sin x - x + x^3/6 :=
  up (f' := fun x => cos x - 1 + x^2/2) (fun x => by
    convert ((hasDerivAt_sin x).sub (hasDerivAt_id x)).add ((hasDerivAt_pow 3 x).div_const 6) using 1 <;> first | rfl | (simp; ring))
    (fun x _ => by linarith [one_sub_sq_div_two_le_cos (x := x)]) (by simp)
theorem c4 : ∀ x : ℝ, 0 ≤ x → 0 ≤ 1 - cos x - x^2/2 + x^4/24 :=
  up (fun x => by
    convert (((hasDerivAt_cos x).const_sub 1).sub ((hasDerivAt_pow 2 x).div_const 2)).add ((hasDerivAt_pow 4 x).div_const 24) using 1 <;> first | rfl | (simp; ring))
    s3 (by simp)
theorem s5 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x - sin x - x^3/6 + x^5/120 :=
  up (fun x => by
    convert (((hasDerivAt_id x).sub (hasDerivAt_sin x)).sub ((hasDerivAt_pow 3 x).div_const 6)).add ((hasDerivAt_pow 5 x).div_const 120) using 1 <;> first | rfl | (simp; ring))
    c4 (by simp)
theorem lo (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x^2 ≤ sin x ^2 * (1 + x^2/3 + 0.11 * (x^2)^2) := by
  have X1 : x^2 ≤ 1 := by nlinarith
  have a : x * (1 - x^2/6) ≤ sin x := by linarith [s3 x h0]
  have b := pow_le_pow_left₀ (mul_nonneg h0 (by linarith)) a 2
  rw [mul_pow] at b
  have X0 := sq_nonneg x
  generalize x^2 = X at *
  have c : 1 ≤ (1 - X/6)^2 * (1 + X/3 + 0.11 * X^2) := by
    nlinarith [mul_nonneg (sq_nonneg X) (sub_nonneg.2 X1), mul_nonneg (mul_nonneg X0 (sq_nonneg X)) (sub_nonneg.2 X1), mul_nonneg (sq_nonneg X) (sq_nonneg (1-X))]
  have := mul_le_mul_of_nonneg_right b (show 0 ≤ 1 + X/3 + 0.11 * X^2 by positivity)
  nlinarith [mul_le_mul_of_nonneg_left c X0]
theorem hi (x : ℝ) (h0 : 0 ≤ x) (X1 : x^2 ≤ 1.6) : sin x ^2 * (1 + x^2/3 + 0.007 * (x^2)^2) ≤ x^2 := by
  have h1 : x ≤ 2 := by nlinarith
  have a : sin x ≤ x * (1 - x^2/6 + (x^2)^2/120) := by linarith [s5 x h0]
  have b := pow_le_pow_left₀ (sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_gt_three])) a 2
  rw [mul_pow] at b
  have X0 := sq_nonneg x
  generalize x^2 = X at *
  have d : (1 - X/6 + X^2/120)^2 ≤ 1 - X/3 + 2/45 * X^2 := by
    nlinarith [mul_nonneg (mul_nonneg X0 (sq_nonneg X)) (sub_nonneg.2 X1), mul_nonneg X0 (sq_nonneg X)]
  have c : (1 - X/3 + 2/45 * X^2) * (1 + X/3 + 0.007 * X^2) ≤ 1 := by
    nlinarith [mul_nonneg (sq_nonneg X) (sub_nonneg.2 X1), mul_nonneg (mul_nonneg X0 (sq_nonneg X)) (sub_nonneg.2 X1)]
  have := mul_le_mul_of_nonneg_right (b.trans (mul_le_mul_of_nonneg_left d X0)) (show 0 ≤ 1 + X/3 + 0.007 * X^2 by positivity)
  nlinarith [mul_le_mul_of_nonneg_left c X0]
theorem key0 (l x : ℝ) (hl : 2 ≤ l) (h0 : 0 ≤ x) (h1 : x ≤ π/2) :
    sin (l*x)^2 * (3 + (l^2-1) * sin x^2) ≤ 3 * l^2 * sin x^2 := by
  have t1 := sin_sq_le_one (l*x); have t0 := sq_nonneg (sin (l*x)); have s0 := sq_nonneg (sin x)
  have l4 : 4 ≤ l^2 := by nlinarith
  have triv : 3 ≤ (2*l^2+1) * sin x^2 → sin (l*x)^2 * (3 + (l^2-1) * sin x^2) ≤ 3 * l^2 * sin x^2 := fun h => by
    have := mul_le_mul_of_nonneg_right t1 (show 0 ≤ 3 + (l^2-1) * sin x^2 by nlinarith)
    nlinarith
  rcases le_total 1 x with g | g
  · have a := sin_le_sin_of_le_of_le_pi_div_two (x := 1) (by linarith [pi_pos]) h1 g
    have b := s3 1 zero_le_one
    have : 1/3 ≤ sin x^2 := by nlinarith
    exact triv (by nlinarith)
  rcases h0.eq_or_lt with rfl | xp
  · simp
  have A := lo x h0 g
  have X1 : x^2 ≤ 1 := by nlinarith
  have X0 : 0 < x^2 := by positivity
  rcases le_total 1.6 ((l*x)^2) with k | k
  · refine triv (le_of_mul_le_mul_right ?_ X0)
    rw [mul_pow] at k
    generalize x^2 = X at *; generalize l^2 = N at *; generalize sin x^2 = s at *
    have : 3 * (1 + X/3 + 0.11 * X^2) ≤ (2*N+1) * X := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this s0]
  · have B := hi (l*x) (by positivity) k
    rw [mul_pow] at B
    refine le_of_mul_le_mul_right ?_ X0
    generalize x^2 = X at *; generalize l^2 = N at *; generalize sin x^2 = s at *; generalize sin (l*x)^2 = t at *
    have n : 16 ≤ N^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left A t0, mul_le_mul_of_nonneg_left B s0,
      mul_le_mul_of_nonneg_left n (mul_nonneg (mul_nonneg t0 s0) (sq_nonneg X)), mul_nonneg (mul_nonneg t0 s0) (sq_nonneg X)]
/-- csc²x - 1/3 ≤ L²(csc²(Lx) - 1/3) -/
theorem key (L : ℕ) (hL : 2 ≤ L) (x : ℝ) : sin (L*x)^2 * (3 + ((L:ℝ)^2-1) * sin x^2) ≤ 3 * L^2 * sin x^2 := by
  have e : sin (arcsin |sin x|)^2 = sin x^2 := by rw [sin_arcsin (by linarith [abs_nonneg (sin x)]) (abs_sin_le_one x), sq_abs]
  have k := key0 L (arcsin |sin x|) (by exact_mod_cast hL) (arcsin_nonneg.2 (abs_nonneg _)) (arcsin_le_pi_div_two _)
  generalize arcsin |sin x| = y at *
  have c : cos (2*y) = cos (2*x) := by rw [cos_two_mul, cos_two_mul, cos_sq', cos_sq', e]
  have d : cos (2*(L*y)) = cos (2*(L*x)) := by
    have a := Polynomial.Chebyshev.T_real_cos (2*y) L
    have b := Polynomial.Chebyshev.T_real_cos (2*x) L
    rw [c, b] at a; push_cast at a
    rw [mul_left_comm, mul_left_comm 2 _ x, a]
  rw [cos_two_mul, cos_two_mul, cos_sq', cos_sq'] at d
  rwa [e, show sin (L*y)^2 = sin (L*x)^2 by linarith] at k
theorem nsq (y : ℝ) : ‖Complex.exp (2 * y * Complex.I) - 1‖^2 = 4 * sin y^2 := by
  have := Complex.norm_exp_I_mul_ofReal_sub_one (2*y)
  rw [show 2*y/2 = y by ring] at this; push_cast at this
  rw [mul_comm, this, norm_eq_abs, sq_abs]; ring
theorem closed (L : ℕ) (hL : 1 ≤ L) (θ : ℝ) : (1 - a L θ) * (L^2 * sin (2*θ)^2) = sin (L*(2*θ))^2 := by
  have g := geom_sum_mul (Complex.exp (2 * (2*θ:ℝ) * Complex.I)) L
  simp only [← Complex.exp_nat_mul] at g
  have n := congrArg (fun z : ℂ => ‖z‖^2) g
  simp only [norm_mul, mul_pow] at n
  rw [nsq, show (L:ℂ) * (2 * (2*θ:ℝ) * Complex.I) = 2 * ((L*(2*θ):ℝ)) * Complex.I by push_cast; ring, nsq,
    sum_congr rfl (g := fun n : ℕ => Complex.exp (4 * n * θ * Complex.I)) fun n _ => by congr 1; push_cast; ring] at n
  have : (L:ℝ) ≠ 0 := by positivity
  simp only [a, norm_div, Complex.norm_natCast, div_pow]; generalize sin (L*(2*θ)) = t at *; field_simp; linarith
theorem s2 (θ : ℝ) : sin (2*θ)^2 = 4 * sin θ^2 * (1 - sin θ^2) := by rw [sin_two_mul, ← cos_sq']; ring
theorem le_one (L θ) : a L θ ≤ 1 := sub_le_self _ (sq_nonneg _)
theorem inv_s {l : ℝ} (h0 : 0 < l) (h1 : l ≤ 0.999) : 1 ≤ (1/l + 1000) * (l * (1-l)) := by
  have : (1/l + 1000) * (l * (1-l)) = (1 + 1000*l) * (1-l) := by field_simp
  rw [this]; nlinarith [mul_nonneg h0.le (sub_nonneg.2 h1)]
/-- 1 - a_L ≤ (1/λ+1000)/4L² -/
theorem tail_form (L : ℕ) (hL : 1 ≤ L) (θ : ℝ) (h0 : 0 < sin θ^2) (h1 : sin θ^2 ≤ 0.999) :
    1 - a L θ ≤ (1 / sin θ^2 + 1000) / (4 * L^2) := by
  have c := closed L hL θ; rw [s2] at c
  have i := inv_s h0 h1; have t := sin_sq_le_one (L*(2*θ))
  have p : 0 < sin θ^2 * (1 - sin θ^2) := mul_pos h0 (by linarith)
  rw [le_div_iff₀ (by positivity)]; refine le_of_mul_le_mul_right ?_ p; nlinarith
/-- a_L > 0 and 1/a_L ≤ 1 + (1/λ+1000)/vt -/
theorem second (L : ℕ) (hL : 2 ≤ L) (θ : ℝ) (h0 : 0 < sin θ^2) (h1 : sin θ^2 ≤ 0.999) :
    0 < a L θ ∧ 1 / a L θ ≤ 1 + (1 / sin θ^2 + 1000) / vt L := by
  have c := closed L (by omega) θ; have k := key L hL (2*θ); rw [← c] at k; rw [s2] at k
  have i := inv_s h0 h1
  have p : 0 < sin θ^2 * (1 - sin θ^2) := mul_pos h0 (by linarith)
  have l : (2:ℝ) ≤ L := by exact_mod_cast hL
  have l4 : (4:ℝ) ≤ L^2 := by nlinarith
  have v : 0 < vt L := by unfold vt; linarith
  have k2 : (1 - a L θ) * (1 + vt L * (sin θ^2 * (1 - sin θ^2))) ≤ 1 := by
    refine le_of_mul_le_mul_right ?_ (show 0 < 12 * (L:ℝ)^2 * (sin θ^2 * (1 - sin θ^2)) by positivity)
    unfold vt; linarith
  have j : 0 < 1 / sin θ^2 + 1000 := by positivity
  have a1 := le_one L θ
  generalize sin θ^2 * (1 - sin θ^2) = s at *; generalize 1 / sin θ^2 + 1000 = J at *
  generalize vt L = w at *; generalize a L θ = A at *
  have ws := mul_pos v p
  have A0 : 0 < A := by by_contra h; push Not at h; nlinarith
  refine ⟨A0, ?_⟩
  rw [add_div' _ _ _ v.ne', div_le_div_iff₀ A0 v]
  nlinarith [mul_le_mul_of_nonneg_left k2 j.le, mul_le_mul_of_nonneg_left i (mul_nonneg v.le (sub_nonneg.2 a1))]
theorem sin_nat (n : ℕ) (x : ℝ) : |sin (n*x)| ≤ n * |sin x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast; rw [add_mul, one_mul, sin_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [abs_cos_le_one x, abs_cos_le_one (n*x), abs_nonneg (sin x), abs_nonneg (sin (n*x))]
/-- sin²(Lx) ≥ L² s (1 - (L²-1)s/3), by the second difference in L -/
theorem low (x : ℝ) (L : ℕ) : 0 ≤ sin (L*x)^2 - L^2 * sin x^2 + L^2 * (L^2-1) / 3 * (sin x^2)^2 := by
  let f : ℕ → ℝ := fun L => sin (L*x)^2 - L^2 * sin x^2 + L^2 * (L^2-1) / 3 * (sin x^2)^2
  have d : ∀ n, f n ≤ f (n+1) := fun n => by
    induction n with
    | zero => simp [f]
    | succ n ih =>
      have s := pow_le_pow_left₀ (abs_nonneg _) (sin_nat (n+1) x) 2
      rw [mul_pow, sq_abs, sq_abs] at s
      simp only [f] at ih ⊢; push_cast at ih s ⊢
      rw [show (n:ℝ) * x = (n+1)*x - x by ring, sin_sub] at ih
      rw [show ((n:ℝ)+1+1) * x = (n+1)*x + x by ring, sin_add]
      have c1 := cos_sq' x; have c2 := cos_sq' ((n+1)*x)
      have e : (sin ((n+1)*x) * cos x + cos ((n+1)*x) * sin x)^2 + (sin ((n+1)*x) * cos x - cos ((n+1)*x) * sin x)^2
         = 2 * sin ((n+1)*x)^2 * (1 - sin x^2) + 2 * (1 - sin ((n+1)*x)^2) * sin x^2 := by rw [← c1, ← c2]; ring
      nlinarith [mul_le_mul_of_nonneg_left s (sq_nonneg (sin x))]
  simpa [f] using monotone_nat_of_le_succ d (Nat.zero_le L)
theorem zero (L : ℕ) (hL : 1 ≤ L) (θ : ℝ) (h : sin θ = 0) : a L θ = 0 := by
  obtain ⟨k, rfl⟩ := sin_eq_zero_iff.1 h
  have : ∀ n : ℕ, Complex.exp (4 * n * ((k * π : ℝ):ℂ) * Complex.I) = 1 := fun n => by
    rw [← Complex.exp_int_mul_two_pi_mul_I (2*n*k)]; congr 1; push_cast; ring
  have l : (L:ℂ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  simp only [a, this]; simp [l]
/-- a_L ≤ vt λ -/
theorem first (L : ℕ) (hL : 1 ≤ L) (θ : ℝ) (h1 : sin θ^2 ≤ 0.999) : a L θ ≤ vt L * sin θ^2 := by
  by_cases z : sin θ = 0
  · simp [zero L hL θ z, z]
  have h0 : 0 < sin θ^2 := by positivity
  have c := closed L hL θ; have k := low (2*θ) L; rw [← c] at k
  have p : 0 < sin (2*θ)^2 := by rw [s2]; exact mul_pos (by linarith) (by linarith)
  have l : (1:ℝ) ≤ L := by exact_mod_cast hL
  have l4 : (1:ℝ) ≤ L^2 := by nlinarith
  have : a L θ ≤ (L^2-1)/3 * sin (2*θ)^2 := by
    refine le_of_mul_le_mul_right ?_ (show 0 < (L:ℝ)^2 * sin (2*θ)^2 by positivity); linarith
  rw [s2] at this; unfold vt
  nlinarith [mul_nonneg (sub_nonneg.2 l4) (sq_nonneg (sin θ^2))]
end Short
#print axioms Short.first
#print axioms Short.second
#print axioms Short.tail_form
