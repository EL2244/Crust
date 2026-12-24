import LatticeFold.Setting
/-! The tail bound for a contraction of independent subgaussian coordinates. -/
open Finset Matrix MeasureTheory ProbabilityTheory Real
noncomputable section
namespace LatticeFold
open Classical

theorem gauss_lin (a : ℝ) : Integrable (fun x => exp (a * x)) (gaussianReal 0 1) ∧
    ∫ x, exp (a * x) ∂gaussianReal 0 1 = exp (a ^ 2 / 2) := by
  refine ⟨integrable_exp_mul_gaussianReal a, ?_⟩
  have := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) a
  simpa [mgf, mul_comm] using this

theorem gauss_sq {θ : ℝ} (h : θ < 1 / 2) : Integrable (fun x => exp (θ * x ^ 2)) (gaussianReal 0 1) ∧
    ∫ x, exp (θ * x ^ 2) ∂gaussianReal 0 1 = (√(1 - 2 * θ))⁻¹ := by
  have e : ∫ x, exp (θ * x ^ 2) ∂gaussianReal 0 1 = (√(1 - 2 * θ))⁻¹ := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    have : ∀ x : ℝ, gaussianPDFReal 0 1 x • exp (θ * x ^ 2) = (√(2 * π))⁻¹ * exp (-(1 / 2 - θ) * x ^ 2) := fun x => by
      simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero, mul_assoc, ← exp_add]
      congr 2; ring
    simp only [this]
    rw [integral_const_mul, integral_gaussian, ← sqrt_inv, ← sqrt_inv, ← sqrt_mul (by positivity)]
    have : 0 < 1 - 2 * θ := by linarith
    have : 0 < 1 / 2 - θ := by linarith
    congr 1; field_simp
  refine ⟨by_contra fun c => ?_, e⟩
  rw [integral_undef c] at e
  have : 0 < √(1 - 2 * θ) := sqrt_pos.2 (by linarith)
  exact absurd e (by positivity)

theorem inv_sqrt_le {θ : ℝ} (h0 : 0 ≤ θ) (h : θ < 1 / 2) : (√(1 - 2 * θ))⁻¹ ≤ exp (θ + θ ^ 2 / (1 - 2 * θ)) := by
  have p : 0 < 1 - 2 * θ := by linarith
  have y : 0 < (1 - 2 * θ)⁻¹ := by positivity
  have l : 0 ≤ log (1 - 2 * θ)⁻¹ := log_nonneg (by rw [one_le_inv₀ p]; linarith)
  have s := self_le_sinh_iff.2 l
  rw [sinh_log y, inv_inv] at s
  rw [← sqrt_inv, sqrt_le_left (exp_pos _).le, ← exp_nat_mul, ← log_le_iff_le_exp y]
  refine s.trans_eq ?_
  push_cast; field_simp; ring

theorem tail_moment {γ : ℝ} (γ0 : 0 < γ) (χ : Noise γ) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (L : Matrix κ ι ℝ)
    (hL : ∀ v, ∑ k, (L *ᵥ v) k ^ 2 ≤ ∑ i, v i ^ 2) {θ : ℝ} (h0 : 0 ≤ θ) (h : θ < 1 / 2) :
    mean (prodw χ.w) (fun x : ι → χ.C => exp (θ * (∑ k, (L *ᵥ fun i => (χ.val (x i) : ℝ)) k ^ 2) / γ ^ 2))
      ≤ (√(1 - 2 * θ))⁻¹ ^ Fintype.card κ := by
  set s := √(2 * θ) / γ with hs
  have s2 : s ^ 2 = 2 * θ / γ ^ 2 := by rw [hs, div_pow, sq_sqrt (by linarith)]
  let μ : Measure (κ → ℝ) := Measure.pi fun _ => gaussianReal 0 1
  have tr : ∀ n : κ → ℝ, ∑ i, (n ᵥ* L) i ^ 2 ≤ ∑ k, n k ^ 2 := fun n => by
    have a := hL (n ᵥ* L)
    have b : n ⬝ᵥ (L *ᵥ (n ᵥ* L)) = ∑ i, (n ᵥ* L) i ^ 2 := by rw [dotProduct_mulVec]; simp [dotProduct, sq]
    have c : 2 * (n ⬝ᵥ (L *ᵥ (n ᵥ* L))) ≤ ∑ k, n k ^ 2 + ∑ k, (L *ᵥ (n ᵥ* L)) k ^ 2 := by
      rw [dotProduct, mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun k _ => by nlinarith [sq_nonneg (n k - (L *ᵥ (n ᵥ* L)) k)]
    linarith
  have i1 : ∀ v : κ → ℝ, Integrable (fun n : κ → ℝ => ∏ k, exp (s * v k * n k)) μ := fun v =>
    Integrable.fintype_prod fun k => (gauss_lin _).1
  have e1 : ∀ v : κ → ℝ, exp (θ * (∑ k, v k ^ 2) / γ ^ 2) = ∫ n, ∏ k, exp (s * v k * n k) ∂μ := fun v => by
    rw [integral_fintype_prod_eq_prod (f := fun k x => exp (s * v k * x))]
    simp only [(gauss_lin _).2, ← exp_sum, mul_pow, s2]
    congr 1; rw [mul_sum, sum_div]; exact sum_congr rfl fun k _ => by ring
  have i2 : Integrable (fun n : κ → ℝ => ∏ k, exp (θ * n k ^ 2)) μ := Integrable.fintype_prod fun k => (gauss_sq h).1
  have e2 : ∫ n, ∏ k, exp (θ * n k ^ 2) ∂μ = (√(1 - 2 * θ))⁻¹ ^ Fintype.card κ := by
    rw [integral_fintype_prod_eq_prod (f := fun k x => exp (θ * x ^ 2))]; simp [(gauss_sq h).2]
  rw [← e2, mean]
  simp only [e1, ← integral_const_mul]
  rw [← integral_finset_sum _ fun x _ => (i1 _).const_mul _]
  refine integral_mono (integrable_finset_sum _ fun x _ => (i1 _).const_mul _) i2 fun n => ?_
  have e3 : ∀ x : ι → χ.C, prodw χ.w x * ∏ k, exp (s * (L *ᵥ fun i => (χ.val (x i) : ℝ)) k * n k)
      = ∏ i, χ.w (x i) * exp (s * (n ᵥ* L) i * χ.val (x i)) := fun x => by
    rw [prod_mul_distrib, prodw, ← exp_sum, ← exp_sum]
    have := dotProduct_mulVec n L fun i => (χ.val (x i) : ℝ)
    simp only [dotProduct] at this
    simp only [mul_assoc, ← mul_sum, ← this]
    congr 3; exact sum_congr rfl fun k _ => mul_comm _ _
  simp only [e3]
  rw [← Fintype.prod_sum (fun i c => χ.w c * exp (s * (n ᵥ* L) i * χ.val c))]
  refine (prod_le_prod₀ (fun i _ => sum_nonneg fun c _ => mul_nonneg (χ.w0 c) (exp_pos _).le) fun i _ => χ.sub _).trans ?_
  rw [← exp_sum, ← exp_sum, exp_le_exp, ← mul_sum]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (tr n) h0)
  rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [mul_pow, s2]; field_simp

theorem prodw_nn {ι α : Type} [Fintype ι] {w : α → ℝ} (h : ∀ a, 0 ≤ w a) (x : ι → α) : 0 ≤ prodw w x :=
  prod_nonneg fun _ _ => h _

theorem tail {γ u : ℝ} (γ0 : 0 < γ) (u0 : 0 < u) (χ : Noise γ) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {N : ℕ} (N0 : 0 < N)
    (hN : Fintype.card κ = N) (L : Matrix κ ι ℝ) (hL : ∀ v, ∑ k, (L *ᵥ v) k ^ 2 ≤ ∑ i, v i ^ 2) :
    mean (prodw χ.w) (fun x : ι → χ.C =>
      if γ ^ 2 * (N + 2 * √(N * u) + 2 * u) < ∑ k, (L *ᵥ fun i => (χ.val (x i) : ℝ)) k ^ 2 then 1 else 0) ≤ exp (-u) := by
  obtain ⟨a, a0, ha⟩ : ∃ a : ℝ, 0 < a ∧ (N : ℝ) = a ^ 2 := ⟨√N, by positivity, (sq_sqrt (by positivity)).symm⟩
  obtain ⟨b, b0, rfl⟩ : ∃ b : ℝ, 0 < b ∧ u = b ^ 2 := ⟨√u, by positivity, (sq_sqrt u0.le).symm⟩
  have hθ : b / (a + 2 * b) < 1 / 2 := by rw [div_lt_iff₀ (by positivity)]; linarith
  have θ0 : 0 < b / (a + 2 * b) := by positivity
  have e : 1 - 2 * (b / (a + 2 * b)) = a / (a + 2 * b) := by field_simp; ring
  have m := (tail_moment γ0 χ L hL θ0.le hθ).trans (pow_le_pow_left₀ (by positivity) (inv_sqrt_le θ0.le hθ) _)
  rw [hN, ← exp_nat_mul, e] at m
  rw [ha, ← mul_pow, sqrt_sq (by positivity)] at *
  set θ := b / (a + 2 * b) with hθ'
  set T := a ^ 2 + 2 * (a * b) + 2 * b ^ 2
  have k := mul_le_mul_of_nonneg_left m (exp_pos (-(θ * T))).le
  rw [← exp_add, show -(θ * T) + a ^ 2 * (θ + θ ^ 2 / (a / (a + 2 * b))) = -b ^ 2 by
    simp only [hθ', T]; field_simp; ring] at k
  refine le_trans ?_ k
  rw [mean, mean, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_left_comm, ← exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (prodw_nn χ.w0 x)
  split_ifs with c
  · refine one_le_exp ?_
    rw [mul_div_assoc]
    have := (lt_div_iff₀' (by positivity : 0 < γ ^ 2)).2 c
    nlinarith
  · positivity
end LatticeFold
