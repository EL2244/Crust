import Common.Tools.Subgaussian
import Common.Tools.QuadraticBasis
/-! # The tail of the squared length of a linear image, from its norm and its trace -/
noncomputable section
namespace Graupel.Keygen.Whole.Products
open Classical Finset Real Common Common.Subgaussian Filter Topology
open scoped ENNReal
variable {X ι κ : Type} [Fintype ι] [Fintype κ]

/-- The inequality of Cauchy and Schwarz at each coordinate of a combination of vectors. -/
theorem combined_le (d : ι → ℤ) (u : ι → κ → ℤ) : ∑ c, (∑ k, d k * u k c) ^ 2 ≤ (∑ k, d k ^ 2) * ∑ k, ∑ c, u k c ^ 2 := by
  rw [sum_comm (f := fun k c => u k c ^ 2), mul_sum]
  exact sum_le_sum fun c _ => sum_mul_sq_le_sq_mul_sq _ _ _
theorem combined_le₂ {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (d : ι → ι' → ℤ) (u : ι → ι' → κ → κ' → ℤ) :
    ∑ c, ∑ c', (∑ k, ∑ k', d k k' * u k k' c c') ^ 2 ≤ (∑ k, ∑ k', d k k' ^ 2) * ∑ k, ∑ k', ∑ c, ∑ c', u k k' c c' ^ 2 := by
  simpa only [Fintype.sum_prod_type] using combined_le (fun x : ι × ι' => d x.1 x.2) fun x (y : κ × κ') => u x.1 x.2 y.1 y.2

/-- A bound on the stretch of integer vectors holds for real vectors. -/
theorem stretch_real (A : κ → ι → ℝ) {ν : ℝ} (h : ∀ x : ι → ℤ, ∑ c, (∑ k, A c k * x k) ^ 2 ≤ ν * ∑ k, (x k : ℝ) ^ 2)
    (x : ι → ℝ) : ∑ c, (∑ k, A c k * x k) ^ 2 ≤ ν * ∑ k, x k ^ 2 := by
  have pos (N : ℕ) : (0 : ℝ) < N + 1 := by positivity
  have lim (k) : Tendsto (fun N : ℕ => (⌊((N : ℝ) + 1) * x k⌋ : ℝ) / (N + 1)) atTop (𝓝 (x k)) := by
    have low : Tendsto (fun N : ℕ => x k - 1 / ((N : ℝ) + 1)) atTop (𝓝 (x k)) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds (fun N => ?_) fun N => ?_
    · rw [le_div_iff₀ (pos N), sub_mul, one_div, inv_mul_cancel₀ (pos N).ne', mul_comm]
      exact (Int.sub_one_lt_floor _).le
    · rw [div_le_iff₀ (pos N), mul_comm (x k)]; exact Int.floor_le _
  refine le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun c _ => (tendsto_finsetSum _ fun k _ => (lim k).const_mul (A c k)).pow 2)
    ((tendsto_finsetSum _ fun k _ => (lim k).pow 2).const_mul ν) fun N => ?_
  simp only [mul_div_assoc', div_pow, ← sum_div]
  exact div_le_div_of_nonneg_right (h _) (sq_nonneg _)

theorem inv_sqrt_le_ten {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : (√(1 - 0.9 * y))⁻¹ ≤ exp (log 10 * y / 2) := by
  have c := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-log 10)) (sub_nonneg.2 h1) h0 (by ring)
  simp only [smul_eq_mul, exp_zero, exp_neg, exp_log (show (0 : ℝ) < 10 by norm_num)] at c
  rw [← neg_neg (log 10 * y / 2), exp_neg]
  refine inv_anti₀ (exp_pos _) (le_sqrt_of_sq_le ?_)
  rw [← exp_nat_mul, show ((2 : ℕ) : ℝ) * -(log 10 * y / 2) = (1 - y) * 0 + y * -log 10 by push_cast; ring]
  linarith

/-- The squared length of A φ, where A stretches squared lengths by at most ν and has squared entries of sum at most 16 ν. -/
theorem length_tail [Countable X] {P : PMF X} {φ : X → ι → ℝ} (h : Proxy P φ (1 / 2)) (A : κ → ι → ℝ) {ν : ℝ} (pos : 0 < ν)
    (norm : ∀ x : ι → ℝ, ∑ c, (∑ k, A c k * x k) ^ 2 ≤ ν * ∑ k, x k ^ 2) (trace : ∑ c, ∑ k, A c k ^ 2 ≤ 16 * ν) (T : ℝ) :
    mean P (fun x => if ∑ c, (∑ k, A c k * φ x k) ^ 2 ≤ T then 0 else 1) ≤ .ofReal (exp (-(0.9 / ν * T)) * 10 ^ 8) := by
  let M (i j : ι) : ℝ := ∑ c, A c i * A c j
  obtain ⟨e, μ, he, -, form, sum, -⟩ := diagonal M (L := ∑ i, ∑ j, |M i j|)
    (fun i => single_le_sum (f := fun i => ∑ j, |M i j|) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i))
    fun j => sum_le_sum fun i _ => single_le_sum (f := fun j => |M i j|) (fun _ _ => abs_nonneg _) (mem_univ j)
  have len (x : ι → ℝ) : ∑ c, (∑ k, A c k * x k) ^ 2 = ∑ k, μ k * (∑ i, e k i * x i) ^ 2 := by
    rw [← form]
    simp only [M, sq, sum_mul_sum]
    rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
    rw [sum_mul, sum_mul]; exact sum_congr rfl fun c _ => by ring
  have own (k) : μ k = ∑ c, (∑ i, A c i * e k i) ^ 2 := by rw [len]; simp [he]
  have low (k) : 0 ≤ μ k / ν := div_nonneg (own k ▸ sum_nonneg fun _ _ => sq_nonneg _) pos.le
  have high (k) : μ k / ν ≤ 1 := by
    have := norm (e k)
    rw [← own, sum_congr rfl fun i _ => sq (e k i), he, if_pos rfl, mul_one] at this
    exact (div_le_one pos).2 this
  have total : ∑ k, μ k / ν ≤ 16 := by
    rw [← sum_div, div_le_iff₀ pos, sum, sum_comm]; simpa only [sq] using trace
  have quad := h.quad he (μ := fun k => 1.8 * (μ k / ν)) (fun k => by linarith [low k]) fun k => by linarith [high k]
  have same (x) : 0.9 / ν * ∑ c, (∑ k, A c k * φ x k) ^ 2 = ∑ k, 1.8 * (μ k / ν) * (∑ i, e k i * φ x i) ^ 2 / 2 := by
    rw [len, mul_sum]; exact sum_congr rfl fun k _ => by ring
  refine (Subgaussian.markov P _ (t := 0.9 / ν) (by positivity) T).trans ?_
  rw [ENNReal.ofReal_mul (exp_pos _).le]
  simp only [same]
  refine mul_le_mul' le_rfl (quad.trans (ENNReal.ofReal_le_ofReal ?_))
  calc ∏ k, (√(1 - 1 / 2 * (1.8 * (μ k / ν))))⁻¹ ≤ ∏ k, exp (log 10 * (μ k / ν) / 2) :=
        prod_le_prod₀ (fun _ _ => by positivity) fun k _ => by
          rw [show 1 / 2 * (1.8 * (μ k / ν)) = 0.9 * (μ k / ν) by ring]; exact inv_sqrt_le_ten (low k) (high k)
    _ ≤ exp ((8 : ℕ) * log 10) := by
        rw [← exp_sum, ← sum_div, ← mul_sum]
        exact exp_le_exp.2 (by push_cast; nlinarith [log_nonneg (show (1 : ℝ) ≤ 10 by norm_num)])
    _ = 10 ^ 8 := by rw [exp_nat_mul, exp_log (by norm_num)]
end Graupel.Keygen.Whole.Products
