import MoulinTracked.Proof.Lines35.QuadGauss

open MeasureTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Lines35.Quad

open Moulin.Proof.Renyi

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Matrix ι ι ℝ}

def c4 {K : Type} [Field K] (b : K) (N : ℕ) : K := (∑ i ∈ range N, b ^ i / (i + 4) + b ^ N / (1 - b)) / 2

lemma log_le {x b : ℝ} (hx : |x| ≤ b) (hb : b < 1) (N : ℕ) :
    -(Real.log (1 - x) / 2) ≤ x / 2 + x ^ 2 / 4 + x ^ 3 / 6 + c4 b N * x ^ 4 := by
  have h := (abs_le.1 (Real.abs_log_sub_add_sum_range_le (hx.trans_lt hb) (3 + N))).1
  have h4 : |x| ^ 4 = x ^ 4 := Even.pow_abs (by decide) x
  have a0 := abs_nonneg x
  rw [sum_range_add] at h
  have h1 : ∑ i ∈ range N, x ^ (3 + i + 1) / (((3 + i : ℕ) : ℝ) + 1) ≤ (∑ i ∈ range N, b ^ i / (i + 4)) * x ^ 4 := by
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [show (((3 + i : ℕ) : ℝ) + 1) = i + 4 by push_cast; ring, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ((le_abs_self _).trans ?_) (by positivity)
    rw [abs_pow, show 3 + i + 1 = i + 4 by ring, pow_add, h4]
    gcongr
  have h2 : |x| ^ (3 + N + 1) / (1 - |x|) ≤ b ^ N / (1 - b) * x ^ 4 := by
    rw [show 3 + N + 1 = N + 4 by ring, pow_add, h4, div_mul_eq_mul_div]
    have : 0 ≤ b := a0.trans hx
    gcongr
  simp only [sum_range_succ, range_zero, sum_empty] at h
  norm_num at h
  unfold c4
  push_cast at h1
  linarith

lemma eig_le (hn : ∀ i j, 0 ≤ J i j) {f : ι → ℝ} (hf : ∀ i, 0 < f i) {μ : ℝ} (hμ : ∀ i, (J *ᵥ f) i ≤ μ * f i)
    {v : ι → ℝ} {ν : ℝ} (hv : v ≠ 0) (h : J *ᵥ v = ν • v) : |ν| ≤ μ := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => |v i| / f i) ⟨j, mem_univ j⟩
  set m := |v i| / f i
  have m0 : 0 < m := (div_pos (abs_pos.2 hj) (hf j)).trans_le (hi j (mem_univ j))
  have e : |v i| = m * f i := (div_mul_cancel₀ _ (hf i).ne').symm
  have h1 : |ν| * |v i| ≤ m * (μ * f i) := by
    rw [← abs_mul, ← smul_eq_mul, ← Pi.smul_apply, ← h]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (hμ i) m0.le))
    simp only [mulVec, dotProduct, mul_sum]
    refine sum_le_sum fun k _ => ?_
    rw [abs_mul, abs_of_nonneg (hn i k), mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hf k)).1 (hi k (mem_univ k))) (hn i k)
  rw [e] at h1
  exact le_of_mul_le_mul_right (by linarith) (mul_pos m0 (hf i))

lemma tr_pow {U : Matrix ι ι ℝ} {ν : ι → ℝ} (hU : Uᵀ * U = 1) (hJ : J = U * diagonal ν * Uᵀ) (n : ℕ) :
    (J ^ n).trace = ∑ i, ν i ^ n := by
  have h : J ^ n = U * diagonal ν ^ n * Uᵀ := by
    induction n with
    | zero => simp [mul_eq_one_comm.1 hU]
    | succ n ih =>
      rw [pow_succ, ih, hJ, pow_succ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]
  rw [h, trace_mul_cycle, hU, Matrix.one_mul, diagonal_pow, trace_diagonal]
  rfl

theorem quad_gen (hs : Jᵀ = J) (h0 : ∀ i, J i i = 0) (hn : ∀ i j, 0 ≤ J i j) {f : ι → ℝ} (hf : ∀ i, 0 < f i) {μ : ℝ}
    (hμ : ∀ i, (J *ᵥ f) i ≤ μ * f i) {t b T2 T3 T4 : ℝ} (ht : 0 ≤ t) (hb : 2 * t * μ ≤ b) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (N : ℕ) (h2 : (J ^ 2).trace ≤ T2) (h3 : (J ^ 3).trace ≤ T3) (h4 : (J ^ 4).trace ≤ T4) :
    avg (fun ζ : ι → Bool => Real.exp (t * qf J (sgn ζ))) ≤
      Real.exp (t ^ 2 * T2 + (2 * t) ^ 3 * T3 / 6 + c4 b N * (2 * t) ^ 4 * T4) := by
  have hH : J.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hs]
  set U : Matrix ι ι ℝ := (hH.eigenvectorUnitary : Matrix ι ι ℝ)
  set ν := hH.eigenvalues
  have hU : U * Uᵀ = 1 := by
    have := hH.eigenvectorUnitary.2.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have hJ : J = U * diagonal ν * Uᵀ := by
    have := hH.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have hν : ∀ i, |2 * (t * ν i)| ≤ b := fun i => by
    have := eig_le hn hf hμ (fun e => (hH.eigenvectorBasis.orthonormal.ne_zero i) (by ext k; exact congrFun e k))
      (hH.mulVec_eigenvectorBasis i)
    rw [abs_mul, abs_mul, abs_of_nonneg ht, abs_two]
    nlinarith
  have tr := tr_pow (mul_eq_one_comm.1 hU) hJ
  have t1 : ∑ i, ν i = 0 := by simpa [trace, h0] using (tr 1).symm
  have hc : 0 ≤ c4 b N := by
    have : 0 < 1 - b := by linarith
    unfold c4; positivity
  have key := signs_le hs h0 t
  rw [gauss_eq hU hJ fun i => (le_abs_self _).trans_lt ((hν i).trans_lt hb1)] at key
  simp only [ex] at key
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => (Real.exp_pos _).le, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  rw [avg, div_le_iff₀' (by positivity)]
  refine key.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
  refine (sum_le_sum fun i _ => log_le (hν i) hb1 N).trans ?_
  have e : ∑ i, (2 * (t * ν i) / 2 + (2 * (t * ν i)) ^ 2 / 4 + (2 * (t * ν i)) ^ 3 / 6 + c4 b N * (2 * (t * ν i)) ^ 4) =
      t * ∑ i, ν i + t ^ 2 * ∑ i, ν i ^ 2 + (2 * t) ^ 3 / 6 * ∑ i, ν i ^ 3 + c4 b N * (2 * t) ^ 4 * ∑ i, ν i ^ 4 := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e, t1, ← tr 2, ← tr 3, ← tr 4]
  have := mul_le_mul_of_nonneg_left h2 (sq_nonneg t)
  have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (2 * t) ^ 3 / 6 by positivity)
  have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ c4 b N * (2 * t) ^ 4 by positivity)
  linarith

end MoulinTracked.Proof.Lines35.Quad
