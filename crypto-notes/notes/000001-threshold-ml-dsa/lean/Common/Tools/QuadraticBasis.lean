import Mathlib
/-! # An orthonormal basis of eigenvectors of a real quadratic form -/
noncomputable section
namespace Common.Subgaussian
open Classical Finset
variable {ι : Type} [Fintype ι]

/-- The form of `M` is `∑ μ_k ⟨e_k, x⟩²`. The eigenvalues add up to the trace, their squares to at most `‖M‖_F²`, and each is at
most `L` in size if each row and column has a sum of sizes of at most `L`. -/
theorem diagonal (M : ι → ι → ℝ) {L : ℝ} (row : ∀ i, ∑ j, |M i j| ≤ L) (col : ∀ j, ∑ i, |M i j| ≤ L) :
    ∃ (e : ι → ι → ℝ) (μ : ι → ℝ), (∀ k l, ∑ i, e k i * e l i = if k = l then 1 else 0) ∧
      (∀ x : ι → ℝ, ∑ i, x i ^ 2 = ∑ k, (∑ i, e k i * x i) ^ 2) ∧
      (∀ x : ι → ℝ, ∑ i, ∑ j, M i j * x i * x j = ∑ k, μ k * (∑ i, e k i * x i) ^ 2) ∧
      ∑ k, μ k = ∑ i, M i i ∧ ∑ k, μ k ^ 2 ≤ ∑ i, ∑ j, M i j ^ 2 ∧ ∀ k, |μ k| ≤ L := by
  set A : Matrix ι ι ℝ := Matrix.of fun i j => (M i j + M j i) / 2 with hAdef
  have hA : A.IsHermitian := by
    ext i j; simp only [A, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]; ring
  set b := hA.eigenvectorBasis
  set μ := hA.eigenvalues
  set e : ι → ι → ℝ := fun k i => (b k).ofLp i
  have he : ∀ k l, ∑ i, e k i * e l i = if k = l then 1 else 0 := by
    intro k l
    have h1 := (orthonormal_iff_ite.1 b.orthonormal) k l
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial] at h1
    rw [← h1]; exact sum_congr rfl fun i _ => mul_comm _ _
  have hc : ∀ i j, ∑ k, e k i * e k j = if i = j then 1 else 0 := by
    intro i j
    have h3 := b.sum_inner_mul_inner (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, map_one, one_mul,
      starRingEnd_apply, star_trivial, PiLp.single_apply] at h3
    rcases eq_or_ne i j with h | h
    · subst h; simpa using h3
    · rw [if_neg h]; rw [if_neg (Ne.symm h)] at h3; exact h3
  have hE : ∀ k i, ∑ j, A i j * e k j = μ k * e k i := by
    intro k i
    have := congrFun (hA.mulVec_eigenvectorBasis k) i
    simpa [Matrix.mulVec, dotProduct] using this
  have hx : ∀ (x : ι → ℝ) j, ∑ k, e k j * ∑ l, e k l * x l = x j := by
    intro x j
    calc ∑ k, e k j * ∑ l, e k l * x l = ∑ l, (∑ k, e k j * e k l) * x l := by
          simp only [mul_sum, sum_mul]; rw [sum_comm]
          exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => by ring
      _ = x j := by simp only [hc, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  have parseval : ∀ x : ι → ℝ, ∑ i, x i ^ 2 = ∑ k, (∑ i, e k i * x i) ^ 2 := by
    intro x
    calc ∑ i, x i ^ 2 = ∑ i, x i * ∑ k, e k i * ∑ l, e k l * x l := sum_congr rfl fun i _ => by rw [hx, sq]
      _ = ∑ k, (∑ i, e k i * x i) ^ 2 := by
          simp only [mul_sum]; rw [sum_comm]
          refine sum_congr rfl fun k _ => ?_
          rw [sq, sum_mul]; exact sum_congr rfl fun i _ => by rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
  have symm : ∀ x : ι → ℝ, ∑ i, ∑ j, M i j * x i * x j = ∑ i, ∑ j, A i j * x i * x j := by
    intro x
    have h1 : ∑ i, ∑ j, M j i * x i * x j = ∑ i, ∑ j, M i j * x i * x j := by
      rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    simp only [A, Matrix.of_apply, add_div, add_mul, sum_add_distrib]
    simp only [div_mul_eq_mul_div, ← sum_div, h1]; ring
  have form : ∀ x : ι → ℝ, ∑ i, ∑ j, A i j * x i * x j = ∑ k, μ k * (∑ i, e k i * x i) ^ 2 := by
    intro x
    set c : ι → ℝ := fun k => ∑ l, e k l * x l with hcdef
    have hx' : ∀ j, ∑ k, e k j * c k = x j := hx x
    calc ∑ i, ∑ j, A i j * x i * x j = ∑ i, ∑ j, ∑ k, A i j * x i * (e k j * c k) :=
          sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [← mul_sum, hx']
      _ = ∑ k, ∑ i, ∑ j, A i j * x i * (e k j * c k) := (sum_congr rfl fun i _ => sum_comm).trans sum_comm
      _ = ∑ k, c k * ∑ i, x i * (μ k * e k i) := sum_congr rfl fun k _ => by
          rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
          rw [← hE k i, mul_sum, mul_sum]; exact sum_congr rfl fun j _ => by ring
      _ = ∑ k, μ k * c k ^ 2 := sum_congr rfl fun k _ => by
          rw [show ∑ i, x i * (μ k * e k i) = μ k * c k by
            simp only [c]; rw [mul_sum]; exact sum_congr rfl fun i _ => by ring]
          ring
  have quad : ∀ k, ∑ i, ∑ j, A i j * e k i * e k j = μ k := by
    intro k
    calc ∑ i, ∑ j, A i j * e k i * e k j = ∑ i, e k i * ∑ j, A i j * e k j := by
          refine sum_congr rfl fun i _ => ?_; rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      _ = μ k * ∑ i, e k i * e k i := by
          simp only [hE]; rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      _ = μ k := by rw [he k k, if_pos rfl, mul_one]
  refine ⟨e, μ, he, parseval, fun x => (symm x).trans (form x), ?_, ?_, ?_⟩
  · calc ∑ k, μ k = ∑ k, ∑ i, ∑ j, A i j * e k i * e k j := sum_congr rfl fun k _ => (quad k).symm
      _ = ∑ i, ∑ j, A i j * ∑ k, e k i * e k j := by
          rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
          rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
          rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
      _ = ∑ i, A i i := by simp only [hc, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
      _ = ∑ i, M i i := sum_congr rfl fun i _ => by simp only [A, Matrix.of_apply]; ring
  · calc ∑ k, μ k ^ 2 = ∑ k, ∑ i, (∑ j, A i j * e k j) ^ 2 := by
          refine sum_congr rfl fun k _ => ?_
          simp only [hE, mul_pow]; rw [← mul_sum]
          have := he k k; rw [if_pos rfl] at this
          rw [show ∑ i, e k i ^ 2 = 1 by rw [← this]; exact sum_congr rfl fun i _ => sq _, mul_one]
      _ = ∑ i, ∑ j, A i j ^ 2 := by
          rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
          rw [parseval (fun j => A i j)]; exact sum_congr rfl fun k _ => by
            congr 1; exact sum_congr rfl fun j _ => mul_comm _ _
      _ ≤ ∑ i, ∑ j, (M i j ^ 2 + M j i ^ 2) / 2 := by
          gcongr with i _ j _
          simp only [A, Matrix.of_apply]; nlinarith [sq_nonneg (M i j - M j i)]
      _ = ∑ i, ∑ j, M i j ^ 2 := by
          simp only [add_div, sum_add_distrib]
          rw [sum_comm (f := fun i j => M j i ^ 2 / 2)]; simp only [← sum_div]; ring
  · intro k
    have hrow : ∀ i, ∑ j, |A i j| ≤ L := by
      intro i
      calc ∑ j, |A i j| ≤ ∑ j, (|M i j| + |M j i|) / 2 := by
            gcongr with j _; simp only [A, Matrix.of_apply, abs_div, abs_two]
            exact div_le_div_of_nonneg_right (abs_add_le _ _) zero_le_two
        _ ≤ L := by rw [← sum_div, sum_add_distrib]; linarith [row i, col i]
    have hsymA : ∀ i j, A i j = A j i := fun i j => by simp only [A, Matrix.of_apply]; ring
    have hone : ∑ i, e k i ^ 2 = 1 := by
      have := he k k; rw [if_pos rfl] at this; rw [← this]; exact sum_congr rfl fun i _ => sq _
    rw [← quad k]
    calc |∑ i, ∑ j, A i j * e k i * e k j| ≤ ∑ i, ∑ j, |A i j| * ((e k i ^ 2 + e k j ^ 2) / 2) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun j _ => ?_))
          rw [abs_mul, abs_mul, mul_assoc]
          gcongr
          nlinarith [sq_nonneg (|e k i| - |e k j|), sq_abs (e k i), sq_abs (e k j), abs_nonneg (e k i), abs_nonneg (e k j)]
      _ = (∑ i, e k i ^ 2 * ∑ j, |A i j| + ∑ j, e k j ^ 2 * ∑ i, |A i j|) / 2 := by
          simp only [mul_add, mul_div_assoc', sum_add_distrib, ← sum_div, mul_sum]
          congr 1; congr 1
          · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
          · rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      _ ≤ (∑ i, e k i ^ 2 * L + ∑ j, e k j ^ 2 * L) / 2 := by
          gcongr with i _ j _
          · exact hrow i
          · calc ∑ i, |A i j| = ∑ i, |A j i| := sum_congr rfl fun i _ => by rw [hsymA]
              _ ≤ L := hrow j
      _ = L := by rw [← sum_mul, hone]; ring
end Common.Subgaussian
