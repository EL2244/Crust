import Moulin.Proof.Renyi.ChaosTay

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped ENNReal NNReal Nat

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Moulin.Proof.Renyi.Shift

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma exp_partial {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : ∑ j ∈ range n, x ^ j / j ! ≤ Real.exp x :=
  Real.sum_le_exp_of_nonneg hx n

lemma transl_sub {k : ℕ} {p : MP ι} (hp : Dg k p) (v : ι → ℝ) :
    transl v p - p = ∑ j ∈ range k, ((((j + 1)! : ℕ) : ℝ)⁻¹) • dvn v (j + 1) p := by
  rw [taylor hp, tay, Finset.sum_range_succ']; simp [dvn_zero]

lemma dvn_hom (A : Alg ι) {K : ℕ} {p : MP ι} (hp : p.IsHomogeneous K) (v : ι → ℝ) (j : ℕ) :
    (dvn v j p).IsHomogeneous (K - j) := by
  induction j with
  | zero => simpa [dvn_zero]
  | succ j ih => rw [dvn_succ]; exact A.dv_hom v _ _ ih

lemma fis_dvn (A : Alg ι) {k : ℕ} {p : MP ι} (hp : Dg k p) (v : ι → ℝ) (j : ℕ) :
    fis (dvn v j p) (dvn v j p) ≤ (sqn v * k) ^ j * fis p p := by
  have h := nn_dvn A hp v j
  have h0 : 0 ≤ sqn v * k := mul_nonneg (sqn_nonneg v) (Nat.cast_nonneg k)
  rw [← nn_sq A, ← nn_sq A p]
  calc _ ≤ (√(sqn v * k) ^ j * nn p) ^ 2 := by gcongr; exact nn_nonneg _
    _ = _ := by rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul, Real.sq_sqrt h0]

lemma fis_orth_series (A : Alg ι) {K K' : ℕ} {p : MP ι} (hp : p.IsHomogeneous K') (hD : Dg K p)
    (v : ι → ℝ) (c : ℕ → ℝ) (hc : ∀ j, 0 ≤ c j ∧ c j ≤ ((j ! : ℕ) : ℝ)⁻¹) (n : ℕ) (hn : n ≤ K' + 1) :
    fis (∑ j ∈ range n, c j • dvn v j p) (∑ j ∈ range n, c j • dvn v j p) ≤
      min (Real.exp (sqn v * K)) (Real.exp (2 * √(sqn v * K))) * fis p p := by
  have h0 : 0 ≤ sqn v * K := mul_nonneg (sqn_nonneg v) (Nat.cast_nonneg K)
  have hpp := A.nonneg p
  rw [min_mul_of_nonneg _ _ hpp]
  refine le_min ?_ ?_
  · rw [A.pyth]
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (exp_partial h0 n) hpp)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [A.smul_left, A.smul_right]
      have h1 := fis_dvn A hD v j
      have hf : (1 : ℝ) ≤ (j ! : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero j)
      have h2 : c j ≤ 1 := (hc j).2.trans (inv_le_one_of_one_le₀ hf)
      have := (hc j).1; have := A.nonneg (dvn v j p)
      calc c j * (c j * fis (dvn v j p) (dvn v j p))
          ≤ ((j ! : ℕ) : ℝ)⁻¹ * (1 * ((sqn v * K) ^ j * fis p p)) := by
            gcongr; exact (hc j).2
        _ = _ := by ring
    · intro a ha b hb hab
      rw [A.smul_left, A.smul_right, A.orth_deg _ _ _ _ (dvn_hom A hp v a) (dvn_hom A hp v b)]
      · simp
      · have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega
  · have h1 : nn (∑ j ∈ range n, c j • dvn v j p) ≤ Real.exp √(sqn v * K) * nn p := by
      refine (nn_sum A _ _).trans (le_trans ?_
        (mul_le_mul_of_nonneg_right (exp_partial (Real.sqrt_nonneg _) n) (nn_nonneg p)))
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [nn_smul A, abs_of_nonneg (hc j).1]
      have := nn_nonneg (dvn v j p)
      calc c j * nn (dvn v j p) ≤ ((j ! : ℕ) : ℝ)⁻¹ * (√(sqn v * K) ^ j * nn p) := by
            gcongr
            · exact (hc j).2
            · exact nn_dvn A hD v j
        _ = _ := by ring
    rw [← nn_sq A, ← nn_sq A p]
    calc _ ≤ (Real.exp √(sqn v * K) * nn p) ^ 2 := by gcongr; exact nn_nonneg _
      _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; norm_num

theorem fis_transl (A : Alg ι) {K : ℕ} {p : MP ι} (hp : p.IsHomogeneous K) (v : ι → ℝ) :
    fis (transl v p) (transl v p) ≤
      min (Real.exp (sqn v * K)) (Real.exp (2 * √(sqn v * K))) * fis p p := by
  rw [taylor (Dg.of_hom hp), tay]
  exact fis_orth_series A hp (Dg.of_hom hp) v _ (fun j => ⟨by positivity, le_rfl⟩) _ le_rfl

theorem fis_transl_sub (A : Alg ι) {K : ℕ} {p : MP ι} (hp : p.IsHomogeneous K) (v : ι → ℝ) :
    fis (transl v p - p) (transl v p - p) ≤
      min (Real.exp (sqn v * K)) (Real.exp (2 * √(sqn v * K))) * fis (dv v p) (dv v p) := by
  rw [transl_sub (Dg.of_hom hp)]
  simp only [dvn_succ']
  refine fis_orth_series A (A.dv_hom v K p hp) ((Dg.of_hom hp).dv A v) v _ (fun j => ⟨by positivity, ?_⟩) K
    (by omega)
  gcongr; omega

end Moulin.Proof.Renyi.Shift
