import MoulinTracked.Proof.Signs.MhD
import MoulinTracked.Proof.Signs.MhE1

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology MvPolynomial
open scoped Nat NNReal ENNReal

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad Moulin.Proof.Renyi.ChaosExp

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ξ : Type} [Fintype Ξ]

lemma wick_monomial_c (n : ι →₀ ℕ) (a : ℝ) (u : ι → ℝ) :
    wick (monomial n a) u = a * ∏ i, He (n i) (u i) := by
  have e : (monomial n a : MP ι) = a • monomial n (1 : ℝ) := by rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, (wickS0 ι).smul, wick_monomial]

noncomputable def cM (S : Src Ξ ι) (ρ : ℝ) (ξ : Ξ) (i : ι) (k : ℕ) : ℝ := ρ ^ k * h k (S.x ξ i / ρ)

lemma cM_Hm (S : Src Ξ ι) (ρ : ℝ) (ξ : Ξ) (m : ι → ℕ) (u : ι → ℝ) :
    (∏ i, cM S ρ ξ i (m i)) * Hm m u =
      ρ ^ (∑ i, m i) * (∏ i, He (m i) (S.x ξ i / ρ)) / (∏ i, ((m i)! : ℝ)) * ∏ i, He (m i) (u i) := by
  rw [Hm, ← prod_mul_distrib, ← prod_pow_eq_pow_sum, ← prod_mul_distrib, ← prod_div_distrib,
    ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have hk : (0 : ℝ) < ((m i)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hs : √((m i)! : ℝ) * √((m i)! : ℝ) = ((m i)! : ℝ) := Real.mul_self_sqrt hk.le
  have hs0 : √((m i)! : ℝ) ≠ 0 := (Real.sqrt_pos.2 hk).ne'
  unfold cM h
  rw [mul_assoc, div_mul_div_comm, hs]
  ring

lemma wick_projK_eq (S : Src Ξ ι) (ρ : ℝ) (K : ℕ) (u : ι → ℝ) :
    wick (projK S ρ K) u = ∑ m ∈ piAntidiag (univ : Finset ι) K,
      ∑ ξ, S.w ξ * ((∏ i, cM S ρ ξ i (m i)) * Hm m u) := by
  unfold projK
  rw [(wickS0 ι).sum]
  refine sum_congr rfl fun m hm => ?_
  have hK : ∑ i, m i = K := (mem_piAntidiag.1 hm).1
  rw [wick_monomial_c]
  simp only [cM_Hm, hK, Finsupp.coe_equivFunOnFinite_symm]
  unfold Src.Ex
  rw [mul_sum, sum_div, sum_mul]
  exact sum_congr rfl fun ξ _ => by ring

lemma wick_projK_zero (S : Src Ξ ι) (ρ : ℝ) (u : ι → ℝ) : wick (projK S ρ 0) u = 1 := by
  rw [wick_projK_eq, piAntidiag_zero, sum_singleton]
  simp [cM, h_zero, Hm_zero, S.sum_w]

theorem tendsto_rem (S : Src Ξ ι) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    Tendsto (fun n => ∫ u, (S.F ρ u - ∑ K ∈ range n, wick (projK S ρ K) u) ^ 2 ∂(γ ι)) atTop (𝓝 0) := by
  set D : Ξ → ℕ → (ι → ℝ) → ℝ := fun ξ n u => (∏ i, mehler ρ (u i) (S.x ξ i / ρ)) -
    ∑ m ∈ Tn n, (∏ i, cM S ρ ξ i (m i)) * Hm m u with hD
  have hT : ∀ ξ, Tendsto (fun n => ∫ u, D ξ n u ^ 2 ∂(γ ι)) atTop (𝓝 0) := fun ξ =>
    tendsto_prodI (f := fun i y => mehler ρ y (S.x ξ i / ρ)) (c := cM S ρ ξ)
      (fun i => (mehler_cont ρ _).measurable) (fun i => (herm_mehlerl2 ρ _ hρ.le hρ1).1)
      (fun i k => herm_mehlerint ρ _ k hρ.le hρ1) (fun i => mehler_parseval hρ.le hρ1 _)
  have hM : ∀ ξ n, MemLp (D ξ n) 2 (γ ι) := fun ξ n =>
    (memLp_prodI (f := fun i y => mehler ρ y (S.x ξ i / ρ)) (fun i => (mehler_cont ρ _).measurable)
      (fun i => (herm_mehlerl2 ρ _ hρ.le hρ1).1)).sub
      (memLp_finsetSum _ fun m _ => (memLp_Hm m).const_mul _)
  have e : ∀ n u, S.F ρ u - ∑ K ∈ range n, wick (projK S ρ K) u = ∑ ξ, S.w ξ * D ξ n u := by
    intro n u
    rw [srcF_eq S hρ hρ1, Src.Ex]
    simp only [hD, mul_sub, sum_sub_distrib, wick_projK_eq]
    congr 1
    rw [← sum_Tn n (fun m => ∑ ξ, S.w ξ * ((∏ i, cM S ρ ξ i (m i)) * Hm m u)), sum_comm]
    exact sum_congr rfl fun ξ _ => (mul_sum _ _ _).symm
  have hlim : Tendsto (fun n => (Fintype.card Ξ : ℝ) * ∑ ξ, S.w ξ ^ 2 * ∫ u, D ξ n u ^ 2 ∂(γ ι))
      atTop (𝓝 0) := by
    have := (tendsto_finsetSum univ fun ξ _ => (hT ξ).const_mul (S.w ξ ^ 2)).const_mul
      (Fintype.card Ξ : ℝ)
    simpa using this
  refine squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) hlim
  have hi : ∀ ξ, Integrable (fun u => S.w ξ ^ 2 * D ξ n u ^ 2) (γ ι) := fun ξ =>
    (hM ξ n).integrable_sq.const_mul _
  calc ∫ u, (S.F ρ u - ∑ K ∈ range n, wick (projK S ρ K) u) ^ 2 ∂(γ ι)
      ≤ ∫ u, (Fintype.card Ξ : ℝ) * ∑ ξ, S.w ξ ^ 2 * D ξ n u ^ 2 ∂(γ ι) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
          ((integrable_finsetSum _ fun ξ _ => hi ξ).const_mul _) (ae_of_all _ fun u => ?_)
        dsimp only
        rw [e n u]
        have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset Ξ)) (f := fun ξ => S.w ξ * D ξ n u)
        simpa [mul_pow] using this
    _ = (Fintype.card Ξ : ℝ) * ∑ ξ, S.w ξ ^ 2 * ∫ u, D ξ n u ^ 2 ∂(γ ι) := by
        rw [integral_const_mul, integral_finsetSum _ fun ξ _ => hi ξ]
        simp only [integral_const_mul]

theorem parseval_src (S : Src Ξ ι) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    HasSum (fun K => ∫ u, wick (projK S ρ K) u ^ 2 ∂(γ ι)) (∫ u, S.F ρ u ^ 2 ∂(γ ι)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun K => integral_nonneg fun _ => sq_nonneg _]
  have h1 := tendsto_rem S hρ hρ1
  simp only [rem_sq S hρ hρ1] at h1
  have := (tendsto_const_nhds (x := ∫ u, S.F ρ u ^ 2 ∂(γ ι))).sub h1
  simpa using this

theorem rem_tail (S : Src Ξ ι) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (Ks : Finset ℕ) :
    ∫ u, (S.F ρ u - ∑ K ∈ Ks, wick (projK S ρ K) u) ^ 2 ∂(γ ι) =
      ∑' K : {K // K ∉ Ks}, ∫ u, wick (projK S ρ K) u ^ 2 ∂(γ ι) := by
  have hP := parseval_src S hρ hρ1
  have := hP.summable.sum_add_tsum_subtype_compl Ks
  rw [hP.tsum_eq] at this
  rw [rem_sq S hρ hρ1]
  linarith

end MoulinTracked.Proof.Signs
