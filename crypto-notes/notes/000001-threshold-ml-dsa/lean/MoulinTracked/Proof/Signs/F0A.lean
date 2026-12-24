import MoulinTracked.Proof.Signs.MhC
open Moulin.Proof.Renyi

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped Nat NNReal ENNReal

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ξ Θ : Type} [Fintype Ξ] [Fintype Θ]

noncomputable def momP (w : Θ → ℝ) (τ : Θ → ι → ℝ) (K : ℕ) : MP ι :=
  ∑ m ∈ piAntidiag (univ : Finset ι) K, monomial (Finsupp.equivFunOnFinite.symm m)
    ((∑ θ, w θ * ∏ i, He (m i) (τ θ i)) / ∏ i, ((m i)! : ℝ))

lemma momP_coeff (w : Θ → ℝ) (τ : Θ → ι → ℝ) (K : ℕ) (n : ι →₀ ℕ) :
    (momP w τ K).coeff n = if ∑ i, n i = K then
      (∑ θ, w θ * ∏ i, He (n i) (τ θ i)) / ∏ i, ((n i)! : ℝ) else 0 := by
  unfold momP
  rw [coeff_sum]
  by_cases hn : ∑ i, n i = K
  · rw [if_pos hn, sum_eq_single (Finsupp.equivFunOnFinite n)]
    · rw [coeff_monomial, if_pos (by simp)]
      simp [Finsupp.equivFunOnFinite_apply]
    · intro m _ hm
      rw [coeff_monomial, if_neg]
      intro h; apply hm; rw [← h]; simp
    · intro hnot; exfalso; apply hnot
      rw [mem_piAntidiag]
      exact ⟨by simpa [Finsupp.equivFunOnFinite_apply] using hn, fun i _ => mem_univ i⟩
  · rw [if_neg hn]
    refine sum_eq_zero fun m hm => ?_
    rw [coeff_monomial, if_neg]
    intro h; apply hn
    rw [mem_piAntidiag] at hm
    rw [← h]; simpa using hm.1

lemma momP_hom (w : Θ → ℝ) (τ : Θ → ι → ℝ) (K : ℕ) : (momP w τ K).IsHomogeneous K := by
  unfold momP
  refine IsHomogeneous.sum _ _ _ fun m hm => isHomogeneous_monomial _ ?_
  rw [mem_piAntidiag] at hm
  rw [Finsupp.degree_eq_sum, Finsupp.coe_equivFunOnFinite_symm]
  simpa using hm.1

lemma E_wick (w : Θ → ℝ) (τ : Θ → ι → ℝ) (K : ℕ) (q : MP ι) (hq : q.IsHomogeneous K) :
    ∑ θ, w θ * wick q (τ θ) = fis q (momP w τ K) := by
  rw [alg.eq_sum q (momP w τ K) q.support subset_rfl]
  unfold wick
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  have hK : ∑ i, m i = K := by
    have h1 := hq (mem_support_iff.1 hm)
    have e : (Finsupp.weight (1 : ι → ℕ)) m = m.degree := by
      rw [Finsupp.degree_eq_weight_one]; rfl
    rw [e, Finsupp.degree_eq_sum] at h1
    simpa using h1
  rw [momP_coeff, if_pos hK]
  have hf : (0 : ℝ) < ∏ i, ((m i)! : ℝ) := prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos _
  unfold mfac
  rw [show (∏ i, ((m i)! : ℝ)) * q.coeff m * ((∑ θ, w θ * ∏ i, He (m i) (τ θ i)) / ∏ i, ((m i)! : ℝ)) =
      q.coeff m * ∑ θ, w θ * ∏ i, He (m i) (τ θ i) by field_simp, mul_sum]
  exact sum_congr rfl fun θ _ => by ring

lemma dg_mul_orth (ε : ι → Bool) {U : Matrix ι ι ℝ} (hU : U * Uᵀ = 1) :
    (dg ε * U) * (dg ε * U)ᵀ = 1 := by
  have hd : dg ε * dg ε = 1 := by
    unfold dg
    rw [diagonal_mul_diagonal]
    ext i j
    simp only [diagonal_apply, one_apply]
    split_ifs <;> simp [sgn]; split <;> norm_num
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU, Matrix.one_mul]
  unfold dg at hd ⊢
  rw [diagonal_transpose, hd]

lemma flip_eq (ε : ι → Bool) (y : ι → ℝ) : Moulin.Proof.Renyi.flip ε y = dg ε *ᵥ y := by
  funext i
  simp [Moulin.Proof.Renyi.flip, dg, mulVec_diagonal]

theorem projK_rot (S : Src Ξ ι) {ρ : ℝ} (hρ : ρ ≠ 0) {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1)
    (w : Θ → ℝ) (τ : Θ → ι → ℝ)
    (hS : ∀ f, S.Ex f = ∑ θ, w θ * avg (fun ε => f (ρ • Moulin.Proof.Renyi.flip ε (U *ᵥ τ θ)))) (K : ℕ) :
    projK S ρ K = ρ ^ K • piP (lin Uᵀ (momP w τ K)) := by
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.1 hU
  have hQ : (piP (lin Uᵀ (momP w τ K))).IsHomogeneous K :=
    alg.piP_hom K _ (alg.lin_hom _ K _ (momP_hom w τ K))
  ext n
  rw [projK_coeff, coeff_smul, smul_eq_mul]
  by_cases hn : ∑ i, n i = K
  · rw [if_pos hn]
    have hf : (0 : ℝ) < ∏ i, ((n i)! : ℝ) := prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos _
    have key : S.Ex (fun x => ∏ i, He (n i) (x i / ρ)) =
        fis (monomial n (1 : ℝ)) (piP (lin Uᵀ (momP w τ K))) := by
      rw [hS]
      have e1 : ∀ θ ε, (∏ i, He (n i) ((ρ • Moulin.Proof.Renyi.flip ε (U *ᵥ τ θ)) i / ρ)) =
          wick (lin (dg ε * U) (monomial n (1 : ℝ))) (τ θ) := fun θ ε => by
        rw [(wickS0 ι).lin _ _ _ (dg_mul_orth ε hU'), wick_monomial, ← Matrix.mulVec_mulVec, ← flip_eq]
        refine prod_congr rfl fun i _ => ?_
        congr 1
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp
      have hq : ∀ ε, (lin (dg ε * U) (monomial n (1 : ℝ))).IsHomogeneous K := fun ε =>
        alg.lin_hom _ K _ (isHomogeneous_monomial _ (by rw [Finsupp.degree_eq_sum]; simpa using hn))
      simp only [e1]
      have e3 : ∀ ε, fis (lin (dg ε * U) (monomial n (1 : ℝ))) (momP w τ K) =
          fis (monomial n (1 : ℝ)) (lin (dg ε) (lin Uᵀ (momP w τ K))) := fun ε => by
        rw [alg.lin_adj, alg.lin_lin, transpose_mul]
        unfold dg
        rw [diagonal_transpose]
      calc ∑ θ, w θ * avg (fun ε => wick (lin (dg ε * U) (monomial n (1 : ℝ))) (τ θ))
          = ∑ ε, (2 ^ Fintype.card ι : ℝ)⁻¹ * ∑ θ, w θ * wick (lin (dg ε * U) (monomial n (1 : ℝ))) (τ θ) := by
            unfold avg
            simp only [div_eq_mul_inv, mul_sum, sum_mul]
            rw [sum_comm]
            exact sum_congr rfl fun ε _ => sum_congr rfl fun θ _ => by ring
        _ = ∑ ε, (2 ^ Fintype.card ι : ℝ)⁻¹ * fis (monomial n (1 : ℝ)) (lin (dg ε) (lin Uᵀ (momP w τ K))) := by
            refine sum_congr rfl fun ε _ => ?_
            rw [E_wick w τ K _ (hq ε), e3]
        _ = fis (monomial n (1 : ℝ)) (piP (lin Uᵀ (momP w τ K))) := by
            unfold piP
            rw [alg.symm (monomial n (1 : ℝ)), alg.smul_left, alg.sum_left, mul_sum]
            exact sum_congr rfl fun ε _ => by rw [alg.symm]
    rw [key, AlgP.fis_monomial]
    unfold mfac
    field_simp
  · rw [if_neg hn]
    have := hQ.coeff_eq_zero (by rw [Finsupp.degree_eq_sum]; simpa using hn)
    rw [this, mul_zero]

end MoulinTracked.Proof.Signs
