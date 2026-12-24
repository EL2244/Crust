import MoulinTracked.Proof.Signs.MhB
import MoulinTracked.Proof.Signs.PSrc
import Moulin.Proof.Renyi.Chaos

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped Nat NNReal ENNReal

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ξ : Type} [Fintype Ξ]

lemma wick_monomial (n : ι →₀ ℕ) (u : ι → ℝ) : wick (monomial n (1 : ℝ)) u = ∏ i, He (n i) (u i) := by
  unfold wick
  rw [support_monomial, if_neg one_ne_zero, sum_singleton, coeff_monomial, if_pos rfl, one_mul]

lemma projK_coeff (S : Src Ξ ι) (ρ : ℝ) (K : ℕ) (n : ι →₀ ℕ) :
    (projK S ρ K).coeff n = if ∑ i, n i = K then
      ρ ^ K * S.Ex (fun x => ∏ i, He (n i) (x i / ρ)) / ∏ i, ((n i)! : ℝ) else 0 := by
  unfold projK
  rw [coeff_sum]
  by_cases hn : ∑ i, n i = K
  · rw [if_pos hn, sum_eq_single (Finsupp.equivFunOnFinite n)]
    · rw [coeff_monomial, if_pos (by simp)]
      simp [Finsupp.equivFunOnFinite_apply]
    · intro m _ hm
      rw [coeff_monomial, if_neg]
      intro h
      apply hm
      rw [← h]
      simp
    · intro hnot
      exfalso
      apply hnot
      rw [mem_piAntidiag]
      exact ⟨by simpa [Finsupp.equivFunOnFinite_apply] using hn, fun i _ => mem_univ i⟩
  · rw [if_neg hn]
    refine sum_eq_zero fun m hm => ?_
    rw [coeff_monomial, if_neg]
    intro h
    apply hn
    rw [mem_piAntidiag] at hm
    rw [← h]
    simpa using hm.1

lemma int_wick_projK (S : Src Ξ ι) (ρ : ℝ) (K : ℕ) (n : ι →₀ ℕ) :
    Integrable (fun u => wick (projK S ρ K) u * ∏ i, He (n i) (u i)) (γ ι) ∧
    ∫ u, wick (projK S ρ K) u * ∏ i, He (n i) (u i) ∂(γ ι) =
      if ∑ i, n i = K then ρ ^ K * S.Ex (fun x => ∏ i, He (n i) (x i / ρ)) else 0 := by
  have ew : (fun u => wick (projK S ρ K) u * ∏ i, He (n i) (u i)) =
      (wick (projK S ρ K)) * (wick (monomial n (1 : ℝ))) := by
    funext u; simp only [Pi.mul_apply, wick_monomial]
  rw [ew]
  refine ⟨?_, ?_⟩
  · have h1 := (wickS0 ι).memLp (projK S ρ K) 2
    have h2 := (wickS0 ι).memLp (monomial n (1 : ℝ)) 2
    exact MemLp.integrable_mul (p := (2 : ℝ≥0∞)) (q := (2 : ℝ≥0∞)) (by exact_mod_cast h1)
      (by exact_mod_cast h2)
  · have e2 : ∫ u, ((wick (projK S ρ K)) * (wick (monomial n (1 : ℝ)))) u ∂(γ ι) =
        fis (projK S ρ K) (monomial n (1 : ℝ)) := (wickS0 ι).inner _ _
    rw [e2, alg.symm, alg.eq_sum _ _ {n} (by
      intro m hm; rw [support_monomial, if_neg one_ne_zero] at hm; exact hm)]
    rw [sum_singleton, coeff_monomial, if_pos rfl, projK_coeff]
    unfold mfac
    split_ifs with h
    · have : (∏ i, ((n i)! : ℝ)) ≠ 0 := prod_ne_zero_iff.2 fun i _ => by positivity
      field_simp
    · simp

theorem projK_chaos (S : Src Ξ ι) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (K : ℕ) (q : MP ι)
    (hq : q.IsHomogeneous K) :
    ∫ u, (S.F ρ u - wick (projK S ρ K) u) * wick q u ∂(γ ι) = 0 := by
  have e : ∀ u, (S.F ρ u - wick (projK S ρ K) u) * wick q u =
      ∑ n ∈ q.support, q.coeff n * (S.F ρ u * ∏ i, He (n i) (u i) -
        wick (projK S ρ K) u * ∏ i, He (n i) (u i)) := fun u => by
    unfold wick
    rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    ring
  simp_rw [e]
  have hI : ∀ n ∈ q.support, Integrable (fun u => q.coeff n * (S.F ρ u * ∏ i, He (n i) (u i) -
      wick (projK S ρ K) u * ∏ i, He (n i) (u i))) (γ ι) := fun n _ =>
    ((int_F_He S hρ hρ1 (⇑n)).1.sub (int_wick_projK S ρ K n).1).const_mul _
  rw [integral_finsetSum _ hI]
  refine sum_eq_zero fun n hn => ?_
  rw [integral_const_mul, integral_sub (int_F_He S hρ hρ1 (⇑n)).1 (int_wick_projK S ρ K n).1,
    (int_F_He S hρ hρ1 (⇑n)).2, (int_wick_projK S ρ K n).2]
  have hdeg : ∑ i, n i = K := by
    by_contra hc
    apply (mem_support_iff.1 hn)
    exact hq.coeff_eq_zero (by rw [Finsupp.degree_eq_sum]; exact hc)
  rw [if_pos hdeg, hdeg]
  ring

lemma projK_hom (S : Src Ξ ι) (ρ : ℝ) (K : ℕ) : (projK S ρ K).IsHomogeneous K := by
  unfold projK
  refine IsHomogeneous.sum _ _ _ fun m hm => isHomogeneous_monomial _ ?_
  rw [mem_piAntidiag] at hm
  rw [Finsupp.degree_eq_sum, Finsupp.coe_equivFunOnFinite_symm]
  simpa using hm.1

theorem projK_orth (S : Src Ξ ι) (ρ : ℝ) {K K' : ℕ} (hK : K ≠ K') (q : MP ι)
    (hq : q.IsHomogeneous K') :
    ∫ u, wick (projK S ρ K) u * wick q u ∂(γ ι) = 0 := by
  rw [(wickS0 ι).inner, alg.orth_deg K K' _ _ (projK_hom S ρ K) hq hK]

end MoulinTracked.Proof.Signs
