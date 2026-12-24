import MoulinTracked.Proof.Lines35.LibNamesYA
import MoulinTracked.Proof.Lines35.LibNamesYB

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped BigOperators Classical Nat

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs35.Names

open Moulin.Proof.Renyi MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def l1 (R : Finset ι) (K : ℕ) (a : (ι → ℕ) → ℝ) : ℝ := ∑ m ∈ piAntidiag R K, |a m| / √(∏ i, ((m i)! : ℝ))

lemma l1_nonneg (R : Finset ι) (K : ℕ) (a : (ι → ℕ) → ℝ) : 0 ≤ l1 R K a := sum_nonneg fun _ _ => by positivity

lemma coeff_cp {U : Matrix ι ι ℝ} (hU : Flat U) (R : Finset ι) (K : ℕ) (a : (ι → ℕ) → ℝ) (β : ι → ℕ) :
    |(lin Uᵀ (cp R K a)).coeff (Finsupp.equivFunOnFinite.symm β)| ≤
      l1 R K a * (√(1 / (Fintype.card ι : ℝ)) ^ K * if ∑ c, β c = K then (Nat.multinomial univ β : ℝ) else 0) := by
  rw [cp, map_sum, coeff_sum, l1, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
  obtain ⟨h1, h2⟩ := mem_piAntidiag.1 hm
  have hK : ∑ i, m i = K := h1 ▸ (sum_subset (subset_univ R) fun i _ hi => by_contra fun h => hi (h2 i h)).symm
  rw [show ∀ c : ℝ, monomial (Finsupp.equivFunOnFinite.symm m) c =
    c • monomial (Finsupp.equivFunOnFinite.symm m) (1 : ℝ) from fun c => by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, coeff_smul, smul_eq_mul, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), ← hK]
  exact mul_le_mul_of_nonneg_left (coeff_rot hU m β) (by positivity)

lemma even_form {U : Matrix ι ι ℝ} (hU : Flat U) (R : Finset ι) (J : ℕ) (a : (ι → ℕ) → ℝ) :
    piP (lin Uᵀ (cp R (2 * J) a)) = ∑ g ∈ piAntidiag (univ : Finset ι) J,
      (lin Uᵀ (cp R (2 * J) a)).coeff (Finsupp.equivFunOnFinite.symm fun c => 2 * g c) •
        monomial (Finsupp.equivFunOnFinite.symm fun c => 2 * g c) (1 : ℝ) := by
  ext n
  obtain ⟨β, rfl⟩ := Finsupp.equivFunOnFinite.symm.surjective n
  rw [alg.coeff_piP, coeff_sum]
  simp only [coeff_smul, coeff_monomial, EmbeddingLike.apply_eq_iff_eq, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finsupp.equivFunOnFinite_symm_apply_apply]
  by_cases he : ∀ i, Even (β i)
  · obtain ⟨g, rfl⟩ : ∃ g : ι → ℕ, β = fun c => 2 * g c := ⟨fun c => β c / 2, funext fun c => (Nat.two_mul_div_two_of_even (he c)).symm⟩
    rw [if_pos he]
    have inj : ∀ g' : ι → ℕ, ((fun c => 2 * g' c) = fun c => 2 * g c) ↔ g' = g := fun g' =>
      ⟨fun h => funext fun c => by have := congrFun h c; omega, fun h => by rw [h]⟩
    simp only [inj, sum_ite_eq']
    split_ifs with hm
    · rfl
    · have h := coeff_cp hU R (2 * J) a fun c => 2 * g c
      rw [if_neg fun h' => hm (mem_piAntidiag.2 ⟨by
        rw [← mul_sum] at h'; exact Nat.eq_of_mul_eq_mul_left (by norm_num) h', fun _ _ => mem_univ _⟩), mul_zero, mul_zero] at h
      exact abs_nonpos_iff.1 h
  · rw [if_neg he, sum_eq_zero fun g _ => if_neg fun h => he fun i => by rw [← h]; exact even_two_mul _]

theorem mom_l1 {U : Matrix ι ι ℝ} (hU : Flat U) (R : Finset ι) (J p : ℕ) (a : (ι → ℕ) → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∫ y, Pi (rot U (chaos R (2 * J) a)) y ^ p ∂(γ ι) ≤
      (l1 R (2 * J) a * ((2 * J)! / (Fintype.card ι : ℝ) ^ J)) ^ p * (Nat.multinomial univ (fun _ : Fin p => J) *
        ((∑ n ∈ range (p * J + 1), Gn n * τ ^ n) ^ Fintype.card ι / τ ^ (p * J))) := by
  set c := l1 R (2 * J) a * ((2 * J)! / (Fintype.card ι : ℝ) ^ J) with hc
  have c0 : 0 ≤ c := mul_nonneg (l1_nonneg _ _ _) (by positivity)
  set b : (ι → ℕ) → ℝ := fun g => (lin Uᵀ (cp R (2 * J) a)).coeff (Finsupp.equivFunOnFinite.symm fun c => 2 * g c) *
    ∏ c, √((2 * g c)! : ℝ) with hb
  have sp : ∀ g : ι → ℕ, 0 < ∏ c, √((2 * g c)! : ℝ) := fun g => prod_pos fun c _ => by positivity
  have hF : ∀ y, Pi (rot U (chaos R (2 * J) a)) y = ∑ g ∈ piAntidiag (univ : Finset ι) J, b g * ∏ c, h (2 * g c) (y c) := by
    intro y
    rw [← (wickS0 ι).cp, (wickS0 ι).pi_rot U _ hU.orth, even_form hU, (wickS0 ι).sum]
    refine sum_congr rfl fun g _ => ?_
    rw [(wickS0 ι).smul, wick_monomial]
    simp only [hb, h, prod_div_distrib, Finsupp.equivFunOnFinite_symm_apply_apply]
    have := (sp g).ne'
    field_simp
  have hb' : ∀ g ∈ piAntidiag (univ : Finset ι) J, |b g| ≤ c / ∏ c, √((2 * g c)! : ℝ) := by
    intro g hg
    have hs : ∑ c, 2 * g c = 2 * J := by rw [← mul_sum]; exact congrArg _ (mem_piAntidiag.1 hg).1
    have h := coeff_cp hU R (2 * J) a fun c => 2 * g c
    rw [if_pos hs, pow_mul, Real.sq_sqrt (by positivity)] at h
    have k : (∏ c, ((2 * g c)! : ℝ)) * Nat.multinomial univ (fun c => 2 * g c) = (2 * J)! := by
      rw [← hs]; exact_mod_cast Nat.multinomial_spec univ fun c => 2 * g c
    have k2 : (∏ c, √((2 * g c)! : ℝ)) * (∏ c, √((2 * g c)! : ℝ)) = ∏ c, ((2 * g c)! : ℝ) := by
      rw [← prod_mul_distrib]; exact prod_congr rfl fun c _ => Real.mul_self_sqrt (Nat.cast_nonneg _)
    rw [hb, abs_mul, abs_of_pos (sp g), le_div_iff₀ (sp g), mul_assoc, k2]
    refine (mul_le_mul_of_nonneg_right h (prod_nonneg fun c _ => Nat.cast_nonneg _)).trans (le_of_eq ?_)
    rw [hc, ← k, one_div, inv_pow]; ring
  have am : ∀ (G : Fin p → ι → ℕ) c, AllMom γ1 fun y => ∏ i, h (2 * G i c) y := fun G c => AllMom.prod _ fun i _ => allMom_h _
  have e : ∀ y : ι → ℝ, Pi (rot U (chaos R (2 * J) a)) y ^ p =
      ∑ G ∈ Fintype.piFinset (fun _ : Fin p => piAntidiag (univ : Finset ι) J),
        (∏ i, b (G i)) * ∏ c, (fun c z => ∏ i, h (2 * G i c) z) c (y c) := fun y => by
    rw [hF, sum_pow']
    exact sum_congr rfl fun G _ => by rw [prod_mul_distrib, prod_comm]
  simp only [e]
  rw [integral_finsetSum _ fun G _ => ((allMom_prod (am G)).const_mul _).integrable]
  refine le_trans (sum_le_sum fun G hG => ?_) (le_trans (le_of_eq (mul_sum _ _ _).symm)
    (mul_le_mul_of_nonneg_left (count_le (ι := ι) p J Gn Gn_nonneg hτ) (pow_nonneg c0 p)))
  rw [integral_const_mul, γ, integral_fintype_prod_eq_prod (fun c z => ∏ i, h (2 * G i c) z)]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_prod, abs_prod]
  have h1 : ∏ i, |b (G i)| ≤ ∏ i, c / ∏ c, √((2 * G i c)! : ℝ) :=
    prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => hb' _ (Fintype.mem_piFinset.1 hG i)
  refine (mul_le_mul_of_nonneg_right h1 (prod_nonneg fun c _ => abs_nonneg _)).trans ?_
  rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, prod_comm, div_mul_eq_mul_div, mul_div_assoc,
    ← prod_div_distrib]
  exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun c _ => by positivity) fun c _ => mixed fun i => G i c) (pow_nonneg c0 p)

def LamOK (H J p : ℕ) (Lam : ℝ) : Prop := 0 ≤ Lam ∧ ∃ τ : ℝ, 0 < τ ∧
  ((2 * J)! / (H : ℝ) ^ J) ^ p * (Nat.multinomial univ (fun _ : Fin p => J) *
    ((∑ n ∈ range (p * J + 1), Gn n * τ ^ n) ^ H / τ ^ (p * J))) ≤ Lam ^ p

theorem one_l1 {U : Matrix ι ι ℝ} (hU : Flat U) {J p : ℕ} (hp : Even p) (hp0 : p ≠ 0) {Lam : ℝ}
    (hL : LamOK (Fintype.card ι) J p Lam) (R : Finset ι) (a : (ι → ℕ) → ℝ) :
    nrm (γ ι) p (Pi (rot U (chaos R (2 * J) a))) ≤ Lam * l1 R (2 * J) a := by
  obtain ⟨L0, τ, hτ, h⟩ := hL
  refine le_of_pow_le_pow_left₀ hp0 (mul_nonneg L0 (l1_nonneg _ _ _)) ?_
  rw [nrm_pow_nat hp hp0]
  refine (mom_l1 hU R J p a hτ).trans ?_
  rw [mul_pow, mul_pow, mul_assoc, mul_comm (Lam ^ p)]
  exact mul_le_mul_of_nonneg_left h (pow_nonneg (l1_nonneg _ _ _) p)

end MoulinTracked.Proof.Signs35.Names
