import MoulinTracked.Proof.Lines35.LibNamesYA
import MoulinTracked.Proof.Lines35.LibNamesYB

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped BigOperators Classical Nat

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Lines35.Mix

open Moulin.Proof.Renyi MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem count_w (p J : ℕ) (g : ι → ℕ → ℝ) (hg : ∀ c n, 0 ≤ g c n) {τ : ℝ} (hτ : 0 < τ) :
    ∑ γ ∈ Fintype.piFinset (fun _ : Fin p => piAntidiag (univ : Finset ι) J),
        ∏ c, g c (∑ i, γ i c) * (Nat.multinomial univ fun i => γ i c : ℝ) ≤
      Nat.multinomial univ (fun _ : Fin p => J) * ((∏ c, ∑ n ∈ range (p * J + 1), g c n * τ ^ n) / τ ^ (p * J)) := by
  set q := p * J
  set s : MvPolynomial (Fin p) ℝ := ∑ i, X i with hs
  set d := Finsupp.equivFunOnFinite.symm (fun _ : Fin p => J)
  set M := (range (q + 1)).biUnion fun n => piAntidiag (univ : Finset (Fin p)) n with hM
  let w : ι → (Fin p → ℕ) → ℝ := fun c k => g c (∑ i, k i) * Nat.multinomial univ k
  have w0 : ∀ c k, 0 ≤ w c k := fun c k => mul_nonneg (hg _ _) (Nat.cast_nonneg _)
  have e1 : ∀ c, ∑ n ∈ range (q + 1), C (g c n) * s ^ n = ∑ k ∈ M, C (w c k) * ∏ i, X i ^ k i := fun c => by
    rw [hM, sum_biUnion fun a _ b _ hab => disjoint_left.2 fun k h1 h2 =>
      hab ((mem_piAntidiag.1 h1).1.symm.trans (mem_piAntidiag.1 h2).1)]
    refine sum_congr rfl fun n _ => ?_
    rw [hs, sum_pow_eq_sum_piAntidiag, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    simp only [w]
    rw [show ∑ i, k i = n from (mem_piAntidiag.1 hk).1, map_mul, map_natCast, mul_assoc]
  have e2 : (∏ c : ι, ∑ k ∈ M, C (w c k) * ∏ i, X i ^ k i).coeff d =
      ∑ Γ ∈ Fintype.piFinset (fun _ : ι => M), if (fun i => ∑ c, Γ c i) = fun _ => J then ∏ c, w c (Γ c) else 0 := by
    rw [prod_univ_sum, coeff_sum]
    refine sum_congr rfl fun Γ _ => ?_
    rw [prod_mul_distrib, ← map_prod, prod_comm, coeff_C_mul]
    simp only [prod_pow_eq_pow_sum]
    rw [mono_eq, coeff_monomial]
    simp only [d, EmbeddingLike.apply_eq_iff_eq, mul_ite, mul_one, mul_zero]
  have e3 : (∏ c : ι, ∑ n ∈ range (q + 1), C (g c n) * s ^ n).coeff d =
      ∑ v ∈ Fintype.piFinset (fun _ : ι => range (q + 1)), (∏ c, g c (v c)) *
        if q = ∑ c, v c then (Nat.multinomial univ (fun _ : Fin p => J) : ℝ) else 0 := by
    rw [prod_univ_sum, coeff_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [prod_mul_distrib, ← map_prod, coeff_C_mul, prod_pow_eq_pow_sum, hs, coeff_sumX]
    simp [q]
  have h1 : ∑ γ ∈ Fintype.piFinset (fun _ : Fin p => piAntidiag (univ : Finset ι) J), ∏ c, w c (fun i => γ i c) ≤
      ∑ Γ ∈ Fintype.piFinset (fun _ : ι => M), if (fun i => ∑ c, Γ c i) = fun _ => J then ∏ c, w c (Γ c) else 0 := by
    rw [← sum_filter, ← sum_image (s := Fintype.piFinset fun _ : Fin p => piAntidiag (univ : Finset ι) J)
      (g := fun γ c i => γ i c) (f := fun Γ => ∏ c, w c (Γ c))
      fun a _ b _ h => funext fun i => funext fun c => congrFun (congrFun h c) i]
    refine sum_le_sum_of_subset_of_nonneg (fun Γ hΓ => ?_) fun Γ _ _ => prod_nonneg fun c _ => w0 _ _
    obtain ⟨γ, hγ, rfl⟩ := mem_image.1 hΓ
    have r : ∀ i, ∑ c, γ i c = J := fun i => (mem_piAntidiag.1 (Fintype.mem_piFinset.1 hγ i)).1
    refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun c => mem_biUnion.2 ⟨∑ i, γ i c, mem_range.2 (Nat.lt_succ_of_le ?_),
      mem_piAntidiag.2 ⟨rfl, fun _ _ => mem_univ _⟩⟩, funext r⟩
    calc ∑ i, γ i c ≤ ∑ _i : Fin p, J := sum_le_sum fun i _ => r i ▸ single_le_sum (f := γ i) (fun _ _ => Nat.zero_le _) (mem_univ c)
      _ = q := by simp [q]
  refine h1.trans ?_
  rw [← e2, ← prod_congr rfl fun c _ => e1 c, e3, prod_univ_sum, sum_div, mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [prod_mul_distrib, prod_pow_eq_pow_sum]
  have g0 : 0 ≤ ∏ c, g c (v c) := prod_nonneg fun c _ => hg _ _
  split_ifs with h
  · rw [← h, mul_div_assoc, div_self (pow_pos hτ _).ne', mul_one, mul_comm]
  · rw [mul_zero]; positivity

noncomputable def lf (w : ι → ℝ) : MP ι := ∑ c, C (w c) * X c

lemma lf_pow (w : ι → ℝ) (K : ℕ) : lf w ^ K = ∑ k ∈ piAntidiag (univ : Finset ι) K,
    ((Nat.multinomial univ k : ℝ) * ∏ c, w c ^ k c) • monomial (Finsupp.equivFunOnFinite.symm k) (1 : ℝ) := by
  rw [lf, sum_pow_eq_sum_piAntidiag]
  refine sum_congr rfl fun k _ => ?_
  simp only [mul_pow, prod_mul_distrib, ← map_pow, ← map_prod, mono_eq, smul_eq_C_mul, map_mul, map_natCast, mul_assoc]

lemma even_lf (w : ι → ℝ) (J : ℕ) : piP (lf w ^ (2 * J)) = ∑ g ∈ piAntidiag (univ : Finset ι) J,
    ((Nat.multinomial univ (fun c => 2 * g c) : ℝ) * ∏ c, w c ^ (2 * g c)) •
      monomial (Finsupp.equivFunOnFinite.symm fun c => 2 * g c) (1 : ℝ) := by
  ext n
  obtain ⟨β, rfl⟩ := Finsupp.equivFunOnFinite.symm.surjective n
  rw [alg.coeff_piP, lf_pow, coeff_sum, coeff_sum]
  simp only [coeff_smul, coeff_monomial, EmbeddingLike.apply_eq_iff_eq, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finsupp.equivFunOnFinite_symm_apply_apply, sum_ite_eq']
  by_cases he : ∀ i, Even (β i)
  · obtain ⟨g, rfl⟩ : ∃ g : ι → ℕ, β = fun c => 2 * g c :=
      ⟨fun c => β c / 2, funext fun c => (Nat.two_mul_div_two_of_even (he c)).symm⟩
    have inj : ∀ g' : ι → ℕ, ((fun c => 2 * g' c) = fun c => 2 * g c) ↔ g' = g := fun g' =>
      ⟨fun h => funext fun c => by have := congrFun h c; omega, fun h => by rw [h]⟩
    have mem : (fun c => 2 * g c) ∈ piAntidiag (univ : Finset ι) (2 * J) ↔ g ∈ piAntidiag (univ : Finset ι) J := by
      have : univ.sum (fun c => 2 * g c) = 2 * univ.sum g := (mul_sum _ _ _).symm
      simp [mem_piAntidiag, this]
    rw [if_pos he]
    simp only [inj, sum_ite_eq', mem]
  · rw [if_neg he, sum_eq_zero fun g _ => if_neg fun h => he fun i => by rw [← h]; exact even_two_mul _]

theorem mom_vec (w : ι → ℝ) (J p : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ∫ y, wick (piP (lf w ^ (2 * J))) y ^ p ∂(γ ι) ≤ ((2 * J)! : ℝ) ^ p * (Nat.multinomial univ (fun _ : Fin p => J) *
      ((∏ c, ∑ n ∈ range (p * J + 1), Gn n * (τ * w c ^ 2) ^ n) / τ ^ (p * J))) := by
  have sp : ∀ g : ι → ℕ, 0 < ∏ c, √((2 * g c)! : ℝ) := fun g => prod_pos fun c _ => by positivity
  have hF : ∀ y, wick (piP (lf w ^ (2 * J))) y = ∑ g ∈ piAntidiag (univ : Finset ι) J,
      ((2 * J)! * ∏ c, ((w c ^ 2) ^ g c / √((2 * g c)! : ℝ))) * ∏ c, h (2 * g c) (y c) := by
    intro y
    rw [even_lf, (wickS0 ι).sum]
    refine sum_congr rfl fun g hg => ?_
    have hs : ∑ c, 2 * g c = 2 * J := by rw [← mul_sum]; exact congrArg _ (mem_piAntidiag.1 hg).1
    have k : (∏ c, ((2 * g c)! : ℝ)) * Nat.multinomial univ (fun c => 2 * g c) = (2 * J)! := by
      rw [← hs]; exact_mod_cast Nat.multinomial_spec univ fun c => 2 * g c
    have k2 : (∏ c, √((2 * g c)! : ℝ)) * (∏ c, √((2 * g c)! : ℝ)) = ∏ c, ((2 * g c)! : ℝ) := by
      rw [← prod_mul_distrib]; exact prod_congr rfl fun c _ => Real.mul_self_sqrt (Nat.cast_nonneg _)
    rw [(wickS0 ι).smul, wick_monomial, ← k, ← k2]
    simp only [h, prod_div_distrib, Finsupp.equivFunOnFinite_symm_apply_apply, ← pow_mul]
    have := (sp g).ne'
    field_simp
  have am : ∀ (G : Fin p → ι → ℕ) c, AllMom γ1 fun y => ∏ i, h (2 * G i c) y := fun G c => AllMom.prod _ fun i _ => allMom_h _
  have e : ∀ y : ι → ℝ, wick (piP (lf w ^ (2 * J))) y ^ p =
      ∑ G ∈ Fintype.piFinset (fun _ : Fin p => piAntidiag (univ : Finset ι) J),
        (∏ i, ((2 * J)! * ∏ c, ((w c ^ 2) ^ G i c / √((2 * G i c)! : ℝ)))) *
          ∏ c, (fun c z => ∏ i, h (2 * G i c) z) c (y c) := fun y => by
    rw [hF, sum_pow']
    exact sum_congr rfl fun G _ => by rw [prod_mul_distrib (g := fun i => ∏ c, h (2 * G i c) (y c)), prod_comm (f := fun i c => h (2 * G i c) (y c))]
  simp only [e]
  rw [integral_finsetSum _ fun G _ => ((allMom_prod (am G)).const_mul _).integrable]
  have cnt := count_w (ι := ι) p J (fun c n => Gn n * (w c ^ 2) ^ n) (fun c n => mul_nonneg (Gn_nonneg n) (by positivity)) hτ
  simp only [mul_assoc, ← mul_pow, mul_comm (w _ ^ 2) τ] at cnt
  refine le_trans (sum_le_sum fun G _ => ?_) (le_trans (le_of_eq (mul_sum _ _ _).symm)
    (mul_le_mul_of_nonneg_left cnt (by positivity)))
  rw [integral_const_mul, γ, integral_fintype_prod_eq_prod (fun c z => ∏ i, h (2 * G i c) z), prod_mul_distrib, prod_const,
    card_univ, Fintype.card_fin, mul_assoc, prod_comm, ← prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) (by positivity)
  rw [abs_prod]
  refine prod_le_prod₀ (fun c _ => abs_nonneg _) fun c _ => ?_
  have hm := mul_le_mul_of_nonneg_left (mixed fun i => G i c) (show 0 ≤ (w c ^ 2) ^ ∑ i, G i c by positivity)
  rw [abs_mul, prod_div_distrib, prod_pow_eq_pow_sum, abs_of_nonneg (by positivity), div_mul_eq_mul_div, mul_div_assoc]
  exact hm.trans_eq (by ring)

end MoulinTracked.Proof.Lines35.Mix
