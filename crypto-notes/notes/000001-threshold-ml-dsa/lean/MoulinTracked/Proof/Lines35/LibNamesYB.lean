import Moulin.Proof.Renyi.ChaosSpec

open Matrix Finset MvPolynomial
open scoped BigOperators Classical Nat

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs35.Names

open Moulin.Proof.Renyi

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma mono_eq {σ : Type} [Fintype σ] (k : σ → ℕ) :
    (∏ i, (X i : MvPolynomial σ ℝ) ^ k i) = monomial (Finsupp.equivFunOnFinite.symm k) 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]; rfl

lemma coeff_sumX {σ : Type} [Fintype σ] [DecidableEq σ] (k : σ → ℕ) (n : ℕ) :
    ((∑ i, X i : MvPolynomial σ ℝ) ^ n).coeff (Finsupp.equivFunOnFinite.symm k) =
      if ∑ i, k i = n then (Nat.multinomial univ k : ℝ) else 0 := by
  rw [coeff_sum_X_pow_of_fintype, Finsupp.sum_fintype _ _ fun _ => rfl, Finsupp.multinomial_eq_of_support_subset (subset_univ _)]
  simp

theorem count_le (p J : ℕ) (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) {τ : ℝ} (hτ : 0 < τ) :
    ∑ γ ∈ Fintype.piFinset (fun _ : Fin p => piAntidiag (univ : Finset ι) J),
        ∏ c, g (∑ i, γ i c) * (Nat.multinomial univ fun i => γ i c : ℝ) ≤
      Nat.multinomial univ (fun _ : Fin p => J) * ((∑ n ∈ range (p * J + 1), g n * τ ^ n) ^ Fintype.card ι / τ ^ (p * J)) := by
  set q := p * J
  set s : MvPolynomial (Fin p) ℝ := ∑ i, X i with hs
  set d := Finsupp.equivFunOnFinite.symm (fun _ : Fin p => J)
  set M := (range (q + 1)).biUnion fun n => piAntidiag (univ : Finset (Fin p)) n with hM
  let w : (Fin p → ℕ) → ℝ := fun k => g (∑ i, k i) * Nat.multinomial univ k
  have w0 : ∀ k, 0 ≤ w k := fun k => mul_nonneg (hg _) (Nat.cast_nonneg _)
  have e1 : ∑ n ∈ range (q + 1), C (g n) * s ^ n = ∑ k ∈ M, C (w k) * ∏ i, X i ^ k i := by
    rw [hM, sum_biUnion fun a _ b _ hab => disjoint_left.2 fun k h1 h2 =>
      hab ((mem_piAntidiag.1 h1).1.symm.trans (mem_piAntidiag.1 h2).1)]
    refine sum_congr rfl fun n _ => ?_
    rw [hs, sum_pow_eq_sum_piAntidiag, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    simp only [w]
    rw [show ∑ i, k i = n from (mem_piAntidiag.1 hk).1, map_mul, map_natCast, mul_assoc]
  have e2 : (∏ _c : ι, ∑ k ∈ M, C (w k) * ∏ i, X i ^ k i).coeff d =
      ∑ Γ ∈ Fintype.piFinset (fun _ : ι => M), if (fun i => ∑ c, Γ c i) = fun _ => J then ∏ c, w (Γ c) else 0 := by
    rw [prod_univ_sum, coeff_sum]
    refine sum_congr rfl fun Γ _ => ?_
    rw [prod_mul_distrib, ← map_prod, prod_comm, coeff_C_mul]
    simp only [prod_pow_eq_pow_sum]
    rw [mono_eq, coeff_monomial]
    simp only [d, EmbeddingLike.apply_eq_iff_eq, mul_ite, mul_one, mul_zero]
  have e3 : (∏ _c : ι, ∑ n ∈ range (q + 1), C (g n) * s ^ n).coeff d =
      ∑ v ∈ Fintype.piFinset (fun _ : ι => range (q + 1)), (∏ c, g (v c)) *
        if q = ∑ c, v c then (Nat.multinomial univ (fun _ : Fin p => J) : ℝ) else 0 := by
    rw [prod_univ_sum, coeff_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [prod_mul_distrib, ← map_prod, coeff_C_mul, prod_pow_eq_pow_sum, hs, coeff_sumX]
    simp [q]
  have h1 : ∑ γ ∈ Fintype.piFinset (fun _ : Fin p => piAntidiag (univ : Finset ι) J), ∏ c, w (fun i => γ i c) ≤
      ∑ Γ ∈ Fintype.piFinset (fun _ : ι => M), if (fun i => ∑ c, Γ c i) = fun _ => J then ∏ c, w (Γ c) else 0 := by
    rw [← sum_filter, ← sum_image (s := Fintype.piFinset fun _ : Fin p => piAntidiag (univ : Finset ι) J)
      (g := fun γ c i => γ i c) (f := fun Γ => ∏ c, w (Γ c))
      fun a _ b _ h => funext fun i => funext fun c => congrFun (congrFun h c) i]
    refine sum_le_sum_of_subset_of_nonneg (fun Γ hΓ => ?_) fun Γ _ _ => prod_nonneg fun c _ => w0 _
    obtain ⟨γ, hγ, rfl⟩ := mem_image.1 hΓ
    have r : ∀ i, ∑ c, γ i c = J := fun i => (mem_piAntidiag.1 (Fintype.mem_piFinset.1 hγ i)).1
    refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun c => mem_biUnion.2 ⟨∑ i, γ i c, mem_range.2 (Nat.lt_succ_of_le ?_),
      mem_piAntidiag.2 ⟨rfl, fun _ _ => mem_univ _⟩⟩, funext r⟩
    calc ∑ i, γ i c ≤ ∑ _i : Fin p, J := sum_le_sum fun i _ => r i ▸ single_le_sum (f := γ i) (fun _ _ => Nat.zero_le _) (mem_univ c)
      _ = q := by simp [q]
  refine h1.trans ?_
  rw [← e2, ← e1, e3, ← card_univ, ← prod_const, prod_univ_sum, sum_div, mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [prod_mul_distrib, prod_pow_eq_pow_sum]
  have g0 : 0 ≤ ∏ c, g (v c) := prod_nonneg fun c _ => hg _
  split_ifs with h
  · rw [← h, mul_div_assoc, div_self (pow_pos hτ _).ne', mul_one, mul_comm]
  · rw [mul_zero]; positivity

def DomP (F G : MP ι) : Prop := ∀ m, |F.coeff m| ≤ G.coeff m

lemma DomP.mul {F G F' G' : MP ι} (h : DomP F G) (h' : DomP F' G') : DomP (F * F') (G * G') := fun n => by
  rw [coeff_mul, coeff_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (h _) (h' _) (abs_nonneg _) ((abs_nonneg _).trans (h _))

lemma domP_one : DomP (1 : MP ι) 1 := fun n => by rw [coeff_one]; split_ifs <;> simp

lemma DomP.pow {F G : MP ι} (h : DomP F G) : ∀ n : ℕ, DomP (F ^ n) (G ^ n)
  | 0 => by simpa using domP_one
  | n + 1 => by rw [pow_succ, pow_succ]; exact (h.pow n).mul h

lemma domP_prod {κ : Type} (s : Finset κ) (F G : κ → MP ι) (h : ∀ i, DomP (F i) (G i)) :
    DomP (∏ i ∈ s, F i) (∏ i ∈ s, G i) := by
  induction s using Finset.induction_on with
  | empty => simpa using domP_one
  | insert i s hi ih => rw [prod_insert hi, prod_insert hi]; exact (h i).mul ih

theorem coeff_rot {U : Matrix ι ι ℝ} (hU : Flat U) (α β : ι → ℕ) :
    |(lin Uᵀ (monomial (Finsupp.equivFunOnFinite.symm α) 1)).coeff (Finsupp.equivFunOnFinite.symm β)| ≤
      (√(1 / (Fintype.card ι : ℝ))) ^ (∑ i, α i) * if ∑ c, β c = ∑ i, α i then (Nat.multinomial univ β : ℝ) else 0 := by
  set r := √(1 / (Fintype.card ι : ℝ))
  have hd : ∀ i, DomP (∑ j, C (Uᵀ i j) * X j : MP ι) (C r * ∑ j, X j) := fun i m => by
    rw [mul_sum, coeff_sum, coeff_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [coeff_C_mul, coeff_C_mul, coeff_X]
    split_ifs
    · rw [mul_one, mul_one, transpose_apply, ← Real.sqrt_sq_eq_abs, hU.flat]
    · simp
  have h := domP_prod univ _ _ (fun i => (hd i).pow (α i)) (Finsupp.equivFunOnFinite.symm β)
  rw [prod_pow_eq_pow_sum, mul_pow, ← map_pow, coeff_C_mul, coeff_sumX] at h
  rw [← mono_eq, map_prod]
  simp only [map_pow, lin, aeval_X]
  exact h

end MoulinTracked.Proof.Signs35.Names
