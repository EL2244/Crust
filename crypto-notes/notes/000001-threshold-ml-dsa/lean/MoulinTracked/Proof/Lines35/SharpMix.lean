import MoulinTracked.Proof.Lines35.LibNamesL2B

open MeasureTheory Matrix Finset MvPolynomial
open scoped BigOperators Classical Nat

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Lines35.Sharp

open Moulin.Proof.Renyi MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma fis_le_pderiv (i : ι) (r : MP ι) (hr : ∀ m ∈ r.support, m i ≠ 0) :
    fis r r ≤ fis (pderiv i r) (pderiv i r) := by
  have hc : ∀ m, (X i * pderiv i r).coeff m = m i * r.coeff m := fun m => by
    by_cases h : m i = 0
    · rw [coeff_X_mul', if_neg (by simpa using h), h]; simp
    · obtain ⟨n, rfl⟩ : ∃ n, m = Finsupp.single i 1 + n :=
        ⟨m - Finsupp.single i 1, by
          ext j
          by_cases e : j = i
          · subst e; simp; omega
          · simp [Finsupp.single_eq_of_ne e]⟩
      rw [coeff_X_mul, AlgP.coeff_pderiv', add_comm n]
      simp only [Finsupp.add_apply, Finsupp.single_eq_same]
      push_cast; ring
  rw [← alg.X_mul, alg.symm (X i * pderiv i r), alg.eq_sum r r _ le_rfl, alg.eq_sum r _ _ le_rfl]
  refine sum_le_sum fun m hm => ?_
  have h1 : (1 : ℝ) ≤ m i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (hr m hm)
  have h2 : 0 ≤ mfac m * r.coeff m * r.coeff m := by
    rw [mul_assoc]; exact mul_nonneg (prod_nonneg fun _ _ => Nat.cast_nonneg _) (mul_self_nonneg _)
  rw [hc]
  nlinarith

lemma piP_dd (i : ι) (p : MP ι) : piP (pderiv i (pderiv i p)) = pderiv i (pderiv i (piP p)) := by
  ext m
  have e : (∀ j, Even ((m + Finsupp.single i 1 + Finsupp.single i 1 : ι →₀ ℕ) j)) ↔ ∀ j, Even (m j) := by
    refine forall_congr' fun j => ?_
    by_cases h : j = i
    · subst h; simp [add_assoc, Nat.even_add]
    · simp [Finsupp.single_eq_of_ne h]
  simp only [alg.coeff_piP, AlgP.coeff_pderiv', e]
  split_ifs <;> simp

noncomputable def ev (p : MP ι) : ℝ := fis (piP p) (piP p)

lemma ev_step {K : ℕ} {p : MP ι} (hp : p.IsHomogeneous K) :
    K * ev p ≤ ∑ i, ev (pderiv i (pderiv i p)) := by
  unfold ev
  rw [alg.euler K _ _ (alg.piP_hom K p hp)]
  refine sum_le_sum fun i _ => ?_
  rw [piP_dd]
  refine fis_le_pderiv i _ fun m hm h0 => mem_support_iff.1 hm ?_
  rw [AlgP.coeff_pderiv', alg.coeff_piP, if_neg, zero_mul]
  intro h
  have := h i
  simp [h0] at this

lemma dd_lin (U : Matrix ι ι ℝ) (i : ι) (f : MP ι) :
    pderiv i (pderiv i (lin Uᵀ f)) = lin Uᵀ (dv (U i) (dv (U i) f)) := by
  have e : Uᵀ *ᵥ Pi.single i 1 = U i := by
    funext j; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [← alg.dv_single, ← alg.dv_single, alg.dv_lin, alg.dv_lin, e]

theorem ev_le {U : Matrix ι ι ℝ} (hU : Flat U) (R : Finset ι) : ∀ (J : ℕ) (f : MP ι), On R f → f.IsHomogeneous (2 * J) →
    ev (lin Uᵀ f) ≤ ((2 * J - 1)‼ : ℕ) * ((R.card : ℝ) / Fintype.card ι) ^ J * fis f f := by
  intro J
  induction J with
  | zero =>
    intro f _ hf
    have h := alg.lin_le Uᵀ 1 0 f zero_le_one (fun v => ?_) hf
    · simpa [ev] using (alg.piP_le _).trans h
    · have : sqn (Uᵀ *ᵥ v) = sqn v := by
        have h1 : U * Uᵀ = 1 := mul_eq_one_comm.1 hU.orth
        simp only [sqn, pow_two]
        show (Uᵀ *ᵥ v) ⬝ᵥ (Uᵀ *ᵥ v) = v ⬝ᵥ v
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
      rw [this]; simp
  | succ J ih =>
    intro f hR hf
    set x : ℝ := (R.card : ℝ) / Fintype.card ι with hx
    have x0 : 0 ≤ x := by positivity
    have hrow : ∀ i, ∑ a ∈ R, U i a ^ 2 = x := fun i => by
      simp only [hU.flat, sum_const, nsmul_eq_mul, hx]; ring
    have h1 := ev_step (alg.lin_hom Uᵀ _ f hf)
    have h2 : ∀ i, ev (pderiv i (pderiv i (lin Uᵀ f))) ≤
        ((2 * J - 1)‼ : ℕ) * x ^ J * (x * (2 * J + 1 : ℕ) * fis (dv (U i) f) (dv (U i) f)) := fun i => by
      have d1 : (dv (U i) f).IsHomogeneous (2 * J + 1) := alg.dv_hom _ _ f hf
      rw [dd_lin]
      refine (ih _ (alg.dv_on _ _ _ (alg.dv_on _ _ _ hR)) (alg.dv_hom _ _ _ d1)).trans ?_
      have := alg.dv_le (U i) R _ _ (alg.dv_on (U i) R f hR) d1
      rw [hrow] at this
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have h3 := h1.trans (sum_le_sum fun i _ => h2 i)
    rw [← mul_sum, ← mul_sum, alg.sum_rows U _ f hU.orth hf] at h3
    have e : (2 * (J + 1) - 1)‼ = (2 * J + 1) * (2 * J - 1)‼ := by
      rcases J with _ | J
      · rfl
      · rw [show 2 * (J + 1 + 1) - 1 = (2 * (J + 1) - 1) + 2 by omega, Nat.doubleFactorial_add_two]
        congr 1
    have hK : (0 : ℝ) < ((2 * (J + 1) : ℕ) : ℝ) := by positivity
    refine le_of_mul_le_mul_left (h3.trans (le_of_eq ?_)) hK
    rw [e]; push_cast; ring

lemma nrm_chaos {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) (R : Finset ι) (K : ℕ) (a : (ι → ℕ) → ℝ) :
    nrm (γ ι) (2 : ℕ) (Pi (rot U (chaos R K a))) ^ 2 = ev (lin Uᵀ (cp R K a)) := by
  rw [nrm2_sq, ← (wickS0 ι).cp, (wickS0 ι).pi_rot U _ hU, ev, ← (wickS0 ι).inner]
  simp only [pow_two]

theorem oneLe_op {U : Matrix ι ι ℝ} (hU : Flat U) (J : ℕ) :
    OneLe U 2 (2 * J) fun r => ((2 * J - 1)‼ : ℕ) * ((r : ℝ) / Fintype.card ι) ^ J := by
  intro R a _
  rw [nrm_chaos hU.orth]
  refine (ev_le hU R J _ (alg.cp_on R _ a) (alg.cp_hom R _ a)).trans (le_of_eq ?_)
  rw [alg.fis_cp, inter_self, nsq, mul_comm]
  simp only [pow_two]

end MoulinTracked.Proof.Lines35.Sharp
