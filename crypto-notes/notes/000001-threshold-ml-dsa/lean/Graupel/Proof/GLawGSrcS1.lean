import Graupel.Proof.Rejection.AdDefs
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Ad

variable {Ω : Type} [Fintype Ω] {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def srcS1 (L : Law Ω) (ρ : ℝ) (U : Matrix ι ι ℝ) (σ : Signs ι) :
    Source ((ι → Bool) × (ι → Ω)) ι where
  w ξ := σ.φ ξ.1 * ((∏ i, L.w (ξ.2 i)) / 2 ^ Fintype.card ι)
  x ξ := L.x ρ U ξ.1 ξ.2
  w_nonneg ξ := mul_nonneg (σ.nonneg _)
    (div_nonneg (prod_nonneg fun i _ => L.w_nonneg _) (by positivity))
  sum_w := by
    have h : ∑ om : ι → Ω, ∏ i, L.w (om i) = 1 := by
      rw [← Fintype.piFinset_univ, ← prod_univ_sum]; simp [L.sum_w]
    have hm := σ.mean
    unfold Graupel.Rejection.Abstract.average at hm
    rw [Fintype.sum_prod_type]
    calc ∑ ε, ∑ om : ι → Ω, σ.φ ε * ((∏ i, L.w (om i)) / 2 ^ Fintype.card ι)
        = ∑ ε, σ.φ ε / 2 ^ Fintype.card ι := sum_congr rfl fun ε _ => by
          rw [← mul_sum, ← sum_div, h]; ring
      _ = 1 := by rw [← sum_div]; exact hm

namespace SrcP

lemma f0_nonneg (L : Law Ω) {ρ : ℝ} (y : ℝ) : 0 ≤ L.f0 ρ y := by
  unfold Law.f0 Law.E mehler'
  exact sum_nonneg fun ω _ => mul_nonneg (L.w_nonneg ω) (by positivity)

lemma f0_pos (L : Law Ω) {ρ : ℝ} (hρ : ρ ^ 2 < 1) (y : ℝ) : 0 < L.f0 ρ y := by
  unfold Law.f0 Law.E
  have hm : ∀ τ, 0 < mehler' ρ y τ := fun τ => by
    unfold mehler'
    have : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 (by linarith)
    positivity
  obtain ⟨ω, -, hω⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ : Ω => (0 : ℝ)) (g := L.w)
    (by simp [L.sum_w])
  exact lt_of_lt_of_le (mul_pos hω (hm _))
    (single_le_sum (f := fun ω => L.w ω * mehler' ρ y (L.val ω))
      (fun ω _ => mul_nonneg (L.w_nonneg ω) (hm _).le) (mem_univ ω))

noncomputable def pf (L : Law Ω) (ρ : ℝ) (U : Matrix ι ι ℝ) (ε : ι → Bool) (u : ι → ℝ) : ℝ :=
  ∏ i, L.f0 ρ ((Uᵀ *ᵥ Graupel.Rejection.Abstract.flip ε u) i)

lemma pf_nonneg (L : Law Ω) (ρ : ℝ) (U : Matrix ι ι ℝ) (ε : ι → Bool) (u : ι → ℝ) :
    0 ≤ pf L ρ U ε u := prod_nonneg fun i _ => f0_nonneg L _

lemma F_eq_avg (L : Law Ω) (ρ : ℝ) (U : Matrix ι ι ℝ) (u : ι → ℝ) :
    L.F ρ U u = Graupel.Rejection.Abstract.average fun ε => pf L ρ U ε u := rfl

end SrcP

open Mldsa.LawG.Ad.SrcP in
theorem srcS1_F (L : Law Ω) {ρ : ℝ} (hρ : ρ ^ 2 < 1) {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1)
    (σ : Signs ι) (u : ι → ℝ) :
    (srcS1 L ρ U σ).F ρ u = Graupel.Rejection.Abstract.average fun ε => σ.φ ε * pf L ρ U ε u := by
  have key : (srcS1 L ρ U σ).Ex (fun x => Nd (1 - ρ ^ 2) (u - x)) =
      Nd 1 u * Graupel.Rejection.Abstract.average fun ε => σ.φ ε * pf L ρ U ε u := by
    unfold Source.Ex srcS1 Graupel.Rejection.Abstract.average pf Law.x
    simp only
    rw [Fintype.sum_prod_type, ← mul_div_assoc, mul_sum, sum_div]
    refine sum_congr rfl fun ε _ => ?_
    simp only [Nd_x hρ hU, Law.f0, Law.E]
    rw [prod_univ_sum]
    simp only [Fintype.piFinset_univ]
    rw [mul_sum, mul_sum, sum_div]
    refine sum_congr rfl fun om _ => ?_
    rw [prod_mul_distrib]; ring
  rw [Source.F, key, mul_div_cancel_left₀ _ (Nd_pos one_pos u).ne']

theorem F_pos (L : Law Ω) {ρ : ℝ} (hρ : ρ ^ 2 < 1) (U : Matrix ι ι ℝ) (u : ι → ℝ) : 0 < L.F ρ U u := by
  rw [SrcP.F_eq_avg]
  unfold Graupel.Rejection.Abstract.average
  refine div_pos ?_ (by positivity)
  exact sum_pos (fun ε _ => prod_pos fun i _ => SrcP.f0_pos L hρ _) univ_nonempty

open Mldsa.LawG.Ad.SrcP in
theorem srcS1_rel (L : Law Ω) {ρ : ℝ} (hρ : ρ ^ 2 < 1) {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1)
    (σ : Signs ι) {κ : ℝ} (hκ : ∀ ε, |σ.φ ε - 1| ≤ κ) (u : ι → ℝ) :
    |(srcS1 L ρ U σ).F ρ u - L.F ρ U u| ≤ κ * L.F ρ U u := by
  rw [srcS1_F L hρ hU, F_eq_avg]
  unfold Graupel.Rejection.Abstract.average
  rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ _),
    mul_div_assoc', mul_sum]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ε _ => ?_))
    (by positivity)
  rw [show σ.φ ε * pf L ρ U ε u - pf L ρ U ε u = (σ.φ ε - 1) * pf L ρ U ε u by ring, abs_mul,
    abs_of_nonneg (pf_nonneg L ρ U ε u)]
  exact mul_le_mul_of_nonneg_right (hκ ε) (pf_nonneg L ρ U ε u)

noncomputable def PiW (ψ : (ι → Bool) → ℝ) (g : (ι → ℝ) → ℝ) (y : ι → ℝ) : ℝ :=
  Graupel.Rejection.Abstract.average fun ε => ψ ε * g (Graupel.Rejection.Abstract.flip ε y)

open Mldsa.LawG.Ad.SrcP in
theorem srcS1_sub (L : Law Ω) {ρ : ℝ} (hρ : ρ ^ 2 < 1) {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1)
    (σ : Signs ι) (u : ι → ℝ) :
    (srcS1 L ρ U σ).F ρ u - L.F ρ U u =
      PiW (fun ε => σ.φ ε - 1) (rot U fun x => ∏ i, L.f0 ρ (x i)) u := by
  rw [srcS1_F L hρ hU, F_eq_avg]
  unfold PiW Graupel.Rejection.Abstract.average rot pf
  rw [← sub_div, ← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun ε _ => by ring

end Mldsa.LawG.Ad
