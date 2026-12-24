import Graupel.Proof.Rejection.Defs
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset

namespace Mldsa.LawG

variable {Ω : Type} [Fintype Ω] {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def Nd (φ : ℝ) (u : ι → ℝ) : ℝ :=
  ∏ a, (√(2 * Real.pi * φ))⁻¹ * Real.exp (-u a ^ 2 / (2 * φ))

omit [DecidableEq ι] in
lemma Nd_eq (φ : ℝ) (u : ι → ℝ) :
    Nd φ u = (√(2 * Real.pi * φ))⁻¹ ^ Fintype.card ι * Real.exp (-normSq u / (2 * φ)) := by
  unfold Nd normSq
  rw [prod_mul_distrib, prod_const, card_univ, ← Real.exp_sum]
  congr 2
  rw [← sum_div, ← sum_neg_distrib]

omit [DecidableEq ι] in
lemma Nd_pos {φ : ℝ} (hφ : 0 < φ) (u : ι → ℝ) : 0 < Nd φ u := by
  rw [Nd_eq]; have := Real.pi_pos; positivity

omit [DecidableEq ι] in
theorem L1 {α φ : ℝ} (hα : 0 < α) (hφ : 0 < φ) (v x z : ι → ℝ) :
    Real.exp (logRatio α v x) * Nd φ (z - v - x) =
      Nd φ (z - (1 + φ / α) • v - x) * Nd (α + φ) z / Nd (α + φ) (z - (1 + φ / α) • v) := by
  rw [eq_div_iff (Nd_pos (add_pos hα hφ) _).ne']
  simp only [Nd_eq]
  have key : logRatio α v x + -normSq (z - v - x) / (2 * φ) + -normSq (z - (1 + φ / α) • v) / (2 * (α + φ)) =
      -normSq (z - (1 + φ / α) • v - x) / (2 * φ) + -normSq z / (2 * (α + φ)) := by
    unfold logRatio normSq dotProduct
    simp only [neg_div, sum_div, ← sum_neg_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have := (add_pos hα hφ).ne'
    field_simp
    ring
  have e := congrArg Real.exp key
  rw [Real.exp_add, Real.exp_add, Real.exp_add] at e
  calc _ = (√(2 * Real.pi * φ))⁻¹ ^ Fintype.card ι * (√(2 * Real.pi * (α + φ)))⁻¹ ^ Fintype.card ι *
        (Real.exp (logRatio α v x) * Real.exp (-normSq (z - v - x) / (2 * φ)) *
          Real.exp (-normSq (z - (1 + φ / α) • v) / (2 * (α + φ)))) := by ring
    _ = _ := by rw [e]; ring

omit [Fintype ι] [DecidableEq ι] in
lemma sgn_mul_self (ε : ι → Bool) (a : ι) : sign ε a * sign ε a = 1 := by
  unfold sign; split <;> norm_num

omit [DecidableEq ι] in
lemma sq_flip (ε : ι → Bool) (y : ι → ℝ) : normSq (Graupel.Rejection.Abstract.flip ε y) = normSq y := by
  unfold normSq Graupel.Rejection.Abstract.flip
  refine sum_congr rfl fun a _ => ?_
  rw [mul_pow, pow_two (sign ε a), sgn_mul_self, one_mul]

omit [DecidableEq ι] in
lemma sq_eq_dot (y : ι → ℝ) : normSq y = y ⬝ᵥ y := by simp [normSq, dotProduct, pow_two]

lemma sq_mulVec {O : Matrix ι ι ℝ} (hO : Oᵀ * O = 1) (y : ι → ℝ) : normSq (O *ᵥ y) = normSq y := by
  rw [sq_eq_dot, sq_eq_dot, dotProduct_mulVec, vecMul_mulVec, hO, vecMul_one]

noncomputable def Law.x (L : Law Ω) (ρ : ℝ) (U : Matrix ι ι ℝ) (ε : ι → Bool) (om : ι → Ω) :
    ι → ℝ := ρ • Graupel.Rejection.Abstract.flip ε (U *ᵥ fun i => L.val (om i))

noncomputable def Law.Ex (L : Law Ω) (ρ : ℝ) (U : Matrix ι ι ℝ) (f : (ι → ℝ) → ℝ) : ℝ :=
  Graupel.Rejection.Abstract.average fun ε => ∑ om : ι → Ω, (∏ i, L.w (om i)) * f (L.x ρ U ε om)

lemma Nd_x {ρ : ℝ} (hρ : ρ ^ 2 < 1) {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) (ε : ι → Bool)
    (τ u : ι → ℝ) :
    Nd (1 - ρ ^ 2) (u - ρ • Graupel.Rejection.Abstract.flip ε (U *ᵥ τ)) =
      Nd 1 u * ∏ i, mehler' ρ ((Uᵀ *ᵥ Graupel.Rejection.Abstract.flip ε u) i) (τ i) := by
  have hφ : 0 < 1 - ρ ^ 2 := by linarith
  have hU' : Uᵀᵀ * Uᵀ = 1 := by rw [transpose_transpose]; exact mul_eq_one_comm.1 hU
  set y := Uᵀ *ᵥ Graupel.Rejection.Abstract.flip ε u with hy
  have h1 : normSq (u - ρ • Graupel.Rejection.Abstract.flip ε (U *ᵥ τ)) = normSq (y - ρ • τ) := by
    rw [← sq_flip ε, ← sq_mulVec hU']
    congr 1
    have : Graupel.Rejection.Abstract.flip ε (u - ρ • Graupel.Rejection.Abstract.flip ε (U *ᵥ τ)) = Graupel.Rejection.Abstract.flip ε u - ρ • (U *ᵥ τ) := by
      funext a
      simp only [Graupel.Rejection.Abstract.flip, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have := sgn_mul_self ε a
      linear_combination (-ρ * (U *ᵥ τ) a) * this
    rw [this, mulVec_sub, mulVec_smul, mulVec_mulVec, hU, one_mulVec]
  have h2 : normSq u = normSq y := by rw [hy, sq_mulVec hU', sq_flip]
  rw [Nd_eq, Nd_eq, h1, h2]
  unfold mehler'
  rw [prod_mul_distrib, prod_const, card_univ, ← Real.exp_sum, sum_add_distrib]
  have e1 : ∑ i, -(y i - ρ * τ i) ^ 2 / (2 * (1 - ρ ^ 2)) = -normSq (y - ρ • τ) / (2 * (1 - ρ ^ 2)) := by
    unfold normSq; rw [← sum_div, ← sum_neg_distrib]; rfl
  have e2 : ∑ i, y i ^ 2 / 2 = normSq y / 2 := by unfold normSq; rw [← sum_div]
  rw [e1, e2, Real.exp_add]
  have e3 : √(2 * Real.pi * (1 - ρ ^ 2)) = √(2 * Real.pi * 1) * √(1 - ρ ^ 2) := by
    rw [← Real.sqrt_mul (by have := Real.pi_pos; positivity), mul_one]
  have e4 : Real.exp (-normSq y / (2 * 1)) * Real.exp (normSq y / 2) = 1 := by
    rw [← Real.exp_add]; simp [neg_div]
  rw [e3, mul_inv, mul_pow]
  linear_combination (-((√(2 * Real.pi * 1))⁻¹ ^ Fintype.card ι * (√(1 - ρ ^ 2))⁻¹ ^ Fintype.card ι *
    Real.exp (-normSq (y - ρ • τ) / (2 * (1 - ρ ^ 2))))) * e4

theorem density_F (L : Law Ω) {ρ : ℝ} (hρ : ρ ^ 2 < 1) {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1)
    (u : ι → ℝ) : L.Ex ρ U (fun x => Nd (1 - ρ ^ 2) (u - x)) = Nd 1 u * L.F ρ U u := by
  unfold Law.Ex Law.F Pi rot Graupel.Rejection.Abstract.average Law.x
  rw [← mul_div_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun ε _ => ?_
  simp only [Nd_x hρ hU, Law.f0, Law.E]
  rw [prod_univ_sum, mul_sum]
  simp only [Fintype.piFinset_univ]
  refine sum_congr rfl fun om _ => ?_
  rw [prod_mul_distrib]; ring

end Mldsa.LawG
