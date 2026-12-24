import Moulin.Model.Renyi.Defs
/-! # The tilt of a shifted nonce

Units: the response has variance 1 in each coordinate. The nonce before the dither has the variance ρ² = 160/161, and the
dither the rest. The rejection theorem reads sq, Sst and Law.x. The other definitions and the lemmas are tools of its proof.
Moulin/Witness/Tilt states what Sst and Law.x are. -/

open MeasureTheory ProbabilityTheory Matrix Finset

namespace Moulin.Proof.Renyi

variable {Ω : Type} [Fintype Ω] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The squared length. -/
def sq (u : ι → ℝ) : ℝ := ∑ a, u a ^ 2

/-- The centred normal density of variance `φ`. -/
noncomputable def Nd (φ : ℝ) (u : ι → ℝ) : ℝ :=
  ∏ a, (√(2 * Real.pi * φ))⁻¹ * Real.exp (-u a ^ 2 / (2 * φ))

/-- The logarithm `-⟨x, v⟩/α - ‖v‖²/(2α)` of the ratio of the centred normal density of variance `α` at `x + v` and at `x`. The test
takes for `x` the nonce before the dither and for `α` its variance ρ². -/
noncomputable def Sst (α : ℝ) (v x : ι → ℝ) : ℝ := -(x ⬝ᵥ v) / α - sq v / (2 * α)

omit [DecidableEq ι] in
lemma Nd_eq (φ : ℝ) (u : ι → ℝ) :
    Nd φ u = (√(2 * Real.pi * φ))⁻¹ ^ Fintype.card ι * Real.exp (-sq u / (2 * φ)) := by
  unfold Nd sq
  rw [prod_mul_distrib, prod_const, card_univ, ← Real.exp_sum]
  congr 2
  rw [← sum_div, ← sum_neg_distrib]

omit [DecidableEq ι] in
lemma Nd_pos {φ : ℝ} (hφ : 0 < φ) (u : ι → ℝ) : 0 < Nd φ u := by
  rw [Nd_eq]; have := Real.pi_pos; positivity

omit [DecidableEq ι] in
theorem L1 {α φ : ℝ} (hα : 0 < α) (hφ : 0 < φ) (v x z : ι → ℝ) :
    Real.exp (Sst α v x) * Nd φ (z - v - x) =
      Nd φ (z - (1 + φ / α) • v - x) * Nd (α + φ) z / Nd (α + φ) (z - (1 + φ / α) • v) := by
  rw [eq_div_iff (Nd_pos (add_pos hα hφ) _).ne']
  simp only [Nd_eq]
  have key : Sst α v x + -sq (z - v - x) / (2 * φ) + -sq (z - (1 + φ / α) • v) / (2 * (α + φ)) =
      -sq (z - (1 + φ / α) • v - x) / (2 * φ) + -sq z / (2 * (α + φ)) := by
    unfold Sst sq dotProduct
    simp only [neg_div, sum_div, ← sum_neg_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have := (add_pos hα hφ).ne'
    field_simp
    ring
  have e := congrArg Real.exp key
  rw [Real.exp_add, Real.exp_add, Real.exp_add] at e
  calc _ = (√(2 * Real.pi * φ))⁻¹ ^ Fintype.card ι * (√(2 * Real.pi * (α + φ)))⁻¹ ^ Fintype.card ι *
        (Real.exp (Sst α v x) * Real.exp (-sq (z - v - x) / (2 * φ)) *
          Real.exp (-sq (z - (1 + φ / α) • v) / (2 * (α + φ)))) := by ring
    _ = _ := by rw [e]; ring

omit [Fintype ι] [DecidableEq ι] in
lemma sgn_mul_self (ε : ι → Bool) (a : ι) : sgn ε a * sgn ε a = 1 := by
  unfold sgn; split <;> norm_num

omit [DecidableEq ι] in
lemma sq_flip (ε : ι → Bool) (y : ι → ℝ) : sq (flip ε y) = sq y := by
  unfold sq flip
  refine sum_congr rfl fun a _ => ?_
  rw [mul_pow, pow_two (sgn ε a), sgn_mul_self, one_mul]

omit [DecidableEq ι] in
lemma sq_eq_dot (y : ι → ℝ) : sq y = y ⬝ᵥ y := by simp [sq, dotProduct, pow_two]

lemma sq_mulVec {O : Matrix ι ι ℝ} (hO : Oᵀ * O = 1) (y : ι → ℝ) : sq (O *ᵥ y) = sq y := by
  rw [sq_eq_dot, sq_eq_dot, dotProduct_mulVec, vecMul_mulVec, hO, vecMul_one]

/-- The nonce `ρ D U τ` of a block: `τ` has independent entries of variance 1, `U` is the orthogonal mixing matrix and `D` holds the
signs `ε`. It is the block of the specification times ρ / σ_x. -/
noncomputable def Law.x (L : Law Ω) (ρ : ℝ) (U : Matrix ι ι ℝ) (ε : ι → Bool) (om : ι → Ω) :
    ι → ℝ := ρ • flip ε (U *ᵥ fun i => L.val (om i))

noncomputable def Law.Ex (L : Law Ω) (ρ : ℝ) (U : Matrix ι ι ℝ) (f : (ι → ℝ) → ℝ) : ℝ :=
  avg fun ε => ∑ om : ι → Ω, (∏ i, L.w (om i)) * f (L.x ρ U ε om)

lemma Nd_x {ρ : ℝ} (hρ : ρ ^ 2 < 1) {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) (ε : ι → Bool)
    (τ u : ι → ℝ) :
    Nd (1 - ρ ^ 2) (u - ρ • flip ε (U *ᵥ τ)) =
      Nd 1 u * ∏ i, mehler ρ ((Uᵀ *ᵥ flip ε u) i) (τ i) := by
  have hφ : 0 < 1 - ρ ^ 2 := by linarith
  have hU' : Uᵀᵀ * Uᵀ = 1 := by rw [transpose_transpose]; exact mul_eq_one_comm.1 hU
  set y := Uᵀ *ᵥ flip ε u with hy
  have h1 : sq (u - ρ • flip ε (U *ᵥ τ)) = sq (y - ρ • τ) := by
    rw [← sq_flip ε, ← sq_mulVec hU']
    congr 1
    have : flip ε (u - ρ • flip ε (U *ᵥ τ)) = flip ε u - ρ • (U *ᵥ τ) := by
      funext a
      simp only [flip, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have := sgn_mul_self ε a
      linear_combination (-ρ * (U *ᵥ τ) a) * this
    rw [this, mulVec_sub, mulVec_smul, mulVec_mulVec, hU, one_mulVec]
  have h2 : sq u = sq y := by rw [hy, sq_mulVec hU', sq_flip]
  rw [Nd_eq, Nd_eq, h1, h2]
  unfold mehler
  rw [prod_mul_distrib, prod_const, card_univ, ← Real.exp_sum, sum_add_distrib]
  have e1 : ∑ i, -(y i - ρ * τ i) ^ 2 / (2 * (1 - ρ ^ 2)) = -sq (y - ρ • τ) / (2 * (1 - ρ ^ 2)) := by
    unfold sq; rw [← sum_div, ← sum_neg_distrib]; rfl
  have e2 : ∑ i, y i ^ 2 / 2 = sq y / 2 := by unfold sq; rw [← sum_div]
  rw [e1, e2, Real.exp_add]
  have e3 : √(2 * Real.pi * (1 - ρ ^ 2)) = √(2 * Real.pi * 1) * √(1 - ρ ^ 2) := by
    rw [← Real.sqrt_mul (by have := Real.pi_pos; positivity), mul_one]
  have e4 : Real.exp (-sq y / (2 * 1)) * Real.exp (sq y / 2) = 1 := by
    rw [← Real.exp_add]; simp [neg_div]
  rw [e3, mul_inv, mul_pow]
  linear_combination (-((√(2 * Real.pi * 1))⁻¹ ^ Fintype.card ι * (√(1 - ρ ^ 2))⁻¹ ^ Fintype.card ι *
    Real.exp (-sq (y - ρ • τ) / (2 * (1 - ρ ^ 2))))) * e4

theorem density_F (L : Law Ω) {ρ : ℝ} (hρ : ρ ^ 2 < 1) {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1)
    (u : ι → ℝ) : L.Ex ρ U (fun x => Nd (1 - ρ ^ 2) (u - x)) = Nd 1 u * L.F ρ U u := by
  unfold Law.Ex Law.F Pi rot avg Law.x
  rw [← mul_div_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun ε _ => ?_
  simp only [Nd_x hρ hU, Law.f0, Law.E]
  rw [prod_univ_sum, mul_sum]
  simp only [Fintype.piFinset_univ]
  refine sum_congr rfl fun om _ => ?_
  rw [prod_mul_distrib]; ring

end Moulin.Proof.Renyi
