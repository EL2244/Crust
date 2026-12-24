import Flurry.Proof.HintValue
import Flurry.Proof.Base.Plan
import Common.MLDSA
import Common.Tools.ChallengePsd
import Common.Tools.ChallengeSet
import Common.HintMlwe.Proof.Covariance
import Common.Oracle

/-! # The precision left, read at the complex roots of `X^256 + 1` -/

noncomputable section
open Matrix Finset
open scoped ComplexConjugate

open Common
namespace Flurry.Bridged
open Common.Gauss

variable {n : ℕ}

/-- The squared norm of `y`, with the weight `S` at each root. -/
def energy (S : ℂ → ℝ) (y : Vec n ℝ) : ℝ :=
  ∑ p : Fin n, ∑ j, S (Challenge.zeta j) * ‖Challenge.ev (fun r => y (finProdFinEquiv (p, r))) j‖ ^ 2 / 256

theorem energy_spec (c : Fin 256 → ℤ) (y : Vec n ℝ) : ∑ i, scale c y i ^ 2 = energy (Challenge.spec c) y := by
  rw [sum_fpe]
  refine sum_congr rfl fun p _ => ?_
  have e : ∀ r, scale c y (finProdFinEquiv (p, r)) = Challenge.conv c (fun r => y (finProdFinEquiv (p, r))) r := fun r => by
    simp only [scale, ringMul, Challenge.conv, fpe_div, fpe_mod]
  have := Challenge.parseval (Challenge.conv c fun r => y (finProdFinEquiv (p, r)))
  simp_rw [Challenge.ev_conv, norm_mul, mul_pow] at this
  simp only [e, Challenge.spec, ← sum_div]
  rw [this]; ring
theorem energy_le {S : ℂ → ℝ} {B : ℝ} (h : ∀ j, S (Challenge.zeta j) ≤ B) (y : Vec n ℝ) : energy S y ≤ B * ∑ i, y i ^ 2 := by
  rw [sum_fpe, mul_sum]
  refine sum_le_sum fun p _ => ?_
  have := Challenge.parseval fun r => y (finProdFinEquiv (p, r))
  calc _ ≤ ∑ j, B * ‖Challenge.ev (fun r => y (finProdFinEquiv (p, r))) j‖ ^ 2 / 256 := by
        gcongr with j
        exact h j
    _ = _ := by rw [← sum_div, ← mul_sum, this]; ring
theorem energy_add (S S' : ℂ → ℝ) (w : ℝ) (y : Vec n ℝ) :
    energy (fun ζ => S ζ + w * S' ζ) y = energy S y + w * energy S' y := by
  simp only [energy, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun p _ => sum_congr rfl fun j _ => by ring
theorem energy_zero (y : Vec n ℝ) : energy (fun _ => 0) y = 0 := by simp [energy]

variable (M : Machine) (P1 P2 : ℝ)
/-- `b` is the first precision less hints whose weighted values of `|c|²` add up to `S`. -/
def Form (T : ℕ) (S : ℂ → ℝ) (b : Matrix Place Place ℝ) : Prop := bᵀ = b ∧ ∀ y : Place → ℝ, y ⬝ᵥ b *ᵥ y =
  P1 * ∑ i, y (.inl i) ^ 2 + P2 * ∑ i, y (.inr i) ^ 2 - energy S (fun i => y (.inl i)) / ((M.row T).σ1 ^ 2 - 4)
    - energy S (fun i => y (.inr i)) / ((M.row T).σ2 ^ 2 - 4)

theorem form_start (T : ℕ) : Form M P1 P2 T (fun _ => 0) (diagonal (perBlock P1 P2)) := by
  refine ⟨diagonal_transpose _, fun y => ?_⟩
  simp only [energy_zero, zero_div, sub_zero, dotProduct, mulVec_diagonal, Fintype.sum_sum_type, perBlock, Sum.elim_inl,
    Sum.elim_inr, mul_sum]
  exact congrArg₂ (· + ·) (sum_congr rfl fun _ _ => by ring) (sum_congr rfl fun _ _ => by ring)

variable {M P1 P2}
theorem first_eq : M.first = diagonal (perBlock (1 / M.a1 ^ 2 - 1 / M.π1 ^ 2) (1 / M.a2 ^ 2 - 1 / M.π2 ^ 2)) :=
  congrArg diagonal (funext fun i => by cases i <;> rfl)
theorem Form.step {x : Ask} {S b} (h : Form M P1 P2 x.T S b) :
    Form M P1 P2 x.T (fun ζ => S ζ + 1 / x.k * Challenge.spec x.c ζ) (M.less x b) := by
  refine ⟨by simp only [Machine.less, transpose_sub, transpose_mul, transpose_transpose, diagonal_transpose, h.1,
    Matrix.mul_assoc], fun y => ?_⟩
  have e : y ⬝ᵥ ((times₂ x.c)ᵀ * diagonal (M.noise x)⁻¹ * times₂ x.c) *ᵥ y = ∑ i, (M.noise x)⁻¹ i * (times₂ x.c *ᵥ y) i ^ 2 := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    simp only [dotProduct, mulVec_diagonal]
    exact sum_congr rfl fun _ _ => by ring
  rw [Machine.less, sub_mulVec, dotProduct_sub, h.2, e, times₂_mulVec, Fintype.sum_sum_type, energy_add, energy_add]
  simp only [Machine.noise, perBlock, Pi.inv_apply, Sum.elim_inl, Sum.elim_inr, ← mul_sum, energy_spec, mul_inv]
  ring

theorem Form.posDef {T S b} (h : Form M P1 P2 T S b) {B : ℝ} (h1 : 2 < (M.row T).σ1)
    (h2 : 2 < (M.row T).σ2) (b1 : B / ((M.row T).σ1 ^ 2 - 4) < P1) (b2 : B / ((M.row T).σ2 ^ 2 - 4) < P2)
    (hS : ∀ j, S (Challenge.zeta j) ≤ B) : b.PosDef := by
  obtain ⟨j, -, hj⟩ := exists_max_image univ (fun j => S (Challenge.zeta j)) univ_nonempty
  have hj' := fun i => hj i (mem_univ i)
  have s1 : 0 < (M.row T).σ1 ^ 2 - 4 := by nlinarith
  have s2 : 0 < (M.row T).σ2 ^ 2 - 4 := by nlinarith
  refine posDef_iff_dotProduct_mulVec.2 ⟨by simpa [IsHermitian] using h.1, fun y hy => ?_⟩
  rw [star_trivial, h.2]
  have e1 := div_le_div_of_nonneg_right (energy_le hj' fun i => y (.inl i)) s1.le
  have e2 := div_le_div_of_nonneg_right (energy_le hj' fun i => y (.inr i)) s2.le
  have c1 := (div_le_div_of_nonneg_right (hS j) s1.le).trans_lt b1
  have c2 := (div_le_div_of_nonneg_right (hS j) s2.le).trans_lt b2
  rw [mul_div_right_comm] at e1 e2
  have n1 : 0 ≤ ∑ i, y (.inl i) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have n2 : 0 ≤ ∑ i, y (.inr i) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  have hi' : 0 < y i ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (by simpa using hi)).symm
  have m1 := mul_le_mul_of_nonneg_right c1.le n1
  have m2 := mul_le_mul_of_nonneg_right c2.le n2
  rcases i with i | i
  · have := mul_lt_mul_of_pos_right c1
      (hi'.trans_le (single_le_sum (f := fun i => y (.inl i) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)))
    linarith
  · have := mul_lt_mul_of_pos_right c2
      (hi'.trans_le (single_le_sum (f := fun i => y (.inr i) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)))
    linarith

end Flurry.Bridged
