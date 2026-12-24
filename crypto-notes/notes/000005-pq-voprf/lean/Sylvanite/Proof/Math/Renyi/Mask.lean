import Sylvanite.Spec.Math.Renyi.Mask
import Sylvanite.Proof.Math.Renyi.Holder
import Sylvanite.Proof.Math.Renyi.Bin1Mgf
import Sylvanite.Proof.Math.Privacy.Defs
/-!
# The guard mask of pi_pk

KeyGen publishes `z = R s + y` with `y` a discrete Gaussian of width `σ`. The simulator publishes
`z` drawn from the same Gaussian, without `s`. Any event is at most a Renyi factor likelier in
the first world.
-/

namespace Sylvanite.Math.Renyi

open ENNReal Finset Projection Privacy PMF

variable {Ω ι κ : Type} [Fintype Ω] [Nonempty Ω] [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] {e : Ω → ℤ}

omit [DecidableEq κ] in
theorem mask_apply {σ : ℝ} (hσ : 0 < σ) :
    ∃ Z : ℝ≥0∞, ∀ y, mask κ σ y = rho (sqNorm y / σ ^ 2) * Z := by
  have hw : ∀ y : κ → ℤ, rho (∑ i, ((y i : ℝ) - (0 : κ → ℝ) i) ^ 2 / σ ^ 2) =
      ∏ i, rho ((y i : ℝ) ^ 2 / σ ^ 2) := fun y => by
    simp only [rho, Pi.zero_apply, sub_zero, mul_sum, Real.exp_sum]
    exact ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le
  have h1 : ∑' n : ℤ, rho ((n : ℝ) ^ 2 / σ ^ 2) ≠ ∞ := by
    have hs := summable_theta (t := Real.pi / σ ^ 2) (c := 1) (by positivity) one_pos 0
    have : ∀ n : ℤ, rho ((n : ℝ) ^ 2 / σ ^ 2) =
        ENNReal.ofReal (Real.exp (-(Real.pi / σ ^ 2) * (0 + n * 1) ^ 2)) := fun n => by
      rw [rho]; congr 2; ring
    simp only [this]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) hs]
    exact ofReal_ne_top
  have h : ∑' y : κ → ℤ, rho (∑ i, ((y i : ℝ) - (0 : κ → ℝ) i) ^ 2 / σ ^ 2) ≠ 0 ∧
      ∑' y : κ → ℤ, rho (∑ i, ((y i : ℝ) - (0 : κ → ℝ) i) ^ 2 / σ ^ 2) ≠ ∞ := by
    constructor
    · intro h0
      have := ENNReal.tsum_eq_zero.1 h0 0
      simp [rho] at this
    · simp only [hw]
      rw [tsum_pi_prod (α := fun _ : κ => ℤ) fun _ n => rho ((n : ℝ) ^ 2 / σ ^ 2)]
      exact ENNReal.prod_ne_top fun _ _ => h1
  refine ⟨(∑' y : κ → ℤ, rho (∑ i, ((y i : ℝ) - (0 : κ → ℝ) i) ^ 2 / σ ^ 2))⁻¹, fun y => ?_⟩
  rw [mask, dGaussVec, weighted, dif_pos h, PMF.normalize_apply]
  simp [sqNorm, Finset.sum_div]

theorem rho_add (x y : ℝ) : rho (x + y) = rho x * rho y := by
  rw [rho, rho, rho, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_add]

theorem rho_pow (x : ℝ) (n : ℕ) : rho x ^ n = rho (n * x) := by
  rw [rho, rho, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
  congr 2; ring

omit [DecidableEq κ] in
/-- Shifting the mask by an integer vector `c` has Renyi moment `exp (π a (a - 1) ‖c‖² / σ²)`. -/
theorem shift_pow_le {σ : ℝ} (hσ : 0 < σ) {a : ℕ} (ha : 1 ≤ a) (c : κ → ℤ)
    {f : (κ → ℤ) → ℝ≥0∞} (hf : ∀ z, f z ≤ 1) :
    Ex (mask κ σ) (fun y => f (c + y)) ^ a ≤
      ENNReal.ofReal (Real.exp (Real.pi * a * (a - 1) / σ ^ 2 * sqNorm c)) *
        Ex (mask κ σ) f ^ (a - 1) := by
  obtain ⟨Z, hZ⟩ := mask_apply (κ := κ) hσ
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  set K := ENNReal.ofReal
    (Real.exp (Real.pi * (b + 1 : ℕ) * ((b + 1 : ℕ) - 1) / σ ^ 2 * sqNorm c)) with hK
  have hK' : K = rho (-(((b : ℝ) + 1) * b * sqNorm c / σ ^ 2)) := by
    rw [hK, rho]; congr 2; push_cast; ring
  have hM : ∑' y : κ → ℤ, K * mask κ σ (y - b • c) = K := by
    have := (Equiv.subRight (b • c)).tsum_eq fun y => mask κ σ y
    simp only [Equiv.subRight_apply] at this
    rw [ENNReal.tsum_mul_left, this, PMF.tsum_coe, mul_one]
  have hq : Ex (mask κ σ) f = ∑' y : κ → ℤ, mask κ σ (c + y) * f (c + y) :=
    ((Equiv.addLeft c).tsum_eq fun z => mask κ σ z * f z).symm
  rw [hq, ← hM]
  refine tsum_pow_le ha fun y => ?_
  have hid : mask κ σ y ^ (b + 1) = K * mask κ σ (y - b • c) * mask κ σ (c + y) ^ b := by
    simp only [hZ, mul_pow, rho_pow, hK']
    have : ((b + 1 : ℕ) : ℝ) * (sqNorm y / σ ^ 2) = -(((b : ℝ) + 1) * b * sqNorm c / σ ^ 2) +
        sqNorm (y - b • c) / σ ^ 2 + b * (sqNorm (c + y) / σ ^ 2) := by
      have : ((b : ℝ) + 1) * sqNorm y + (b + 1) * b * sqNorm c =
          sqNorm (y - b • c) + b * sqNorm (c + y) := by
        simp only [sqNorm, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
        push_cast; ring
      push_cast
      linear_combination this / σ ^ 2
    rw [this, rho_add, rho_add]; ring
  simp only [Nat.add_sub_cancel, mul_pow, hid]
  rw [← mul_assoc (K * _)]
  exact mul_le_mul_right (pow_le_pow_right_of_le_one' (hf _) (by omega)) _

/-- `R s` over ℤ for `R i j = e (ρ i j)`. -/
def rowMul (e : Ω → ℤ) (ρ : κ → ι → Ω) (s : ι → ℤ) : κ → ℤ := fun i => ∑ j, e (ρ i j) * s j

/-- One key. `f ρ z` is the probability of the event given the matrix and the published `z`. -/
theorem mask_pow_le (he : IsBin1 e) {σ F2 : ℝ} (hσ : 0 < σ) {a : ℕ} (ha : 1 ≤ a)
    (hl : Real.pi * a * (a - 1) / σ ^ 2 * F2 < 1) (s : ι → ℤ) (hs : sqNorm s ≤ F2)
    {f : (κ → ι → Ω) → (κ → ℤ) → ℝ≥0∞} (hf : ∀ ρ z, f ρ z ≤ 1) :
    (Ex (uniformOfFintype (κ → ι → Ω)) fun ρ => Ex (mask κ σ) fun y => f ρ (rowMul e ρ s + y)) ^ a
      ≤ maskMoment (Fintype.card κ) a σ F2 *
        (Ex (uniformOfFintype (κ → ι → Ω)) fun ρ => Ex (mask κ σ) (f ρ)) ^ (a - 1) := by
  refine (Ex_pow_le _ ha fun ρ => shift_pow_le hσ ha (rowMul e ρ s) (hf ρ)).trans ?_
  gcongr
  have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hl0 : 0 ≤ Real.pi * a * (a - 1) / σ ^ 2 := by
    have := Real.pi_pos; have : (0 : ℝ) ≤ a - 1 := by linarith
    positivity
  have h := sum_exp_sq_le (κ := κ) he (fun j => (s j : ℝ)) hl0 hs hl
  have hc : (0 : ℝ) < Fintype.card (κ → ι → Ω) := by exact_mod_cast Fintype.card_pos
  simp only [Ex, uniformOfFintype_apply, tsum_fintype, ← mul_sum]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => (Real.exp_pos _).le, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_inv_of_pos hc, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [inv_mul_le_iff₀ hc]
  simpa [sqNorm, rowMul] using h

end Sylvanite.Math.Renyi
