import Ml87.Glaze.Common.Projection.Proof.Markov
import Ml87.Glaze.Moulin.Proof.Engine.SoundPlan
-- A copy of `Moulin.Proof.Engine.SoundJlMain`, cut to what is used here, with no constant changed.
open Common Common.Projection
open scoped BigOperators Real ENNReal

namespace Moulin.Engine.Sound.Jl
open Classical

theorem num_raw : (2.7182818286 : ℝ) ^ 125 * ((54109 / 100000 : ℝ) ^ 256) ^ 2 ≤
    ((2 : ℝ)⁻¹ ^ 137 * (12657 / 10000)) ^ 2 := by
  norm_num

theorem num : Real.exp (5 / 2 * 25) * rho ^ 256 ≤ (2 : ℝ) ^ (-136.66 : ℝ) := by
  have hL : (12657 / 10000 : ℝ) ≤ (2 : ℝ) ^ (0.34 : ℝ) := by
    have h1 : ((12657 / 10000 : ℝ)) ^ (50 : ℕ) ≤ ((2 : ℝ) ^ (0.34 : ℝ)) ^ (50 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (0.34 : ℝ)), ← Real.rpow_mul (by norm_num),
        show (0.34 : ℝ) * ((50 : ℕ) : ℝ) = ((17 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1
  have h2 : (2 : ℝ) ^ (-136.66 : ℝ) = (2 : ℝ)⁻¹ ^ 137 * (2 : ℝ) ^ (0.34 : ℝ) := by
    rw [show (-136.66 : ℝ) = -((137 : ℕ) : ℝ) + 0.34 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
  rw [h2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hL (by positivity))
  refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
  rw [mul_pow, ← Real.exp_nat_mul]
  have he : Real.exp ((2 : ℕ) * (5 / 2 * 25)) = Real.exp 1 ^ 125 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [he]
  have h1 : Real.exp 1 ^ 125 ≤ (2.7182818286 : ℝ) ^ 125 :=
    pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 125
  calc Real.exp 1 ^ 125 * (rho ^ 256) ^ 2 ≤ (2.7182818286 : ℝ) ^ 125 * (rho ^ 256) ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ ≤ ((2 : ℝ)⁻¹ ^ 137 * (12657 / 10000)) ^ 2 := by unfold rho; exact num_raw

end Moulin.Engine.Sound.Jl

namespace Moulin.Engine.Sound
open Classical Moulin.Engine.Sound.Jl

theorem projection : Projection := by
  intro ι _ M b v y hb h4 hv
  have hMr : (0 : ℝ) < M := by linarith
  have hM : 0 < M := by exact_mod_cast hMr
  have hcm : ∀ x : ℤ, ((x : ZMod M).valMinAbs : ℝ) = ((cm M x : ℤ) : ℝ) := fun x => by
    rw [cm_eq_valMinAbs hM]
  have hns : ∀ {κ : Type} [Fintype κ] (z : κ → ℤ),
      ((∑ r, ((z r : ZMod M).valMinAbs) ^ 2 : ℤ) : ℝ) = nsq M z := fun z => by
    unfold nsq; rw [Int.cast_sum]; simp only [Int.cast_pow, hcm]
  have ha : 0 < sc b := sc_pos hb
  set K := Real.exp (5 / 2 * 25) with hK
  let w : (Fin 256 → ι → Fin 4) → Fin 256 → ℤ := fun u r => ∑ i, tdec (u r i) * v i + y r
  let f : (Fin 256 → ι → Fin 4) → ℝ := fun u => ∏ r, Projection.theta (sc b) M (w u r : ℝ)
  have hf0 : ∀ u, 0 ≤ f u := fun u => Finset.prod_nonneg fun r _ => theta_nonneg _ _ _
  have hv' : b ^ 2 ≤ nsq M v := by rw [← hns]; exact hv
  have hpt : ∀ u : Fin 256 → ι → Fin 4,
      (if ((∑ r, ((∑ i, ![0, 0, 1, -1] (u r i) * v i + y r : ℤ) : ZMod M).valMinAbs ^ 2 : ℤ) : ℝ) ≤ 25 * b ^ 2
        then (1 : ℝ≥0∞) else 0) ≤ ENNReal.ofReal (K * f u) := by
    intro u
    split_ifs with hE
    · rw [ENNReal.one_le_ofReal]
      have h1 := exp_le_prod_theta ha M hM (w u)
      have hn : nsq M (w u) ≤ 25 * b ^ 2 := by rw [← hns]; exact hE
      have h2 : Real.exp (-(sc b * (25 * b ^ 2))) ≤ Real.exp (-sc b * nsq M (w u)) :=
        Real.exp_le_exp.2 (by nlinarith)
      have hc : sc b * (25 * b ^ 2) = 5 / 2 * 25 := by unfold sc; field_simp
      rw [hc] at h2
      have h3 : Real.exp (-(5 / 2 * 25)) * K = 1 := by rw [hK, ← Real.exp_add]; simp
      nlinarith [Real.exp_pos (5 / 2 * 25), hf0 u]
    · positivity
  have hrow : ∀ r : Fin 256, ∑ row : ι → Fin 4, Projection.theta (sc b) M ((∑ i, tdec (row i) * v i + y r : ℤ) : ℝ) ≤
      4 ^ Fintype.card ι * rho := fun r => row_le M hb h4 v (y r) hv'
  have hsum : ∑ u, f u =
      ∏ r : Fin 256, ∑ row : ι → Fin 4, Projection.theta (sc b) M ((∑ i, tdec (row i) * v i + y r : ℤ) : ℝ) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  have hbound : ∑ u, f u ≤ (4 ^ Fintype.card ι * rho) ^ 256 := by
    rw [hsum, show (4 ^ Fintype.card ι * rho) ^ 256 = ∏ _r : Fin 256, (4 ^ Fintype.card ι * rho : ℝ) by simp]
    exact Finset.prod_le_prod₀ (fun r _ => Finset.sum_nonneg fun _ _ => theta_nonneg _ _ _) (fun r _ => hrow r)
  have hcard : (Fintype.card (Fin 256 → ι → Fin 4) : ℝ≥0∞) =
      ENNReal.ofReal (((4 : ℝ) ^ Fintype.card ι) ^ 256) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by norm_num)]
    simp
  unfold mean
  rw [tsum_fintype]
  calc ∑ u, PMF.uniformOfFintype (Fin 256 → ι → Fin 4) u * _
      ≤ ∑ u, (Fintype.card (Fin 256 → ι → Fin 4) : ℝ≥0∞)⁻¹ * ENNReal.ofReal (K * f u) := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [PMF.uniformOfFintype_apply]
        gcongr
        exact hpt u
    _ = (Fintype.card (Fin 256 → ι → Fin 4) : ℝ≥0∞)⁻¹ * ENNReal.ofReal (K * ∑ u, f u) := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun u _ => mul_nonneg (Real.exp_pos _).le (hf0 u)]
    _ ≤ (Fintype.card (Fin 256 → ι → Fin 4) : ℝ≥0∞)⁻¹ *
          ENNReal.ofReal (((4 : ℝ) ^ Fintype.card ι) ^ 256 * (K * rho ^ 256)) := by
        gcongr _ * ENNReal.ofReal ?_
        calc K * ∑ u, f u ≤ K * (4 ^ Fintype.card ι * rho) ^ 256 :=
              mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
          _ = ((4 : ℝ) ^ Fintype.card ι) ^ 256 * (K * rho ^ 256) := by ring
    _ = ENNReal.ofReal (K * rho ^ 256) := by
        rw [ENNReal.ofReal_mul (by positivity), hcard, ← mul_assoc, ENNReal.inv_mul_cancel
          (by simp) (by simp), one_mul]
    _ ≤ pow2 (-136.66) := ENNReal.ofReal_le_ofReal num
end Moulin.Engine.Sound
