import Ml87.Glaze.Moulin.Proof.Engine.HintPi
-- A copy of `Moulin.Proof.Engine.HintLine`, cut to what is used here, with no constant changed.
open Common.Gauss
noncomputable section
namespace Moulin.Engine.Hint
open Classical Finset
open scoped ENNReal
open Common (gauss)

theorem rho_join {s0 s1 s2 s3 : ℝ} (h1 : 0 < s1) (h2 : 0 < s2) (h0 : s0 ^ 2 = s1 ^ 2 + s2 ^ 2)
    (h3 : s3 ^ 2 = s1 ^ 2 * s2 ^ 2 / s0 ^ 2) (c e f : ℝ) :
    rho s2 (f - c) * rho s1 (e - f) = rho s0 (e - c) * rho s3 (f - (c * s1 ^ 2 + e * s2 ^ 2) / s0 ^ 2) := by
  unfold rho
  rw [← Real.exp_add, ← Real.exp_add, h3, h0]
  congr 1
  field_simp
  ring
theorem sum_apply {s0 s1 s2 s3 : ℝ} (h1 : 0 < s1) (h2 : 0 < s2) (hs3 : 0 < s3) (h0 : s0 ^ 2 = s1 ^ 2 + s2 ^ 2)
    (h3 : s3 ^ 2 = s1 ^ 2 * s2 ^ 2 / s0 ^ 2) (c : ℝ) (e : ℤ) : ∃ u,
    ((gauss s2 c).bind fun f => (gauss s1 0).map (f + ·)) e =
      .ofReal (rho s0 (e - c) / (theta s2 c * theta s1 0) * theta s3 u) := by
  refine ⟨(c * s1 ^ 2 + e * s2 ^ 2) / s0 ^ 2, ?_⟩
  have t1 := theta_pos h1 0
  have t2 := theta_pos h2 c
  rw [ENNReal.ofReal_mul (div_pos (rho_pos _ _) (mul_pos t2 t1)).le, ← tsum_weights hs3.ne', ← ENNReal.tsum_mul_left,
    PMF.bind_apply]
  refine tsum_congr fun f => ?_
  have h := Common.Subgaussian.map_equiv_apply (gauss s1 0) (Equiv.addLeft f) e
  rw [show (f + ·) = ⇑(Equiv.addLeft f) from rfl, h, gauss_apply h1.ne', gauss_apply h2.ne',
    ← ENNReal.ofReal_mul (div_pos (rho_pos _ _) t2).le, ← ENNReal.ofReal_mul (div_pos (rho_pos _ _) (mul_pos t2 t1)).le,
    div_mul_div_comm, show (((Equiv.addLeft f).symm e : ℤ) : ℝ) - 0 = e - f by
      simp only [Equiv.addLeft_symm, Equiv.coe_addLeft]; push_cast; ring, rho_join h1 h2 h0 h3, div_mul_eq_mul_div]
  rfl
theorem coset_apply {a : ℕ} (ha : 0 < a) (P : ℤ → PMF ℤ) (x : ℤ) :
    ((upto a).bind fun i => (P i).map fun e => i + a * e) x = (a : ℝ≥0∞)⁻¹ * P (x % a) (x / a) := by
  have ha' : (0 : ℤ) < a := by exact_mod_cast ha
  have hl := Int.emod_nonneg x ha'.ne'
  have hu := Int.emod_lt_of_pos x ha'
  have hi : (((⟨(x % a).toNat, by omega⟩ : Fin (a - 1 + 1)).val : ℕ) : ℤ) = x % a := Int.toNat_of_nonneg hl
  rw [upto, PMF.bind_map, PMF.bind_apply, tsum_eq_single ⟨(x % a).toNat, by omega⟩]
  · rw [PMF.uniformOfFintype_apply, Fintype.card_fin, Function.comp_apply, hi, Nat.sub_add_cancel ha, PMF.map_apply,
      tsum_eq_single (x / a), if_pos (Int.emod_add_mul_ediv x a).symm]
    intro e he
    refine if_neg fun h => he ?_
    have := Int.emod_add_mul_ediv x a
    exact Int.eq_of_mul_eq_mul_left ha'.ne' (by linarith)
  · intro i hi'
    rw [Function.comp_apply, PMF.map_apply, ENNReal.tsum_eq_zero.mpr, mul_zero]
    intro e
    refine if_neg fun h => hi' (Fin.ext ?_)
    have h1 : i.val < a := by have := i.2; omega
    have h2 : x % a = i.val := by
      rw [h, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by exact_mod_cast h1)]
    simp only [h2, Int.toNat_natCast]
theorem one_le_part {v : ℝ} (hv : 15 ≤ v) : 1 ≤ √(v - 3.2 ^ 2) := Real.one_le_sqrt.mpr (by linarith)
theorem one_le_join {v : ℝ} (hv : 15 ≤ v) : 1 ≤ 3.2 * √(v - 3.2 ^ 2) / √v := by
  rw [one_le_div (Real.sqrt_pos.mpr (by linarith)), Real.sqrt_le_left (by positivity), mul_pow,
    Real.sq_sqrt (by linarith)]
  linarith
def split (a : ℕ) (v c : ℝ) : PMF ℤ := (upto a).bind fun i => (gauss √(v - 3.2 ^ 2) ((c - i) / a)).bind fun f =>
  (gauss 3.2 0).map fun e => i + a * f + a * e
def perCoefficient (v : ℝ) : ℝ := let s2 := √(v - 3.2 ^ 2); let s3 := 3.2 * s2 / √v
  (1 + delta √v) ^ 2 * (1 + delta 3.2) * (1 + delta s2) / ((1 - delta √v) ^ 2 * (1 - delta s2) * (1 - delta s3))
theorem factor_pays {x0 x1 x2 x3 : ℝ} (h0 : 0 ≤ x0) (h0' : x0 < 1) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h2' : x2 < 1)
    (h13 : x1 ≤ x3) (h3' : x3 < 1) : let C := (1 + x0) ^ 2 * (1 + x1) * (1 + x2) / ((1 - x0) ^ 2 * (1 - x2) * (1 - x3))
    (1 + x3) * (1 + x0) / ((1 - x1) * (1 - x2)) ≤ C ∧ (1 + x1) * (1 + x2) / ((1 - x3) * (1 - x0)) ≤ C := by
  have d0 := sub_pos.mpr h0'
  have d1 := sub_pos.mpr (h13.trans_lt h3')
  have d2 := sub_pos.mpr h2'
  have d3 := sub_pos.mpr h3'
  have h3 := h1.trans h13
  constructor
  · have hq : (1 + x3) / (1 - x1) ≤ (1 + x1) / (1 - x3) := by rw [div_le_div_iff₀ d1 d3]; nlinarith
    have hr : 1 ≤ (1 + x0) * (1 + x2) / (1 - x0) ^ 2 := by rw [one_le_div (by positivity)]; nlinarith
    calc _ = (1 + x3) / (1 - x1) * ((1 + x0) / (1 - x2)) * 1 := by field_simp
      _ ≤ (1 + x1) / (1 - x3) * ((1 + x0) / (1 - x2)) * ((1 + x0) * (1 + x2) / (1 - x0) ^ 2) := by gcongr
      _ = _ := by field_simp
  · have hr : 1 ≤ (1 + x0) ^ 2 / ((1 - x0) * (1 - x2)) := by rw [one_le_div (by positivity)]; nlinarith
    calc _ = (1 + x1) * (1 + x2) / ((1 - x3) * (1 - x0)) * 1 := (mul_one _).symm
      _ ≤ (1 + x1) * (1 + x2) / ((1 - x3) * (1 - x0)) * ((1 + x0) ^ 2 / ((1 - x0) * (1 - x2))) := by gcongr
      _ = _ := by field_simp
theorem join_le {v : ℝ} (hv : 15 ≤ v) : 3.2 * √(v - 3.2 ^ 2) / √v ≤ 3.2 := by
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))]
  gcongr
  linarith
theorem perCoefficient_pays {v : ℝ} (hv : 15 ≤ v) : let s2 := √(v - 3.2 ^ 2); let s3 := 3.2 * s2 / √v
    (1 + delta s3) * (1 + delta √v) / ((1 - delta 3.2) * (1 - delta s2)) ≤ perCoefficient v ∧
      (1 + delta 3.2) * (1 + delta s2) / ((1 - delta s3) * (1 - delta √v)) ≤ perCoefficient v :=
  factor_pays (delta_nonneg _) (delta_lt_one (Real.one_le_sqrt.mpr (by linarith))) (delta_nonneg _) (delta_nonneg _)
    (delta_lt_one (one_le_part hv)) (delta_antitone (by linarith [one_le_join hv]) (join_le hv))
    (delta_lt_one (one_le_join hv))
theorem one_le_perCoefficient {v : ℝ} (hv : 15 ≤ v) : 1 ≤ perCoefficient v := by
  refine le_trans ?_ (perCoefficient_pays hv).2
  have d0 := sub_pos.mpr (delta_lt_one (Real.one_le_sqrt.mpr (by linarith : 1 ≤ v)))
  have d3 := sub_pos.mpr (delta_lt_one (one_le_join hv))
  rw [one_le_div (mul_pos d3 d0)]
  have n0 := delta_nonneg √v
  have n1 := delta_nonneg 3.2
  have n2 := delta_nonneg √(v - 3.2 ^ 2)
  have n3 := delta_nonneg (3.2 * √(v - 3.2 ^ 2) / √v)
  calc _ ≤ (1 : ℝ) * 1 := by gcongr <;> linarith
    _ ≤ _ := by gcongr <;> linarith
theorem split_close {a : ℕ} (ha : 0 < a) {v : ℝ} (hv : 15 ≤ v) (c : ℝ) :
    Close (.ofReal (perCoefficient v)) (split a v c) (gauss (a * √v) c) := by
  have h0 : 1 ≤ √v := Real.one_le_sqrt.mpr (by linarith)
  have h2 := one_le_part hv
  have h3 := one_le_join hv
  have e0 : √v ^ 2 = 3.2 ^ 2 + √(v - 3.2 ^ 2) ^ 2 := by
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
  have hsplit : split a v c = (upto a).bind fun i =>
      ((gauss √(v - 3.2 ^ 2) ((c - i) / a)).bind fun f => (gauss 3.2 0).map (f + ·)).map fun e => i + a * e := by
    simp only [split, PMF.map_bind, PMF.map_comp, Function.comp_def, mul_add, add_assoc]
  have e3 : (3.2 * √(v - 3.2 ^ 2) / √v) ^ 2 = 3.2 ^ 2 * √(v - 3.2 ^ 2) ^ 2 / √v ^ 2 := by rw [div_pow, mul_pow]
  have e4 : 3.2 * √(v - 3.2 ^ 2) / √v * √v = 3.2 * √(v - 3.2 ^ 2) := div_mul_cancel₀ _ (by linarith)
  have hC := one_le_perCoefficient hv
  obtain ⟨up, down⟩ := perCoefficient_pays hv
  rw [hsplit]
  generalize perCoefficient v = C at *
  generalize 3.2 * √(v - 3.2 ^ 2) / √v = s3 at *
  generalize √(v - 3.2 ^ 2) = s2 at *
  generalize √v = s0 at *
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have p0 : 0 < s0 := by linarith
  have p1 : (0 : ℝ) < 3.2 := by norm_num
  have p2 : 0 < s2 := by linarith
  have p3 : 0 < s3 := by linarith
  have d0 := sub_pos.mpr (delta_lt_one h0)
  have d1 := sub_pos.mpr (delta_lt_one (a := 3.2) (by norm_num))
  have d2 := sub_pos.mpr (delta_lt_one h2)
  have d3 := sub_pos.mpr (delta_lt_one h3)
  have n0 := delta_nonneg s0
  have n1 := delta_nonneg 3.2
  have n2 := delta_nonneg s2
  have n3 := delta_nonneg s3
  have t0 := theta_pos (show 0 < a * s0 by positivity) c
  have t1 := theta_pos p1 0
  have b0 := theta_mem p0 (le_mul_of_one_le_left p0.le ha') c
  have b1 := theta_mem p1 le_rfl 0
  have hπ : 0 < √(2 * Real.pi) := by positivity
  rw [Close, Under, Under, ← forall_and]
  intro x
  obtain ⟨u, hu⟩ := sum_apply p1 p2 p3 e0 e3 ((c - (x % a : ℤ)) / a) (x / a)
  have hx : rho s0 ((x / a : ℤ) - (c - (x % a : ℤ)) / a) = rho (a * s0) (x - c) := by
    have h : (x : ℝ) = (x % a : ℤ) + a * (x / a : ℤ) := by exact_mod_cast (Int.emod_add_mul_ediv x a).symm
    unfold rho
    congr 1
    generalize ((x % a : ℤ) : ℝ) = i at *
    generalize ((x / a : ℤ) : ℝ) = e at *
    rw [h]
    field_simp
    ring
  have hp := rho_pos (a * s0) (x - c)
  have t2 := theta_pos p2 ((c - (x % a : ℤ)) / a)
  have t3 := theta_pos p3 u
  have b2 := theta_mem p2 le_rfl ((c - (x % a : ℤ)) / a)
  have b3 := theta_mem p3 le_rfl u
  rw [coset_apply ha, hu, hx, gauss_apply (show 0 < a * s0 by positivity).ne', ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  generalize theta s2 ((c - (x % a : ℤ)) / a) = θ2 at *
  generalize theta s3 u = θ3 at *
  generalize theta 3.2 0 = θ1 at *
  generalize theta (a * s0) c = θ0 at *
  generalize rho (a * s0) (x - c) = R at *
  generalize √(2 * Real.pi) = π2 at *
  have e5 : s3 = 3.2 * s2 / s0 := eq_div_of_mul_eq p0.ne' e4
  constructor <;> refine ENNReal.ofReal_le_ofReal ?_
  · calc _ = θ3 * θ0 / (a * θ1 * θ2) * (R / θ0) := by field_simp
      _ ≤ s3 * π2 * (1 + delta s3) * (a * s0 * π2 * (1 + delta s0)) /
          (a * (3.2 * π2 * (1 - delta 3.2)) * (s2 * π2 * (1 - delta s2))) * (R / θ0) := by
        gcongr <;> first | exact b0.2 | exact b1.1 | exact b2.1 | exact b3.2
      _ = (1 + delta s3) * (1 + delta s0) / ((1 - delta 3.2) * (1 - delta s2)) * (R / θ0) := by
        generalize delta s3 = x3
        rw [e5]
        field_simp
      _ ≤ _ := by gcongr
  · calc _ = a * θ1 * θ2 / (θ3 * θ0) * ((a : ℝ)⁻¹ * (R / (θ2 * θ1) * θ3)) := by field_simp
      _ ≤ a * (3.2 * π2 * (1 + delta 3.2)) * (s2 * π2 * (1 + delta s2)) /
          (s3 * π2 * (1 - delta s3) * (a * s0 * π2 * (1 - delta s0))) * ((a : ℝ)⁻¹ * (R / (θ2 * θ1) * θ3)) := by
        gcongr <;> first | exact b0.1 | exact b1.2 | exact b2.2 | exact b3.1
      _ = (1 + delta 3.2) * (1 + delta s2) / ((1 - delta s3) * (1 - delta s0)) * ((a : ℝ)⁻¹ * (R / (θ2 * θ1) * θ3)) := by
        generalize delta s3 = x3 at d3
        rw [e5]
        field_simp
      _ ≤ _ := by gcongr
end Moulin.Engine.Hint
