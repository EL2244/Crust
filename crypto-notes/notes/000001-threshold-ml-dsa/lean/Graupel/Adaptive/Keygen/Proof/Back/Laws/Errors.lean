import Graupel.Adaptive.Keygen.Proof.Back.Laws.Turn
import Graupel.Keygen.Whole.Proof.Laws.Errors
/-! # The way back: the errors are drawn before their projections again -/
noncomputable section
namespace Graupel.Keygen.Whole.Turn
open Classical Finset Function Common Common.Lattice Common.Gauss Matrix PerGroup
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk places group indep
variable (P : Public)

theorem new_le (narrow : Stretch P.bits 61440 208) (g : Group) {d : ℝ} {k : ℝ≥0∞}
    (hσ : 2 ≤ errorWidth g) (hτ : 2 ≤ hard g) (hd : 2 ≤ d) (room : 1 / errorWidth g ^ 2 + 208 ^ 2 / hard g ^ 2 ≤ 1 / d ^ 2)
    (split : Good (groupPrecision P g) (fun _ => d) → ∀ c,
      RatioLe k (splitErrors P g c) ((gaussMat (groupPrecision P g) c).map fun u a k => u (a, k))) :
    RatioLe (.ofReal (Real.exp (unit / 1000)) * k) (new P g) (old P g) := by
  have below := below_precision (stretch P narrow) room
  have first := hints (σ := fun _ => errorWidth g) (d := fun _ => d) 0 (τ := fun _ => hard g) 0 (B := P.onParts)
    (fun _ => by linarith) (fun _ => by linarith) (fun _ => by linarith) below
  have good : Good (groupPrecision P g) fun _ => d := ⟨Hint.pd fun _ => by linarith, below, fun _ => by linarith⟩
  have second := first.map fun y => ((fun a k => y.1 (a, k), y.2) : Parts × (Fin 512 → ℤ))
  have third : RatioLe k (new P g) ((hinted (fun _ => errorWidth g) (fun _ => hard g) P.onParts 0).bind fun y =>
      ((gaussMat (groupPrecision P g) y.2).map fun u a k => u (a, k)).map (·, y.1)) :=
    RatioLe.bind_right _ fun y _ => (split good y.2).map _
  rw [mul_comm]
  refine RatioLe.trans third (RatioLe.mono (k := .ofReal (loss (fun _ : Fin 4 × Fin 15360 => errorWidth g) *
    loss (fun _ : Fin 512 => hard g) * loss fun _ : Fin 4 × Fin 15360 => d)) ?_ ?_)
  · convert second using 1
    · refine ext_mean fun G => ?_
      simp only [groupPrecision, mean_bind, mean_bind', mean_map, mean_pure', zero_add]
    · refine ext_mean fun G => ?_
      simp only [old, partsOf_eq, mean_bind, mean_bind', mean_map, mean_pure', Pi.zero_apply, sub_zero, add_zero]
      refine congrArg _ (funext fun z => ?_)
      rw [← funext (image_flat P z), mean_indep_centre (by linarith)]
      refine congrArg _ (funext fun m => congrArg G (Prod.ext rfl (funext fun r => ?_)))
      simp only [Projection.image, Pi.zero_apply, add_zero]
      exact add_comm _ _
  · have l1 := loss_le_unit (ι := Fin 4 × Fin 15360) (by norm_num) (delta_wide hσ)
    have l2 := loss_le_unit (ι := Fin 512) (by norm_num) (delta_wide hτ)
    have l3 := loss_le_unit (ι := Fin 4 × Fin 15360) (by norm_num) (delta_wide hd)
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul (mul_le_mul l1 l2 (loss_pos fun _ => by linarith).le (Real.exp_pos _).le) l3
      (loss_pos fun _ => by linarith).le (by positivity)).trans ?_)
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    have := unit_pos
    push_cast
    linarith
theorem long_le (narrow : Stretch P.bits 61440 208) {g : Group} (h : ¬ g.Seed) :
    RatioLe (.ofReal (Real.exp (unit / 60))) (new P g) (old P g) := by
  have e : errorWidth g = √25.92 := if_neg h
  have all := new_le P narrow g (d := 3.4291) (k := .ofReal (loss (fun _ : Fin 4 × Fin 15360 => 1.15) *
      loss fun _ : Fin 4 × Fin 15360 => 1.23)) (e ▸ Real.le_sqrt_of_sq_le (by norm_num)) (by rw [hard_long h]; norm_num)
    (by norm_num) (by rw [e, hard_long h, Real.sq_sqrt (by norm_num)]; norm_num) fun good c => by
      have one := (splits (fun _ => 3.2) (fun _ => 1.15) (fun _ => 1.23) 0 c good fun _ => by norm_num).map
        fun u a k => u (a, k)
      rw [zero_add] at one
      convert one using 1
      refine ext_mean fun G => ?_
      simp only [splitErrors, if_neg h, conv, partsOf_eq, mean_bind', mean_map, mean_pure', Pi.zero_apply]
      rw [mean_comm]
      refine congrArg _ (funext fun a => congrArg _ (funext fun u => congrArg G (funext₂ fun i k => ?_)))
      exact add_comm (u (i, k)) (a (i, k))
  refine all.mono ?_
  have l1 := loss_le_unit (ι := Fin 4 × Fin 15360) (w := 1.15) (by norm_num) (delta_le_unit 23 (by norm_num) (by norm_num))
  have l2 := loss_le_unit (ι := Fin 4 × Fin 15360) (w := 1.23) (by norm_num) (delta_le_unit 28 (by norm_num) (by norm_num))
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (mul_le_mul l1 l2 (loss_pos fun _ => by norm_num).le
    (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have := unit_pos
  push_cast
  linarith
theorem seed_le (narrow : Stretch P.bits 61440 208) {g : Group} (h : g.Seed) :
    RatioLe (.ofReal (Real.exp (unit / 60))) (new P g) (old P g) := by
  have e : errorWidth g = 13.2 * √585 := by
    rw [errorWidth, if_pos h, width, chainDeviation]
    norm_num [List.range', chainWeight]
  have all := new_le P narrow g (d := 215.39) (k := .ofReal (Real.exp (2 ^ (-19.5 : ℝ))))
    (by rw [e]; linarith [Real.le_sqrt_of_sq_le (show (1 : ℝ) ^ 2 ≤ 585 by norm_num)]) (by rw [hard_seed h]; norm_num)
    (by norm_num) (by rw [e, hard_seed h, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num) fun good c => by
      rw [splitErrors, if_pos h]
      exact seeds c good.pd good.below
  refine all.mono ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, show (-19.5 : ℝ) = -(13.5 + (6 : ℕ)) by norm_num, unit_div]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have := unit_pos
  linarith
/-- One Gaussian is nearly a low limb plus 2 ^ 16 times a high limb. -/
theorem limbs : RatioLe (.ofReal (Real.exp (unit / 10))) (indep fun _ => gauss tieWidth)
    ((indep fun _ : Fin 512 => gauss 180000).bind fun lo =>
      (indep fun _ : Fin 512 => gauss 90600).map fun hi r => lo r + 2 ^ 16 * hi r) := by
  have square : tieWidth ^ 2 = 180000 ^ 2 + ((2 ^ 16 : ℤ) : ℝ) ^ 2 * 90600 ^ 2 := by
    rw [tieWidth, Real.sq_sqrt (by norm_num)]; norm_num
  have pos : 0 < tieWidth := Real.sqrt_pos.2 (by norm_num)
  have room : 2 * tieWidth ≤ 180000 * 90600 := (abs_le_of_sq_le_sq' (by rw [mul_pow, square]; norm_num) (by norm_num)).2
  have one := (conv_gauss_scaled (by norm_num) (by norm_num) pos (2 ^ 16) square one_le_two room 0 0).2
  rw [mul_zero, add_zero] at one
  have all := ratioLe_indep (ι := Fin 512) fun _ => one
  have same : (indep fun _ : Fin 512 => conv (gauss 180000) ((gauss 90600).map (2 ^ 16 * ·))) =
      (indep fun _ : Fin 512 => gauss 180000).bind fun lo =>
        (indep fun _ : Fin 512 => gauss 90600).map fun hi r => lo r + 2 ^ 16 * hi r := ext_mean fun G => by
    have e : conv (gauss 180000) ((gauss 90600).map (2 ^ 16 * ·)) =
        (gauss 180000).bind fun lo => (gauss 90600).map fun hi => lo + 2 ^ 16 * hi :=
      ext_mean fun G => by simp only [conv, mean_bind', mean_pure', mean_bind, mean_map]
    simp only [e, mean_indep_bind, mean_indep_map, mean_bind, mean_map]
  rw [← same]
  refine all.mono ?_
  have l := loss_le_unit (ι := Fin 512) (by norm_num) (delta_wide le_rfl)
  rw [loss, prod_const, card_univ] at l
  rw [← ENNReal.ofReal_pow (div_pos (one_add_delta_pos _) (one_sub_delta_pos one_le_two)).le]
  refine ENNReal.ofReal_le_ofReal (l.trans (Real.exp_le_exp.2 ?_))
  rw [Fintype.card_fin]
  have := unit_pos
  push_cast
  linarith
theorem onErrors (narrow : Narrow P.bits) :
    RatioLe (.ofReal (Real.exp (2 ^ (-13.5 : ℝ)))) (maskedThird P 0 0) (maskedSecond P) := by
  have each (g : Group) : RatioLe (.ofReal (Real.exp (unit / 60))) (new P g) (old P g) := by
    by_cases h : g.Seed
    exacts [seed_le P narrow.1 h, long_le P narrow.1 h]
  rw [second_eq, third_eq]
  refine RatioLe.bind_right _ fun y _ => RatioLe.bind_right _ fun m' _ => RatioLe.bind_right _ fun n _ => RatioLe.map ?_ _
  refine ((ratioLe_indep each).bind fun x _ => limbs.map _).mono ?_
  rw [Groups.card_group, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_nat_mul,
    ← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by push_cast; rw [← unit]; linarith))
end Graupel.Keygen.Whole.Turn
