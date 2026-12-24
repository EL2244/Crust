import Glaze.Finer.Game.Statement.Integer
import Glaze.Finer.Game.Proof.Continuous
import Common.Tools.GaussConv
import Common.Ladder.Proof.Convolve
-- A copy of `Glaze.Game.Proof.IntegerLink` for cells of 11 bits and more signers.
/-! # From an integer secret to the grid -/
noncomputable section
namespace Glaze.Game.Integer
open Common hiding Vec
open Common.Gauss Common.KeyOnly JointTest Classical Function NormalForm Real
open scoped ENNReal

/-- A value on the grid plus an integer, for one coefficient. -/
def summed (σ w : ℝ) : PMF ℤ := conv (gauss (64 * √(σ ^ 2 - w ^ 2))) ((gauss w).map ((64 : ℤ) * ·))
/-- Two ratios whose product is `(1 + d)/(1 - d)`. -/
theorem two_ways {σ w α d : ℝ} (hw : 0 < w) (lt : w < σ) (hα : 0 < α) (room : α ^ 2 * σ ^ 2 ≤ (σ ^ 2 - w ^ 2) * w ^ 2) (hd : delta α ≤ d) (d1 : d < 1) :
    ∃ k k' : ℝ, 0 ≤ k ∧ 1 ≤ k' ∧ k * k' = (1 + d) / (1 - d) ∧
      RatioLe (.ofReal k) (gauss (64 * σ)) (summed σ w) ∧ RatioLe (.ofReal k') (summed σ w) (gauss (64 * σ)) := by
  have hσ : 0 < σ := hw.trans lt
  have v : 0 < σ ^ 2 - w ^ 2 := by nlinarith
  have sq := sq_sqrt v.le
  have hg := sqrt_pos.2 v
  unfold summed
  generalize √(σ ^ 2 - w ^ 2) = g at sq hg
  have hu : 0 < g * w / σ := by positivity
  have le : α ≤ g * w / σ := by
    rw [le_div_iff₀ hσ]; exact (sq_le_sq₀ (by positivity) (by positivity)).1 (by rw [mul_pow, mul_pow, sq]; exact room)
  have mass := conv_gauss_apply (a := 64 * g) (b := w) (c := 64 * σ) (w := g * w / σ) (by positivity) hw (by positivity) 64
    (by push_cast; nlinarith) (by field_simp) 0 0
  simp only [mul_zero, add_zero] at mass
  set K := theta (64 * σ) 0 / (theta (64 * g) 0 * theta w 0)
  have hK : 0 < K := div_pos (theta_pos (by positivity) _) (mul_pos (theta_pos (by positivity) _) (theta_pos hw _))
  set m := g * w / σ * √(2 * π)
  have hm : 0 < m := by positivity
  have d0 : 0 < 1 - d := sub_pos.2 d1
  have band (x : ℝ) : m * (1 - d) ≤ theta (g * w / σ) x ∧ theta (g * w / σ) x ≤ m * (1 + d) :=
    ⟨le_trans (by gcongr) (theta_mem hα le x).1, (theta_mem hα le x).2.trans (by gcongr)⟩
  have up : RatioLe (.ofReal (K * (m * (1 + d)))) (conv (gauss (64 * g)) ((gauss w).map ((64 : ℤ) * ·))) (gauss (64 * σ)) := fun z => by
    rw [mass]; exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (band _).2 hK.le)) _
  refine ⟨(K * (m * (1 - d)))⁻¹, _, by positivity, ENNReal.one_le_ofReal.1 up.one_le, by field_simp, fun z => ?_, up⟩
  rw [mass, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  refine le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 ?_)
  rw [← div_eq_inv_mul, one_le_div (by positivity)]
  exact mul_le_mul_of_nonneg_left (band _).1 hK.le

/-- All coefficients. -/
def sums (σ w : ℝ × ℝ) : PMF Pair := indep₂ (fun _ => summed σ.1 w.1) fun _ => summed σ.2 w.2
theorem mean_sums (σ w : ℝ × ℝ) (φ : Pair → ℝ≥0∞) : mean (sums σ w) φ = mean (gauss₂ w.1 w.2) fun s =>
    mean (gauss₂ (64 * √(σ.1 ^ 2 - w.1 ^ 2)) (64 * √(σ.2 ^ 2 - w.2 ^ 2))) fun x => φ (x + (fun i => 64 * s.1 i, fun i => 64 * s.2 i)) := by
  rw [mean_comm]
  refine (congrArg (mean · φ) (Ladder.indep₂_conv ..)).trans ?_
  simp only [conv, mean_bind', mean_pure']
  refine mean_congr _ fun x _ => ?_
  rw [mean_indep₂, mean_gauss₂, Ladder.each_map _ _ fun _ => ((64 : ℤ) * ·), Ladder.each_map _ _ fun _ => ((64 : ℤ) * ·)]
  simp only [mean_map]
theorem view_add (x s : Pair) : view (x + (fun i => 64 * s.1 i, fun i => 64 * s.2 i)) =
    ((view x).1, modq s.1 + (view x).2.1, modq s.2 + (view x).2.2) := by
  simp only [view, Prod.fst_add, Prod.snd_add, Pi.add_apply, Int.add_mul_emod_self_left, Int.add_mul_ediv_left _ _ (show (64 : ℤ) ≠ 0 by norm_num)]
  refine congrArg _ (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;> simp only [modq, Pi.add_apply, Int.cast_add, add_comm]
variable (D : Pair → Rho × Mat → Common.Vec 6 Fq → P Prop)
theorem mlwe_eq (σ w : ℝ × ℝ) : World.rom.mlwe (gauss₂ w.1 w.2) (widened σ w D) = (onReal D (sums σ w)).toReal - (onIdeal D (sums σ w)).toReal := by
  let p := gauss₂ (64 * √(σ.1 ^ 2 - w.1 ^ 2)) (64 * √(σ.2 ^ 2 - w.2 ^ 2))
  have run (a t) : passes (widened σ w D a t) = mean p fun x => passes (D (view x).1 a (t + (a.2.app (view x).2.1 + (view x).2.2))) :=
    (passes_sample _ _).trans (mean_map ..)
  have e : World.rom.mlwe (gauss₂ w.1 w.2) (widened σ w D) =
      (mean (Common.unif (Rho × Mat)) fun a => mean (gauss₂ w.1 w.2) fun s => passes (widened σ w D a (image a.2 s))).toReal -
      (mean (Common.unif (Rho × Mat)) fun a => mean (Common.unif _) fun t => passes (widened σ w D a t)).toReal :=
    congrArg₂ (· - ·) (World.rom_pr _) (World.rom_pr _)
  rw [e, onReal, onIdeal, mean_unif_prod, mean_unif_prod, mean_comm, mean_comm (Common.unif Rho)]
  simp only [run, mean_sums, view_add]
  refine congrArg₂ (·.toReal - ·.toReal) (mean_congr _ fun A _ => ?_) (mean_congr _ fun A _ => ?_)
  · refine (mean_comm ..).trans (mean_congr _ fun s _ => (mean_comm ..).trans (mean_congr _ fun x _ => mean_congr _ fun ρ _ => ?_))
    rw [app_add, add_add_add_comm]; rfl
  · rw [mean_const]
    refine .trans (mean_congr _ fun ρ _ => mean_comm ..) ((mean_comm ..).trans (mean_congr _ fun x _ => mean_congr _ fun ρ _ => ?_))
    exact mean_unif_equiv (.addRight (A.app (view x).2.1 + (view x).2.2)) fun t => passes (D (view x).1 (ρ, A) t)

theorem rows_room : ∀ ρ ∈ rows, ρ.T < ρ.N → 7.198 ≤ ρ.grid.1 ∧ ρ.grid.1 ≤ 7.2 ∧ 1.4666 ≤ ρ.grid.2 ∧ ρ.grid.2 ≤ 1.475 := by
  decide +kernel
theorem figure : ((1 + 2⁻¹ ^ 18) / (1 - 2⁻¹ ^ 18)) ^ 1280 * ((1 + 2⁻¹ ^ 12) / (1 - 2⁻¹ ^ 12)) ^ 1536 ≤ (2.15 : ℝ) := by
  have : ((1 + 2⁻¹ ^ 18) / (1 - 2⁻¹ ^ 18)) ^ 1280 * ((1 + 2⁻¹ ^ 12) / (1 - 2⁻¹ ^ 12)) ^ 1536 ≤ (2.15 : ℚ) := by decide +kernel
  have := (Rat.cast_le (K := ℝ)).2 this
  push_cast at this
  exact this
theorem small {α : ℝ} {k : ℕ} (hα : 0 < α) (h8 : 8 ≤ 2 * 9.8696 * α ^ 2) (h : (k + 1) * 0.6931471808 + 1 / 1000 ≤ 2 * 9.8696 * α ^ 2) :
    delta α ≤ 2⁻¹ ^ k := by
  have p : 2 * 9.8696 * α ^ 2 ≤ 2 * π ^ 2 * α ^ 2 := by
    have := pi_gt_d6
    gcongr; nlinarith
  have l := mul_le_mul_of_nonneg_left log_two_lt_d9.le (show (0 : ℝ) ≤ k + 1 by positivity)
  rw [inv_pow, ← rpow_natCast, ← rpow_neg two_pos.le]
  exact delta_le_rpow hα (h8.trans p) (by linarith)

theorem link : IntegerLink := by
  intro ρ row lt σ D y hy
  obtain ⟨a₁, b₁, a₂, b₂⟩ := rows_room ρ row lt
  replace a₁ : (7.198 : ℝ) ≤ σ.1 := le_of_eq_of_le (by norm_num) ((Rat.cast_le (K := ℝ)).2 a₁)
  replace b₁ : σ.1 ≤ (7.2 : ℝ) := le_of_le_of_eq ((Rat.cast_le (K := ℝ)).2 b₁) (by norm_num)
  replace a₂ : (1.4666 : ℝ) ≤ σ.2 := le_of_eq_of_le (by norm_num) ((Rat.cast_le (K := ℝ)).2 a₂)
  replace b₂ : σ.2 ≤ (1.475 : ℝ) := le_of_le_of_eq ((Rat.cast_le (K := ℝ)).2 b₂) (by norm_num)
  obtain ⟨k₁, l₁, p₁, o₁, e₁, r₁, s₁⟩ := two_ways (σ := σ.1) (w := 7.15) (α := 0.82) (by norm_num) (by linarith) (by norm_num) (by nlinarith)
    (small (k := 18) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  obtain ⟨k₂, l₂, p₂, o₂, e₂, r₂, s₂⟩ := two_ways (σ := σ.2) (w := 1.22) (α := 0.676) (by norm_num) (by linarith) (by norm_num) (by nlinarith)
    (small (k := 12) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  have pack {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) : ENNReal.ofReal x ^ 1280 * ENNReal.ofReal z ^ 1536 = .ofReal (x ^ 1280 * z ^ 1536) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hx, ENNReal.ofReal_pow hz]
  have r : RatioLe _ (gauss₂ (64 * σ.1) (64 * σ.2)) (sums σ (7.15, 1.22)) := ratioLe_indep₂ (fun _ => r₁) fun _ => r₂
  have s : RatioLe _ (sums σ (7.15, 1.22)) (gauss₂ (64 * σ.1) (64 * σ.2)) := ratioLe_indep₂ (fun _ => s₁) fun _ => s₂
  rw [pack p₁ p₂] at r
  rw [pack (zero_le_one.trans o₁) (zero_le_one.trans o₂)] at s
  have both : k₁ ^ 1280 * k₂ ^ 1536 * (l₁ ^ 1280 * l₂ ^ 1536) ≤ 2.15 := by
    rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow, e₁, e₂]; exact figure
  have k0 : 0 ≤ k₁ ^ 1280 * k₂ ^ 1536 := by positivity
  have l1 : 1 ≤ l₁ ^ 1280 * l₂ ^ 1536 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ o₁) (one_le_pow₀ o₂)
  generalize k₁ ^ 1280 * k₂ ^ 1536 = k at *
  generalize l₁ ^ 1280 * l₂ ^ 1536 = l at *
  have real : (onReal D _).toReal ≤ _ * (onReal D _).toReal := carried k0 r fun _ _ => mean_le_one _ fun _ => passes_le _
  have ideal : (onIdeal D _).toReal ≤ _ * (onIdeal D _).toReal :=
    carried (zero_le_one.trans l1) s fun _ _ => mean_le_one _ fun _ => mean_le_one _ fun _ => passes_le _
  have grid : gridMlwe σ D = _ := congrArg₂ (· - ·) (real_eq D σ) (ideal_eq D σ)
  replace hy := (ideal_eq D σ).ge.trans hy
  rw [grid, show World.rom.mlwe (gauss₂ 7.15 1.22) _ = _ from mlwe_eq D σ (7.15, 1.22)]
  have i0 : 0 ≤ (onIdeal D (gauss₂ (64 * σ.1) (64 * σ.2))).toReal := ENNReal.toReal_nonneg
  have gap := le_abs_self ((onReal D (sums σ (7.15, 1.22))).toReal - (onIdeal D (sums σ (7.15, 1.22))).toReal)
  have g0 := abs_nonneg ((onReal D (sums σ (7.15, 1.22))).toReal - (onIdeal D (sums σ (7.15, 1.22))).toReal)
  generalize |(onReal D (sums σ (7.15, 1.22))).toReal - (onIdeal D (sums σ (7.15, 1.22))).toReal| = g at *
  have kle : k ≤ 2.15 := (le_mul_of_one_le_right k0 l1).trans both
  nlinarith [mul_le_mul_of_nonneg_left (sub_le_iff_le_add.1 gap) k0, mul_le_mul_of_nonneg_left ideal k0,
    mul_le_mul_of_nonneg_right both i0, mul_le_mul_of_nonneg_right kle g0]

end Glaze.Game.Integer
