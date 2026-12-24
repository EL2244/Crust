import Ml87.Glaze.Game.Statement.Decision
import Ml87.Glaze.Game.Proof.Continuous
import Ml87.Glaze.Game.Statement.UniformReals
import Ml87.Glaze.Common.Tools.GaussPair
-- A copy of `Glaze.Game.Proof.Decision` at the constants of ML-DSA-87.
/-! # The link on advantages, its converse, and a test that wins at the widths of the rows -/
noncomputable section
namespace Glaze.Game.Decision
open Common hiding Vec
open Common.Gauss Common.KeyOnly JointTest Classical Function NormalForm Real ProbabilityTheory
open scoped ENNReal

/-! ## The link -/
theorem close_one {σ : ℝ} (h : 2⁻¹ ≤ σ) : RatioLe (.ofReal (1 + 2⁻¹ ^ 112)) (gauss (64 * σ))
    (mix (gaussianReal 0 (√(σ ^ 2 - 2⁻¹ ^ 10) ^ 2).toNNReal) near) := fun j => by
  have hs : 0 < 64 * σ := by linarith
  refine le_trans ?_ ((rounded_mem h j).1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (add_le_add le_rfl NormalForm.delta_small)) _))
  rw [gauss_apply hs.ne', sub_zero]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (rho_pos ..).le (by positivity) (le_theta_zero hs))
theorem close_all : ENNReal.ofReal (1 + 2⁻¹ ^ 112) ^ (7 * 256) * ENNReal.ofReal (1 + 2⁻¹ ^ 112) ^ (8 * 256) ≤ .ofReal (1 + 2⁻¹ ^ 100) := by
  rw [← pow_add, ← ENNReal.ofReal_pow (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (by positivity) ((add_comm ..).trans_le (add_one_le_exp _)) _).trans ?_)
  rw [← exp_nat_mul]
  exact (exp_bound_div_one_sub_of_interval (by positivity) (by norm_num)).trans (by norm_num)
theorem close {σ : ℝ × ℝ} (h₁ : 2⁻¹ ≤ σ.1) (h₂ : 2⁻¹ ≤ σ.2) {φ : Mat → Pair → ℝ≥0∞} (one : ∀ A x, φ A x ≤ 1) :
    |(mean (Common.unif Mat) fun A => mean (gauss₂ (64 * σ.1) (64 * σ.2)) (φ A)).toReal -
      (mean (Common.unif Mat) fun A => mean (errors σ) (φ A)).toReal| ≤ 2⁻¹ ^ 100 := by
  have r : RatioLe (.ofReal (1 + 2⁻¹ ^ 100)) (gauss₂ (64 * σ.1) (64 * σ.2)) (errors σ) := by
    rw [errors, Common.normal, Common.normal, mix_rounding]
    exact (ratioLe_indep₂ (fun _ => close_one h₁) fun _ => close_one h₂).mono close_all
  rw [mean_comm, mean_comm (Common.unif Mat)]
  exact (abs_mean_sub_le _ _ fun x => mean_le_one _ fun A => one A x).trans ((statDist_le_iff (by positivity)).2 (RatioLe.excess_le_sub (by rwa [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one] at r)))
theorem link : Link := by
  intro σ D h₁ h₂
  have r : |(onReal D _).toReal - (onReal D _).toReal| ≤ _ := close h₁ h₂ fun _ _ => mean_le_one _ fun _ => passes_le _
  have i : |(onIdeal D _).toReal - (onIdeal D _).toReal| ≤ _ :=
    close h₁ h₂ fun _ _ => mean_le_one _ fun _ => mean_le_one _ fun _ => passes_le _
  have grid : gridMlwe σ D = _ := congrArg₂ (· - ·) (real_eq D σ) (ideal_eq D σ)
  rw [grid, continuous_eq D, abs_mul, abs_of_nonneg (a := regular.toReal) ENNReal.toReal_nonneg]
  have g := abs_le.1 (le_refl |(onReal D (errors σ)).toReal - (onIdeal D (errors σ)).toReal|)
  have block := mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (by positivity)).trans regular_ge)
    (abs_nonneg ((onReal D (errors σ)).toReal - (onIdeal D (errors σ)).toReal))
  rw [abs_le] at r i
  rw [show (2⁻¹ : ℝ) ^ 99 = 2 * 2⁻¹ ^ 100 by norm_num, abs_le]
  constructor <;> linarith [r.1, r.2, i.1, i.2, g.1, g.2]
theorem back : Back := by
  intro σ D h₁ h₂
  have r : |(onReal D _).toReal - (onReal D _).toReal| ≤ _ := close h₁ h₂ fun _ _ => mean_le_one _ fun _ => passes_le _
  have i : |(onIdeal D _).toReal - (onIdeal D _).toReal| ≤ _ :=
    close h₁ h₂ fun _ _ => mean_le_one _ fun _ => mean_le_one _ fun _ => passes_le _
  have grid : gridMlwe σ D = _ := congrArg₂ (· - ·) (real_eq D σ) (ideal_eq D σ)
  have one : regular.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact mean_le_one _ fun _ => ind_le_one _)
  rw [grid, continuous_eq D, abs_mul, abs_of_nonneg (a := regular.toReal) ENNReal.toReal_nonneg]
  refine (mul_le_of_le_one_left (abs_nonneg _) one).trans ?_
  have g := abs_le.1 (le_refl |(onReal D (gauss₂ (64 * σ.1) (64 * σ.2))).toReal - (onIdeal D (gauss₂ (64 * σ.1) (64 * σ.2))).toReal|)
  rw [abs_le] at r i
  rw [show (2⁻¹ : ℝ) ^ 99 = 2 * 2⁻¹ ^ 100 by norm_num, abs_le]
  constructor <;> linarith [r.1, r.2, i.1, i.2, g.1, g.2]
theorem backRatio : BackRatio := by
  intro σ D y h₁ h₂ hy
  have r₁ : (onReal D _).toReal ≤ _ * (onReal D _).toReal :=
    carried (by positivity) (covers_errors h₁ h₂).1 fun _ _ => mean_le_one _ fun _ => passes_le _
  have r₂ : (onReal D _).toReal ≤ _ * (onReal D _).toReal :=
    carried (by positivity) (covers_errors h₁ h₂).2 fun _ _ => mean_le_one _ fun _ => passes_le _
  have i₁ : (onIdeal D _).toReal ≤ _ * (onIdeal D _).toReal :=
    carried (by positivity) (covers_errors h₁ h₂).1 fun _ _ => mean_le_one _ fun _ => mean_le_one _ fun _ => passes_le _
  have i₂ : (onIdeal D _).toReal ≤ _ * (onIdeal D _).toReal :=
    carried (by positivity) (covers_errors h₁ h₂).2 fun _ _ => mean_le_one _ fun _ => mean_le_one _ fun _ => passes_le _
  have grid : gridMlwe σ D = _ := congrArg₂ (· - ·) (real_eq D σ) (ideal_eq D σ)
  replace hy := (ideal_eq D σ).ge.trans hy
  have one : regular.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by
    rw [ENNReal.ofReal_one]; exact mean_le_one _ fun _ => ind_le_one _)
  rw [grid, continuous_eq D, abs_mul, abs_of_nonneg (a := regular.toReal) ENNReal.toReal_nonneg]
  refine (mul_le_of_le_one_left (abs_nonneg _) one).trans ?_
  have g := abs_le.1 (le_refl |(onReal D (gauss₂ (64 * σ.1) (64 * σ.2))).toReal - (onIdeal D (gauss₂ (64 * σ.1) (64 * σ.2))).toReal|)
  have i0 : 0 ≤ (onIdeal D (gauss₂ (64 * σ.1) (64 * σ.2))).toReal := ENNReal.toReal_nonneg
  have r0 : 0 ≤ (onReal D (gauss₂ (64 * σ.1) (64 * σ.2))).toReal := ENNReal.toReal_nonneg
  rw [abs_le]
  constructor <;> linarith [g.1, g.2]
theorem blind : Blind := fun σ G => by
  rw [continuous_eq, onReal, onIdeal]
  simp only [mean_const, sub_self, mul_zero]

/-! ## The control -/
theorem passes_pure (p : Prop) : passes (pure p) = ind p := by
  by_cases h : p
  · rw [ind_pos h, eq_true h]; exact PMF.pure_apply_self _
  · rw [ind_neg h, eq_false h]; exact PMF.pure_apply_of_ne _ _ (by simp)
theorem in_range {α β : Type} [Fintype α] [Fintype β] [Nonempty β] (g : α → β) (h : Fintype.card α * 100 ≤ Fintype.card β) :
    mean (Common.unif β) (fun u => ind (∃ x, g x = u)) ≤ 100⁻¹ := by
  refine (mean_ind_mono _ fun u _ ⟨x, h⟩ => (⟨x, Finset.mem_univ x, h.symm⟩ : ∃ x ∈ Finset.univ, u = g x)).trans ((mean_ind_exists_le ..).trans ?_)
  simp only [mean_ind_eq, unif_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← div_eq_mul_inv]
  refine ENNReal.div_le_of_le_mul ?_
  rw [mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  exact_mod_cast h
theorem cards (m n : ℕ) (hm : m + 1 ≤ n) : Fintype.card ((Fin m → Fin 256) × (Fin n → Fin 256)) * 100 ≤ Fintype.card (Fin n → Fq) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, ZMod.card]
  simp only [Fintype.card_fin]
  have a : 256 ^ m * 100 ≤ 256 ^ n :=
    le_trans (Nat.mul_le_mul_left _ (by norm_num : 100 ≤ 256)) (by rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hm)
  calc 256 ^ m * 256 ^ n * 100 = (256 ^ m * 100) * 256 ^ n := by ring
    _ ≤ 256 ^ n * 256 ^ n := Nat.mul_le_mul_right _ a
    _ = (256 * 256) ^ n := (mul_pow ..).symm
    _ ≤ q ^ n := Nat.pow_le_pow_left (by norm_num [q]) _
theorem few (A : Mat) : mean (Common.unif (Common.Vec 8 Fq)) (fun t => ind (∃ s, image A (boxed s) = t)) ≤ 100⁻¹ :=
  in_range (fun s => image A (boxed s)) (cards (7 * 256) (8 * 256) (by norm_num))
theorem ideal_small (p : PMF Pair) : onIdeal short p ≤ 100⁻¹ := by
  simp only [onIdeal, short, passes_pure, mean_const]
  exact (mean_mono _ fun A _ => few A).trans_eq (mean_const ..)
theorem real_big (p : PMF Pair) : 1 ≤ onReal short p + mean p (fun x => ind (8128 < size x.1 ∨ 8128 < size x.2)) := by
  rw [onReal, ← mean_add_const]
  refine le_mean _ fun A _ => ?_
  rw [← mean_add]
  refine le_mean _ fun x _ => ?_
  simp only [short, passes_pure, mean_const]
  by_cases h : 8128 < size x.1 ∨ 8128 < size x.2
  · rw [ind_pos h]; exact le_add_self
  · rw [not_or, not_lt, not_lt] at h
    refine le_add_right (ind_pos ?_).ge
    have b {n} {v : Fin n → ℤ} (hv : size v ≤ 8128) (i) : 0 ≤ v i / 64 + 128 ∧ v i / 64 + 128 < 256 := by
      have := size_le_iff.1 hv i; omega
    refine ⟨(fun i => ⟨(x.1 i / 64 + 128).toNat, by have := b h.1 i; omega⟩, fun i => ⟨(x.2 i / 64 + 128).toNat, by have := b h.2 i; omega⟩), ?_⟩
    refine congrArg (image A) (a₂ := (fun i => x.1 i / 64, fun i => x.2 i / 64)) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · have := b h.1 i; simp only [boxed]; omega
    · have := b h.2 i; simp only [boxed]; omega
theorem tiny {s : ℝ} (h0 : 0 < s) (h : s ≤ 7.3) : exp (-(((8128 : ℕ) : ℝ) + 1) ^ 2 / (2 * (64 * s) ^ 2)) ≤ 1 / 562500 := by
  have e : -(((8128 : ℕ) : ℝ) + 1) ^ 2 / (2 * (64 * s) ^ 2) ≤ -150 := by
    rw [div_le_iff₀ (by positivity)]; push_cast; nlinarith
  have f := pow_div_factorial_le_exp 150 (by norm_num) 3
  refine (exp_le_exp.2 e).trans ?_
  rw [exp_neg, one_div]
  exact inv_anti₀ (by norm_num) (le_trans (by norm_num [Nat.factorial]) f)
theorem won_range (σ : ℝ × ℝ) (a₁ : 2⁻¹ ≤ σ.1) (b₁ : σ.1 ≤ 7.3) (a₂ : 2⁻¹ ≤ σ.2) (b₂ : σ.2 ≤ 7.3) :
    0.9 ≤ |continuousMlwe (narrower σ) rounding (normalForm short)| := by
  have y : (onIdeal short (gauss₂ (64 * σ.1) (64 * σ.2))).toReal ≤ 1 / 100 :=
    ENNReal.toReal_le_of_le_ofReal (by norm_num) ((ideal_small _).trans_eq (by rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp))
  have up := grid_link σ short _ (by linarith) (by linarith) (ideal_eq short σ).le
  have grid : gridMlwe σ short = _ := congrArg₂ (· - ·) (real_eq short σ) (ideal_eq short σ)
  have t₁ := tiny (by linarith) b₁; have t₂ := tiny (by linarith) b₂
  have tail := (size_tail₂ (s1 := 64 * σ.1) (s2 := 64 * σ.2) (by positivity) (by positivity) 8128 8128).trans (add_le_add
    (ENNReal.ofReal_le_ofReal (show _ ≤ (1 / 100 : ℝ) by linarith)) (ENNReal.ofReal_le_ofReal (show _ ≤ (1 / 100 : ℝ) by linarith)))
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] at tail
  have lr : onReal short (gauss₂ (64 * σ.1) (64 * σ.2)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => passes_le _)
  have big := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨lr, ENNReal.ofReal_ne_top⟩)
    ((real_big (gauss₂ (64 * σ.1) (64 * σ.2))).trans (add_le_add le_rfl tail))
  rw [ENNReal.toReal_add lr ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_one] at big
  rw [grid] at up
  have z := abs_nonneg (continuousMlwe (narrower σ) rounding (normalForm short))
  generalize |continuousMlwe (narrower σ) rounding (normalForm short)| = c at *
  have : 0 ≤ (onIdeal short (gauss₂ (64 * σ.1) (64 * σ.2))).toReal := ENNReal.toReal_nonneg
  norm_num at up ⊢
  linarith
theorem won : Won := by
  refine ⟨won_range, fun ρ => ?_⟩
  have : ρ.grid.1 ≤ 7 ∧ ρ.grid.2 ≤ 7 := by unfold Row.grid; split_ifs <;> norm_num
  have a : ((ρ.grid.1 : ℚ) : ℝ) ≤ 7 := by exact_mod_cast this.1
  have b : ((ρ.grid.2 : ℚ) : ℝ) ≤ 7 := by exact_mod_cast this.2
  exact won_range (ρ.grid.1, ρ.grid.2) (grid_wide ρ).1 (by linarith) (grid_wide ρ).2 (by linarith)

end Glaze.Game.Decision
