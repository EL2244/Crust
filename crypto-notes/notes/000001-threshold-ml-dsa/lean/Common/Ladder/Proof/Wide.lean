import Common.Ladder.Proof.Gaussians
import Common.Tools.Renyi
/-! # MLWE with wide Gaussian secrets -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function Real
open scoped ENNReal

section Draw
variable {Q A β : Type} {R : Q → Type} (E : Env Q R) (pre : Prog Q R A) (f : A → β → Prog Q R Prop)
theorem law_draw (χ : PMF β) : E.law (do let a ← pre; f a (← sample χ)) = E.start.bind fun s =>
    (lawWith E.answer pre s).bind fun r => χ.bind fun b => (lawWith E.answer (f r.1 b) r.2).map Prod.fst := by
  simp only [Env.law, lawWith_bind E.answer pre, lawWith_sample_bind, PMF.map_bind]
theorem apply_le_renyi {p p' : PMF β} {a r : ℝ} (ha : 1 < a) (hr : 0 ≤ r) (h : renyi a p p' ≤ .ofReal r) (x : β) :
    (p x).toReal ≤ r ^ (1 / a) * (p' x).toReal ^ (1 - 1 / a) := by
  have t : p x ^ a * p' x ^ (1 - a) ≤ .ofReal r :=
    le_trans (ENNReal.le_tsum (f := fun x => p x ^ a * p' x ^ (1 - a)) x) (renyi_eq_sum a p p' ▸ h)
  have a0 : 0 ≤ a⁻¹ := by positivity
  have a1 : 0 ≤ 1 - a⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ ha.le)
  rcases root_term ha (p x) (p'.apply_ne_top x) with k | k
  · have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg a0 ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg a1 (p'.apply_ne_top x))) (k.trans (mul_le_mul_left (ENNReal.rpow_le_rpow t a0) _))
    rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hr, ← one_div] at this
  · exact absurd (k.2 ▸ t) (by simp)
end Draw

variable {a1 a2 : ℝ} (h1 : 2 ≤ a1) (h2 : 2 ≤ a2) (u : Vec 5 ℝ × Vec 6 ℝ)
theorem conv_restAt : conv Stock.key (restAt a1 a2 u) =
    indep₂ (fun i => conv nine (rest a1 (u.1 i))) fun i => conv nine (rest a2 (u.2 i)) := (coefficients.1 _ _).symm
include h1 h2
theorem statDist_gaussAt :
    statDist (gaussAt a1 a2 u) (conv Stock.key (restAt a1 a2 u)) ≤ 640 * slack a1 + 768 * slack a2 := by
  rw [conv_restAt]
  refine (statDist_indep₂ _ _ _ _).trans ?_
  have a := sum_le_sum (s := univ) fun i _ => (gaussians a1 (u.1 i) h1).2.2.1
  have b := sum_le_sum (s := univ) fun i _ => (gaussians a2 (u.2 i) h2).2.2.1
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at a b
  push_cast at a b
  linarith
theorem ratioLe_gaussAt : RatioLe (.ofReal (exp (1280 * slack a1 + 1536 * slack a2))) (gaussAt a1 a2 u)
    (conv Stock.key (restAt a1 a2 u)) := fun x => by
  rw [conv_restAt]
  refine (ratioLe_indep₂ (fun i => (gaussians a1 (u.1 i) h1).1) (fun i => (gaussians a2 (u.2 i) h2).1) x).trans ?_
  refine mul_le_mul_left ?_ _
  have e : ∀ (s : ℝ) (n : ℕ), ENNReal.ofReal (1 + s) ^ n ≤ .ofReal (exp (n * s)) := fun s n => by
    rw [exp_nat_mul, ENNReal.ofReal_pow (exp_pos _).le]
    exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (by linarith [add_one_le_exp s])) n
  rw [exp_add, ENNReal.ofReal_mul (exp_pos _).le]
  exact mul_le_mul' (by simpa using e (slack a1) 1280) (by simpa using e (slack a2) 1536)
theorem renyi_gaussAt {α : ℝ} (hα : 1 < α) : renyi α (gaussAt a1 a2 u) (conv Stock.key (restAt a1 a2 u)) ≤
    .ofReal (exp (α ^ 2 * (640 * slack a1 ^ 2 + 768 * slack a2 ^ 2))) := by
  rw [conv_restAt]
  refine (renyi_indep₂ hα (fun i => (gaussians a1 (u.1 i) h1).2.2.2.1 α hα)
    fun i => (gaussians a2 (u.2 i) h2).2.2.2.1 α hα).trans_eq ?_
  rw [← ENNReal.ofReal_pow (exp_pos _).le, ← ENNReal.ofReal_pow (exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
    ← exp_nat_mul, ← exp_nat_mul, ← exp_add]
  congr 2; push_cast; ring
omit h1 h2
theorem wideGaussian : WideGaussian := fun W a1 a2 u D h1 h2 => by
  have e : W.mlwe65 (widenM (restAt a1 a2 u) D) + onUniform W D = onReal W (conv Stock.key (restAt a1 a2 u)) D := by
    rw [World.mlwe65, ← mlwe_conv]; exact sub_add_cancel _ _
  have m : W.mlwe (gaussAt a1 a2 u) D = onReal W (gaussAt a1 a2 u) D - onUniform W D := rfl
  have o : ∀ χ, onReal W χ D = (W.env.law (do let a ← W.matrix; (fun a s => D a (image a.2 s)) a (← sample χ)) True).toReal :=
    fun _ => rfl
  refine ⟨?_, ?_, fun α hα => ?_⟩
  · rw [m, sub_sub, add_comm (onUniform W D), e, o, o]
    refine (abs_apply_sub_le _ _ _).trans ?_
    rw [law_draw, law_draw]
    exact statDist_bind_right _ fun _ _ => statDist_bind_right _ fun _ _ =>
      (statDist_bind_left _ _ _).trans (statDist_gaussAt h1 h2 u)
  · rw [e, o, o]
    refine RatioLe.apply_toReal_le (exp_pos _).le ?_ _
    rw [law_draw, law_draw]
    exact .bind_right _ fun _ _ => .bind_right _ fun _ _ => (ratioLe_gaussAt h1 h2 u).bind_left _
  · rw [e, o, o]
    have x : exp (α * (640 * slack a1 ^ 2 + 768 * slack a2 ^ 2)) =
        exp (α ^ 2 * (640 * slack a1 ^ 2 + 768 * slack a2 ^ 2)) ^ (1 / α) := by
      rw [← exp_mul]; congr 1; field_simp
    rw [x]
    refine apply_le_renyi hα (exp_pos _).le ?_ _
    rw [law_draw, law_draw]
    exact renyi_bind_right hα _ fun _ _ => renyi_bind_right hα _ fun _ _ =>
      (renyi_bind_left hα _ _ _).trans (renyi_gaussAt h1 h2 u hα)

theorem anyWidth : AnyWidth := fun W p1 p2 D k1 k2 h1 h2 => by
  intro e
  have he : e = onReal W (indep₂ (fun i => conv nine (quotient 4 (p1 i))) fun i => conv nine (quotient 4 (p2 i))) D := by
    simp only [e]; rw [← coefficients.2.1]; exact sub_add_cancel _ _
  have o : ∀ χ, onReal W χ D = (W.env.law (do let a ← W.matrix; (fun a s => D a (image a.2 s)) a (← sample χ)) True).toReal :=
    fun _ => rfl
  have sp : ∀ p, Splits p → (∀ x, p x = 9 * classMass 9 p x * conv nine (quotient 4 p) x) ∧ ∀ α : ℝ, 1 < α →
      renyi α p (conv nine (quotient 4 p)) = (∑ r : Fin 9, (9 * classMass 9 p r.val) ^ α) / 9 := fun p hp =>
    have := deconvolution.1 4 p hp.2 (.inl hp.1); ⟨this.1, this.2.2.2⟩
  have k0 : 0 ≤ (∏ i, k1 i) * ∏ i, k2 i :=
    mul_nonneg (prod_nonneg fun i _ => (h1 i).2) (prod_nonneg fun i _ => (h2 i).2)
  have ke : ENNReal.ofReal ((∏ i, k1 i) * ∏ i, k2 i) = (∏ i, .ofReal (k1 i)) * ∏ i, .ofReal (k2 i) := by
    rw [ENNReal.ofReal_mul (prod_nonneg fun i _ => (h1 i).2), ENNReal.ofReal_prod_of_nonneg fun i _ => (h1 i).2,
      ENNReal.ofReal_prod_of_nonneg fun i _ => (h2 i).2]
  rw [he, o, o]
  refine ⟨fun b1 b2 => RatioLe.apply_toReal_le k0 ?_ _, fun α hα b1 b2 => apply_le_renyi hα k0 ?_ _⟩
  · rw [law_draw, law_draw, ke]
    refine .bind_right _ fun _ _ => .bind_right _ fun _ _ => RatioLe.bind_left ?_ _
    refine RatioLe.bind (ratioLe_each _ _ _ _ fun i x => ?_) fun _ _ => RatioLe.map (ratioLe_each _ _ _ _ fun i x => ?_) _
    · exact ((sp _ (h1 i).1).1 x).trans_le (mul_le_mul_left (b1 i x) _)
    · exact ((sp _ (h2 i).1).1 x).trans_le (mul_le_mul_left (b2 i x) _)
  · rw [law_draw, law_draw, ke]
    refine renyi_bind_right hα _ fun _ _ => renyi_bind_right hα _ fun _ _ => (renyi_bind_left hα _ _ _).trans ?_
    refine (renyi_bind_le_mul hα _ _ fun _ _ => (renyi_map hα ..).trans ((renyi_each hα _ _ _).trans
      (prod_le_prod' fun i _ => ((sp _ (h2 i).1).2 α hα).trans_le (b2 i)))).trans (mul_le_mul_left ?_ _)
    exact (renyi_each hα _ _ _).trans (prod_le_prod' fun i _ => ((sp _ (h1 i).1).2 α hα).trans_le (b1 i))

/-! ## Numbers -/
theorem slack_le_mul {a : ℝ} (ha : 6 ≤ a) : slack a ≤ 2.01 * exp (-2 * π ^ 2 * a ^ 2 / 81) := by
  have hp := Gauss.pi_sq_gt
  have ha2 : 36 ≤ a ^ 2 := by nlinarith
  have r : exp (-2 * π ^ 2 * a ^ 2 / 81) ≤ 1 / 9 :=
    calc _ ≤ exp (-8) := exp_le_exp.2 (by rw [div_le_iff₀ (by norm_num)]; nlinarith)
      _ ≤ _ := by rw [exp_neg, one_div]; exact inv_anti₀ (by norm_num) (by linarith [add_one_le_exp 8])
  have r0 := exp_pos (-2 * π ^ 2 * a ^ 2 / 81)
  unfold slack
  generalize exp (-2 * π ^ 2 * a ^ 2 / 81) = x at *
  have : x ^ 3 ≤ (1 / 9) ^ 3 := pow_le_pow_left₀ r0.le r 3
  have : x ^ 4 = x ^ 3 * x := by ring
  nlinarith
theorem slack_le (a : ℝ) (k : ℕ) (b c : ℝ) (ha : 6 ≤ a) (hb : 0 < b) (hc : 0 < c)
    (h : (k : ℝ) * 0.6931471808 ≤ 2 * 9.8696 * a ^ 2 / 81 - c)
    (hk : 2.01 ≤ b * (1 + c + c ^ 2 / 2 + c ^ 3 / 6 + c ^ 4 / 24)) : slack a ≤ b * (1 / 2 ^ k) := by
  have hp := Gauss.pi_sq_gt
  have l := log_two_lt_d9
  have e1 : 2.01 ≤ b * exp c := hk.trans (mul_le_mul_of_nonneg_left (by
    have := sum_le_exp_of_nonneg hc.le 5
    simp only [sum_range_succ, sum_range_zero, Nat.factorial] at this
    norm_num at this ⊢; linarith) hb.le)
  have e2 : (1 : ℝ) / 2 ^ k = exp (-(k * log 2)) := by rw [exp_neg, exp_nat_mul, exp_log two_pos, one_div]
  rw [e2]
  calc _ ≤ 2.01 * exp (-2 * π ^ 2 * a ^ 2 / 81) := slack_le_mul ha
    _ ≤ b * exp c * exp (-2 * π ^ 2 * a ^ 2 / 81) := by gcongr
    _ ≤ _ := by
      rw [mul_assoc, ← exp_add]; refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hb.le
      have : (k : ℝ) * log 2 ≤ k * 0.6931471808 := by gcongr
      nlinarith [sq_nonneg a]
theorem exp_pow_le_two {x : ℝ} {n : ℕ} (h : n * x ≤ 0.69) : exp x ^ n ≤ 2 := by
  rw [← exp_nat_mul]
  calc exp (n * x) ≤ exp (log 2) := exp_le_exp.2 (by linarith [log_two_gt_d9])
    _ = 2 := exp_log two_pos
theorem sizes : Sizes := by
  have s6 := slack_le 6 11 0.9 0.81 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s10 := slack_le 10 34 1 0.701 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s13 := slack_le 13 58 1 0.701 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s17 := slack_le 17 100 1 0.701 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s21 := slack_le 21 154 1 0.701 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [one_mul] at s10 s13 s17 s21
  have q10 : slack 10 ^ 2 ≤ (1 / 2 ^ 34) ^ 2 := pow_le_pow_left₀ (slack_pos _).le s10 2
  refine ⟨s10, s13, s17, s21, ?_, ?_, exp_pow_le_two ?_, exp_pow_le_two ?_⟩
  · norm_num at s21 ⊢; linarith
  · rw [← pow_one (exp _)]; refine exp_pow_le_two ?_; norm_num at s6 ⊢; linarith
  · norm_num at s13 ⊢; linarith
  · norm_num at q10 ⊢; linarith
end Common.Ladder
