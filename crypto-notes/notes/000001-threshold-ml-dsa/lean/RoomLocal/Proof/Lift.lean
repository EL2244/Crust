import RoomLocal.Proof.LiftLevel
import RoomLocal.Proof.LiftMix
import RoomLocal.Proof.LiftSplit
import Common.Ladder.Proof.Wide
/-! # The lift modulo 9, in four steps -/
noncomputable section
namespace RoomLocal.Proof
open Classical Common Common.Ladder Finset Real
open scoped ENNReal
variable {W : World} (G : Game W)

/-- What is handed to the last part of the game, given the matrix, the known values and `K`. -/
abbrev Hand := Rho × Mat → G.Known → Pair → PMF (Pair × Vec 6 Fq)
/-- The game with the fraction and `t` drawn from `X`. -/
def form (X : Hand G) : W.Prog Prop := do
  let a ← W.matrix; let y ← sample G.known; let r ← G.first a y; let u ← sample (X a y r.2); G.last r.1 u.1 u.2
theorem law_form (X : Hand G) : W.env.law (form G X) = W.env.start.bind fun s => (lawWith W.env.answer W.matrix s).bind fun a =>
    G.known.bind fun y => (lawWith W.env.answer (G.first a.1 y) a.2).bind fun r => (X a.1 y r.1.2).bind fun u =>
      (lawWith W.env.answer (G.last r.1.1 u.1 u.2) r.2).map Prod.fst := by
  simp only [Env.law, form, lawWith_bind _ W.matrix, lawWith_bind _ (G.first _ _), lawWith_sample_bind, PMF.map_bind]
variable (ϱ : ℝ × ℝ) (m : G.Known → Vec 5 ℝ × Vec 6 ℝ)
/-- The fraction from a grid Gaussian, and `t` from a distribution that reads the centres of the integer part. -/
def after (T : Mat → Vec 5 ℝ × Vec 6 ℝ → PMF (Vec 6 Fq)) : Hand G := fun a y K =>
  (gaussAt (2 ^ 10 * ϱ.1) (2 ^ 10 * ϱ.2) (m y)).bind fun s => (T a.2 (centres (m y) K (fraction (s + K)))).map (fraction (s + K), ·)
def levels₂ (c : Vec 5 ℝ × Vec 6 ℝ) : PMF Pair := indep₂ (fun j => quantile ϱ.1 (c.1 j)) fun j => quantile ϱ.2 (c.2 j)
theorem real_form : G.real = W.Pr (form G fun a y K =>
    (indep₂ (G.hidden y).1 (G.hidden y).2).map fun s => (fraction (s + K), Common.image a.2 (whole (s + K)))) :=
  Same.pr (.right _ fun a => .right _ fun y => (Same.sample_comm _ (G.first a y) fun s r =>
    G.last r.1 (fraction (s + r.2)) (Common.image a.2 (whole (s + r.2)))).trans (.right _ fun r =>
      (Same.sample_map _ (fun s => (fraction (s + r.2), Common.image a.2 (whole (s + r.2)))) fun u => G.last r.1 u.1 u.2).symm)) _
/-- A run of the reduction on samples from `b`. -/
theorem reduction_form (b : Mat → PMF (Vec 6 Fq)) : W.Pr (do let a ← W.matrix; G.reduction ϱ m a (← sample (b a.2))) =
    W.Pr (form G (after G ϱ m fun A c => (b A).bind fun t => (levels₂ ϱ c).map fun ν => t + Common.image A ν)) := by
  refine Same.pr (.right _ fun a => (Same.sample_comm _ (G.start ϱ m a) fun t r => sample (levels₂ ϱ r.2.2) >>= fun ν =>
    G.last r.1 r.2.1 (t + Common.image a.2 ν)).trans fun σ h s => ?_) _
  simp only [Game.start, after, bind_assoc, pure_bind, lawWith_bind _ (G.first _ _), lawWith_sample_bind, PMF.bind_bind, PMF.bind_map,
    PMF.map_bind, PMF.map_comp, Function.comp_def]
  rfl
theorem solver_form : onUniform W (G.solver ϱ m) = W.Pr (form G (after G ϱ m fun _ _ => unif _)) := by
  refine Same.pr (.right _ fun a => (Same.sample_comm _ (G.start ϱ m a) fun t r => G.last r.1 r.2.1 t).trans fun σ h s => ?_) _
  simp only [Game.start, after, bind_assoc, pure_bind, lawWith_bind _ (G.first _ _), lawWith_sample_bind, PMF.bind_bind, PMF.bind_map,
    PMF.map_bind, PMF.map_comp, Function.comp_def]
theorem right_side : W.mlwe65 (G.reduction ϱ m) + onUniform W (G.solver ϱ m) =
    W.Pr (form G (after G ϱ m fun A c => (conv Stock.key (levels₂ ϱ c)).map (Common.image A))) := by
  have r := reduction_form G ϱ m fun A => Stock.key.map (Common.image A)
  have u := reduction_form G ϱ m fun _ => unif _
  have e (A : Mat) (c) : ((unif _).bind fun t => (levels₂ ϱ c).map fun ν => t + Common.image A ν) = unif (Vec 6 Fq) := by
    refine (PMF.bind_comm _ _ fun t ν => PMF.pure (t + Common.image A ν)).trans ?_
    refine (congrArg _ (funext fun ν => unif_add_right (Common.image A ν))).trans (PMF.bind_const ..)
  simp only [e] at u
  simp only [PMF.bind_map, Function.comp_def, ← image_add'] at r
  simp only [conv_eq, PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [← r, solver_form, ← u]
  have z (χ : PMF Pair) (D : W.Distinguisher (Vec 6 Fq)) : W.Pr (do let a ← W.matrix; D a (Common.image a.2 (← sample χ))) =
      W.Pr (do let a ← W.matrix; D a (← sample (χ.map (Common.image a.2)))) :=
    Same.pr (.right _ fun a σ h s => by simp only [lawWith_sample_bind, PMF.bind_map, Function.comp_def]) _
  rw [← z]; exact sub_add_cancel _ _
theorem lift : Lift := by
  intro W G ϱ m lam ρ β h0 h1 h2 h3 h4 hβ near
  have p1 := h0.trans_le h1; have p2 := h0.trans_le h2
  set g := form G (after G ϱ m fun A c => (gaussAt ϱ.1 ϱ.2 c).map (Common.image A))
  set w := form G (after G ϱ m fun A c => (conv Stock.key (restAt ϱ.1 ϱ.2 c)).map (Common.image A))
  have one : ENNReal.ofReal G.real ≤ .ofReal (exp (2816 * lam)) * W.env.law g True := by
    rw [real_form, World.Pr, Env.Pr, ENNReal.ofReal_toReal (law_ne_top _ _), law_form, law_form]
    refine RatioLe.bind_right _ (fun _ _ => .bind_right _ fun a _ => .bind_right _ fun y _ => .bind_right _ fun r _ => .bind_left ?_ _) True
    have := split_pair p1 p2 (m y) r.1.2 fun φ z => PMF.pure (φ, Common.image a.1.2 z)
    simp only [after, PMF.map_comp]
    refine (((ratioLe_indep₂ (near y).1 (near y).2).map _).mono (le_of_eq ?_)).trans (.of_eq this le_rfl) |>.mono (mul_one _).le
    rw [← pow_add, ← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul]; norm_num
  have top : (⨆ c, moment ρ c β) ≤ 9 ^ β := iSup_le fun c => ENNReal.div_le_of_le_mul ((sum_le_card_nsmul _ _ (9 ^ β) fun r _ =>
    ENNReal.rpow_le_rpow (mul_le_of_le_one_right' (classMass_le_one 9 _ _)) (by linarith)).trans_eq (by simp [mul_comm]))
  have cls {a : ℝ} (h : ρ ≤ a) (c : ℝ) : renyi β (gauss a c) (conv nine (rest a c)) ≤ ⨆ c, moment ρ c β := by
    have a0 := (h0.trans_le h).ne'
    exact ((deconvolution.1 4 _ ((deconvolution.2 a c a0).2 _) (.inl (deconvolution.2 a c a0).1)).2.2.2 β hβ).trans_le (moment_le h0 h hβ c)
  have ren : renyi β (W.env.law g) (W.env.law w) ≤ K ρ β := by
    rw [law_form, law_form]
    refine renyi_bind_right hβ _ fun _ _ => renyi_bind_right hβ _ fun a _ => renyi_bind_right hβ _ fun y _ => renyi_bind_right hβ _ fun r _ =>
      (renyi_bind_left hβ ..).trans (renyi_bind_right hβ _ fun s _ => (renyi_map hβ ..).trans ((renyi_map hβ ..).trans ?_))
    rw [conv_restAt]
    exact (renyi_indep₂ hβ (fun _ => cls h1 _) fun _ => cls h2 _).trans_eq (pow_add ..).symm
  have fin : K ρ β ≠ ⊤ := ENNReal.pow_ne_top (ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)) top)
  have two := event_le_renyi hβ (ne_top_of_le_ne_top fin ren) {True}
  have three : W.Pr w ≤ W.mlwe65 (G.reduction ϱ m) + 1 / 2 ^ 376 + onUniform W (G.solver ϱ m) := by
    rw [add_right_comm, right_side, ← sub_le_iff_le_add']
    refine (le_abs_self _).trans ((abs_apply_sub_le _ _ True).trans ?_)
    rw [law_form, law_form]
    refine statDist_bind_right _ fun _ _ => statDist_bind_right _ fun a _ => statDist_bind_right _ fun y _ => statDist_bind_right _ fun r _ =>
      (statDist_bind_left ..).trans (statDist_bind_right _ fun s _ => (statDist_map ..).trans ((statDist_map ..).trans
        ((statDist_conv ..).trans ?_)))
    have d {a : ℝ} (a0 : 0 < a) (a1 : a ≤ 100) (c : ℝ) : statDist (rest a c) (quantile a c) ≤ 4806 / 2 ^ 400 := by
      simpa using statDist_le_toReal (ENNReal.div_ne_top (by simp) (by simp)) (rest_near c a0 a1)
    rw [statDist_self, zero_add]
    refine (statDist_indep₂ ..).trans ((add_le_add (sum_le_card_nsmul _ _ _ fun j _ => d p1 h3 _)
      (sum_le_card_nsmul _ _ _ fun j _ => d p2 h4 _)).trans ?_)
    rw [show 400 = 24 + 376 from rfl, pow_add]
    simp only [card_univ, Fintype.card_fin, nsmul_eq_mul]
    generalize (2 : ℝ) ^ 376 = x, (by positivity : (0 : ℝ) < 2 ^ 376) = x0
    field_simp; norm_num
  have b : 0 ≤ 1 - 1 / β := sub_nonneg.2 ((div_le_one (by linarith)).2 hβ.le)
  simp only [PMF.toOuterMeasure_apply_singleton] at two
  refine one.trans ((mul_le_mul_right (two.trans ?_) _).trans_eq (mul_assoc ..).symm)
  rw [one_div β] at b ⊢
  refine mul_le_mul' (ENNReal.rpow_le_rpow ren (by positivity)) (ENNReal.rpow_le_rpow ?_ b)
  exact (ENNReal.ofReal_toReal (law_ne_top _ _)).symm.trans_le (ENNReal.ofReal_le_ofReal three)
end RoomLocal.Proof
