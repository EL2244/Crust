import Pingo.Ramp.Proof.Same
import Common.Tools.GaussConv
import Common.Tools.Calls
/-! The hidden part of a ramp key is an MLWE secret, in any game. -/
noncomputable section
namespace Pingo.Ramp.Proof
open Classical MeasureTheory Common Common.Gauss JointTest Coin Game.Ramp
open Finset hiding image
open Function (Bijective)
open Glaze.Game (noisy cancelling)
open scoped ENNReal

theorem cancels {M : Square × Mat} (h : Bijective M.1.app) : M.2 = lower M.1 (cancelling M) := by
  obtain ⟨B, e⟩ := (lower_bijective h).2 M.2
  have : ∃ A : Mat, ∀ v, A.app (Glaze.Game.Square.app M.1 v) = -M.2.app v := ⟨B, fun v => e ▸ app_lower M.1 B v⟩
  exact app_injective fun x => neg_injective ((epsilon_spec this x).symm.trans (app_lower ..))
theorem normalForm_eq {M : Square × Mat} (h : Bijective M.1.app) (D f b) :
    normalForm D M f b = D (cancelling M) f (b.2 + (cancelling M).app b.1) :=
  by rw [← normalForm_lower h D (cancelling M) f b, ← cancels h]
theorem normalForm' : NormalForm :=
  ⟨fun M h => ⟨existsUnique_of_exists_of_unique ⟨_, fun x => (app_lower ..).trans (congrArg (-Mat.app · x) (cancels h).symm)⟩
      fun _ _ e e' => unique h fun x => (e x).trans (e' x).symm, normalForm_eq h⟩,
    by rw [← mean_ind]; exact ⟨regular_ge.1.trans_eq' (by norm_num), fun a D => ⟨mlweC_eq a, le_flat⟩⟩⟩

variable {ρ : Row} {K : Pingo.Ramp} {a : ℝ × ℝ} {U : Finset (Fin ρ.N)} {Q α β : Type} {R : Q → Type} {E : Env Q R}
theorem calls_seq {o : Q → Bool} {p : Common.Prog Q R α} {f : α → Common.Prog Q R β} {n m : ℕ} (h : Law.Calls o p n)
    (hf : ∀ a, Law.Calls o (f a) m) : Law.Calls o (p >>= f) (n + m) := by
  induction p generalizing n with
  | ret a => exact Law.calls_mono (hf a) (Nat.le_add_left ..)
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1.trans (Nat.le_add_right ..), fun r => Nat.sub_add_comm h.1 ▸ ih r (h.2 r)⟩

variable (E) (G : Reader K ρ Q R)
/-- The chance of acceptance from the state `s` on. -/
def val (p : Common.Prog Q R Prop) (s : E.σ) : ℝ≥0∞ := mean (lawWith E.answer p s) fun r => ind r.1
theorem val_le (p s) : val E p s ≤ 1 := mean_ind_le_one _ _
theorem val_sample (l : PMF α) (f s) : val E (sample l >>= f) s = mean l fun a => val E (f a) s := mean_lawWith_sample_seq ..
/-- The result and the state after the first code. -/
def first (A : Mat) : PMF (G.X × E.σ) := E.start.bind (lawWith E.answer (G.before A))
theorem law_first (A : Mat) (f : G.X → Common.Prog Q R Prop) :
    E.law (G.before A >>= f) True = mean (first E G A) fun r => val E (f r.1) r.2 := by
  rw [Env.law_true, first, mean_bind]
  exact congrArg _ (funext fun s => mean_lawWith_seq ..)
theorem law_sample (l : PMF α) (f : α → Common.Prog Q R Prop) : E.law (sample l >>= f) True = mean l fun a => E.law (f a) True := by
  rw [Env.law_sample_seq]; exact PMF.bind_apply ..
/-- A mean over the first code, the draws and the added Gaussian. -/
def along (U : Finset (Fin ρ.N)) (a : ℝ × ℝ) (A : Mat) (F : G.X × E.σ → K.Draw ρ → Pair → ℝ≥0∞) : ℝ≥0∞ :=
  mean (first E G A) fun r => mean (K.draw ρ) fun d =>
    mean (around (√(K.room ρ a).1, √(K.room ρ a).2) (centre U (opened U d))) (F r (opened U d))
/-- The last code on the sum `z` and the vector `t`. -/
def last (A : Mat) (t : Vec 6 Fq) (r : G.X × E.σ) (o : K.Draw ρ) (z : Pair) : ℝ≥0∞ :=
  val E (G.after r.1 o (frac (z + G.shift r.1 o)) (t + image A (int (z + G.shift r.1 o)))) r.2
/-- The reduction in normal form. -/
def plain (U : Finset (Fin ρ.N)) (a : ℝ × ℝ) (A : Mat) (f : RealPair) (t : Vec 6 Fq) : ℝ≥0∞ :=
  along E G U a A fun r o j => mean (around (2, 2) ((1024 : ℝ) • f + 0)) fun k => last E G A t r o (k + j)
theorem last_add (A t r o z n) : last E G A t r o (z + (1024 : ℤ) • n) = last E G A (t + image A n) r o z := by
  simp only [last, add_right_comm _ ((1024 : ℤ) • n), Game.Ramp.frac_add, int_add, Ladder.image_add, add_assoc t]
theorem two : ((2, 2) : ℝ × ℝ).1 ≠ 0 := two_ne_zero
theorem plain_add (A) (f : RealPair) (t) (n : Pair) : plain E G U a A (f + real n) t = plain E G U a A f (t + image A n) := by
  have : (1024 : ℝ) • (f + real n) + 0 = (1024 : ℝ) • f + 0 + real ((1024 : ℤ) • n) := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [real]
  simp only [plain, this, mean_around_add two two, add_right_comm _ ((1024 : ℤ) • n), last_add]
theorem along_comm {γ : Type} (p : PMF γ) (A) (F : γ → G.X × E.σ → K.Draw ρ → Pair → ℝ≥0∞) :
    (mean p fun x => along E G U a A (F x)) = along E G U a A fun r o j => mean p fun x => F x r o j := by
  simp only [along, mean_comm p]
theorem measurable_along {X : Type} [MeasurableSpace X] (A) {F : X → G.X × E.σ → K.Draw ρ → Pair → ℝ≥0∞}
    (m : ∀ r o j, Measurable (F · r o j)) : Measurable fun x => along E G U a A (F x) :=
  measurable_mean _ fun r => measurable_mean _ fun _ => measurable_mean _ (m r _)
theorem lintegral_along (μ : Measure RealPair) {F : RealPair → Mat → G.X × E.σ → K.Draw ρ → Pair → ℝ≥0∞}
    (m : ∀ A r o j, Measurable (F · A r o j)) : ∫⁻ e, (mean (unif Mat) fun A => along E G U a A (F e A)) ∂μ =
      mean (unif Mat) fun A => along E G U a A fun r o j => ∫⁻ e, F e A r o j ∂μ :=
  (lintegral_mean_comm _ μ fun A => measurable_along E G A (m A)).trans (congrArg _ (funext fun A =>
    (lintegral_mean_comm _ μ fun r => measurable_mean _ fun _ => measurable_mean _ (m A r _)).trans (congrArg _ (funext fun r =>
      (lintegral_mean_comm _ μ fun _ => measurable_mean _ (m A r _)).trans (congrArg _ (funext fun _ =>
        lintegral_mean_comm _ μ (m A r _)))))))
/-- The integers by which the joined reals pass the differences. -/
def lifted {m : ℕ} (c : Common.Vec m Fq) (f : Common.Vec m ℝ) : Common.Vec m ℤ := fun i => (c i).val - q * ⌊((c i).val + f i) / q⌋
theorem noisy_eq {m : ℕ} (c : Common.Vec m Fq) (f : Common.Vec m ℝ) : noisy c f = f + fun i => (lifted c f i : ℝ) := funext fun i => by
  rw [noisy, Int.fract, mul_sub (q : ℝ), mul_div_cancel₀ _ (NeZero.ne _), Pi.add_apply, lifted, Int.cast_sub, Int.cast_mul,
    Int.cast_natCast, Int.cast_natCast]
  ring
theorem modq_lifted {m : ℕ} (c : Common.Vec m Fq) (f : Common.Vec m ℝ) : modq (lifted c f) = c := funext fun i => by
  simp only [modq, lifted, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, sub_zero, ZMod.natCast_zmod_val]
theorem law_reduce {M : Square × Mat} (h : Bijective M.1.app) (k : Pair) : E.law (G.reduce U a M k) True =
    along E G U a (cancelling M) fun r o j => last E G (cancelling M) 0 r o (k + j) := by
  simp only [last, zero_add]
  rw [Reader.reduce, if_pos (show Regular M.1 from h.1)]
  exact (law_first E G _ _).trans (congrArg _ (funext fun r => (val_sample ..).trans (congrArg _ (funext fun d => val_sample ..))))
theorem law_rounding {M : Square × Mat} (h : Bijective M.1.app) (y : RealPair) :
    (mean (rounding y) fun k => E.law (G.reduce U a M k) True) = plain E G U a (cancelling M) y 0 := by
  rw [funext (law_reduce E G h), plain, add_zero]
  exact along_comm E G _ _ fun k r o j => last E G (cancelling M) 0 r o (k + j)
theorem reading_apply (read : RealPair → PMF α) (D M f b) : reading E read D M f b =
    mean (read (noisy b.1 f.1, noisy b.2 f.2)) fun v => E.law (D M v) True := (E.ofReal_pr _).trans (law_sample ..)
theorem reading_eq : reading E rounding (G.reduce U a) = normalForm (plain E G U a) := by
  funext M f b
  rw [reading_apply]
  by_cases h : Bijective M.1.app
  · have e1 : (noisy b.1 f.1, noisy b.2 f.2) = f + real (lifted b.1 f.1, lifted b.2 f.2) := by rw [noisy_eq, noisy_eq]; rfl
    have e2 : b.2 + (cancelling M).app b.1 = 0 + image (cancelling M) (lifted b.1 f.1, lifted b.2 f.2) := by
      rw [zero_add, add_comm, image, modq_lifted, modq_lifted]
    rw [normalForm_eq h, law_rounding E G h, e1, e2, plain_add]
  · rw [normalForm, dif_neg fun c => h c.1]
    refine (mean_congr _ fun k _ => ?_).trans (mean_const _ 0)
    rw [Reader.reduce, if_neg fun c : Regular M.1 => h (Finite.injective_iff_bijective.1 c), Env.law_pure]
    exact PMF.pure_apply_of_ne _ _ (by simp)

/-- A Gaussian of the whole variance is covered by a rounded normal draw plus a Gaussian of the variance that is left. -/
theorem two_steps {ϱ : ℝ × ℝ} (a1 : 1 ≤ a.1) (a2 : 1 ≤ a.2) (r1 : 18 ≤ ϱ.1 - (1024 * a.1) ^ 2 - 4) (r2 : 18 ≤ ϱ.2 - (1024 * a.2) ^ 2 - 4)
    (c : RealPair) (Ψ : Pair → ℝ≥0∞) : mean (around (√ϱ.1, √ϱ.2) c) Ψ ≤ .ofReal (Real.exp (2⁻¹ ^ 100 * 0.9)) *
      mean (around (√(ϱ.1 - (1024 * a.1) ^ 2 - 4), √(ϱ.2 - (1024 * a.2) ^ 2 - 4)) c) fun j =>
        ∫⁻ e : RealPair, mean (around (2, 2) ((1024 : ℝ) • e + 0)) (fun k => Ψ (k + j)) ∂(normal 5 a.1).prod (normal 6 a.2) := by
  have one {x y : ℝ} (hx : 1 ≤ x) (hy : 18 ≤ y - (1024 * x) ^ 2 - 4) (u : ℝ) : RatioLe (.ofReal ((1 + delta 3) / (1 - delta 3)))
      (gauss √y u) (conv (gauss √(y - (1024 * x) ^ 2 - 4) u) (gauss √((1024 * x) ^ 2 + 4) 0)) := by
    have s : 18 ≤ (1024 * x) ^ 2 + 4 := by nlinarith
    generalize (1024 * x) ^ 2 = w at *
    have := (conv_gauss (c := √y) (α := 3) (Real.sqrt_pos.2 (show 0 < y - w - 4 by linarith)) (Real.sqrt_pos.2 (show 0 < w + 4 by linarith))
      (Real.sqrt_pos.2 (by linarith)) (by rw [Real.sq_sqrt, Real.sq_sqrt, Real.sq_sqrt] <;> linarith) (by norm_num) ?_ u 0).2
    · rwa [add_zero] at this
    rw [← Real.sqrt_mul (by linarith), show (3 : ℝ) = √9 from (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).2 (by norm_num) |>.symm,
      ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have three {x : ℝ} (hx : 1 ≤ x) : 3 ≤ √((1024 * x) ^ 2 + 4) := Real.le_sqrt_of_sq_le (by nlinarith)
  have sum (x : ℝ) : √((1024 * x) ^ 2 + 4) ^ 2 = (1024 * x) ^ 2 + 2 ^ 2 := (Real.sq_sqrt (by positivity)).trans (by norm_num)
  have band {α : ℝ} (h : 1 ≤ α) : ENNReal.ofReal ((1 + delta α) / (1 - delta α)) ^ 2816 = .ofReal (Real.exp (logBand α 2816)) := by
    rw [← ENNReal.ofReal_pow (div_nonneg (one_add_delta_pos _).le (Gauss.one_sub_delta_pos h).le), div_pow, ← exp_logBand h]
  have k : ENNReal.ofReal ((1 + delta 3) / (1 - delta 3)) ^ 2816 * .ofReal ((1 + delta 2) / (1 - delta 2)) ^ 2816 ≤
      .ofReal (Real.exp (2⁻¹ ^ 100 * 0.9)) := by
    rw [band (by norm_num), band (by norm_num), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have b3 : (2 : ℝ) ^ (-242.8 : ℝ) ≤ 2⁻¹ ^ 200 := by
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have b2 : (2 : ℝ) ^ (-100.4 : ℝ) ≤ 2⁻¹ ^ 100 * 0.8 := by
      rw [show (-100.4 : ℝ) = -(100 : ℕ) + -0.4 by norm_num, Real.rpow_add two_pos, Real.rpow_neg two_pos.le, Real.rpow_natCast, inv_pow]
      refine mul_le_mul_of_nonneg_left (le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num) ?_) (by positivity)
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; norm_num
    have := logBand_three_le.trans b3; have := logBand_two_le.trans b2
    norm_num at *; linarith
  have c1 := (ratioLe_indep₂ (fun i => one a1 r1 (c.1 i)) fun i => one a2 r2 (c.2 i)).mean_le Ψ
  rw [Ladder.indep₂_conv, ← pow_add, conv, mean_bind'] at c1
  refine (c1.trans ?_).trans (mul_le_mul_left k _)
  rw [mul_assoc]
  refine mul_le_mul' le_rfl (le_of_le_of_eq (mean_mono _ fun j _ => ?_) (mean_mul ..))
  simp only [mean_bind', mean_pure', add_comm j]
  exact (round_pair (a := a) (g := (2, 2)) (s := (√((1024 * a.1) ^ 2 + 4), √((1024 * a.2) ^ 2 + 4))) (M := 1024) (α := 2) (β := 2)
    (by linarith) (by linarith) (by norm_num) le_rfl le_rfl (by norm_num) (by linarith [three a1]) (by linarith [three a2]) (sum _) (sum _)
    0 (fun k => Ψ (k + j)) rfl).1

theorem plain_le (A f t) : plain E G U a A f t ≤ 1 :=
  mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => val_le ..
theorem real_side (row : ρ ∈ rows) (fit : K.Roomy ρ a) (hU : #U = ρ.f) :
    E.Pr (G.play U) ≤ (1 + 2⁻¹ ^ 99) * Ladder.realR a.1 a.2 (plain E G U a) := by
  obtain ⟨keep, a1, a2, r1, r2⟩ := fit
  have e1 : E.law (G.play U) True = mean (unif Mat) fun A => mean (first E G A) fun r => mean (K.draw ρ) fun d =>
      last E G A 0 r (opened U d) (hidden U d) := by
    simp only [last, zero_add]
    exact (law_sample ..).trans (congrArg _ (funext fun A => (law_first E G A _).trans (congrArg _ (funext fun _ => val_sample ..))))
  have e2 (e : RealPair) : (mean (unif Mat) fun A => mean (pure (image A (Ladder.rounded e))) (plain E G U a A (Ladder.fraction e))) =
      mean (unif Mat) fun A => plain E G U a A e 0 := congrArg _ (funext fun A => by
    rw [mean_pure', ← zero_add (image A _), ← plain_add]
    exact congrArg (plain E G U a A · 0) (Prod.ext (funext fun _ => sub_add_cancel ..) (funext fun _ => sub_add_cancel ..)))
  have k : ENNReal.ofReal (Real.exp (2⁻¹ ^ 210)) * .ofReal (Real.exp (2⁻¹ ^ 100 * 0.9)) ≤ .ofReal (1 + 2⁻¹ ^ 99) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal ((Real.exp_bound' (n := 1) (by positivity) (by norm_num) one_pos).trans (by norm_num))
  have main : E.law (G.play U) True ≤ .ofReal (1 + 2⁻¹ ^ 99) *
      ∫⁻ e : RealPair, (mean (unif Mat) fun A => plain E G U a A e 0) ∂(normal 5 a.1).prod (normal 6 a.2) := by
    refine le_of_eq_of_le e1 (le_of_le_of_eq ?_ (congrArg _ (lintegral_along E G _ fun A r o j => measurable_near two two _ _).symm))
    rw [← mean_mul]; refine mean_mono _ fun A _ => ?_
    rw [along, ← mean_mul]; refine mean_mono _ fun r _ => ((law row keep hU (last E G A 0 r)).1.trans ?_).trans (mul_le_mul_left k _)
    rw [mul_assoc, ← mean_mul _ (ENNReal.ofReal (Real.exp (2⁻¹ ^ 100 * 0.9)))]
    exact mul_le_mul_right (mean_mono _ fun d _ => two_steps a1 a2 r1 r2 _ _) _
  rw [← lintegral_congr e2] at main
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top
    ((lintegral_mono fun e => mean_le_one _ fun A => mean_le_one _ (plain_le E G A _)).trans (by simp)))) main).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]; rfl

theorem flat_side : flat (plain E G U a) = E.Pr (do G.ideal U (← sample (unif _)) (← sample (unif _))) := by
  let Φ (r : G.X × E.σ) (o : K.Draw ρ) (φ : Pair) := mean (unif (Vec 6 Fq)) fun t => val E (G.after r.1 o φ t) r.2
  have e1 (f : RealPair) : (mean (unif Mat) fun A => mean (unif _) (plain E G U a A f)) = mean (unif Mat) fun A =>
      along E G U a A fun r o j => mean (around (2, 2) ((1024 : ℝ) • f + 0)) fun k => Φ r o (frac (k + (j + G.shift r.1 o))) := by
    refine mean_congr _ fun A _ => ?_
    have := along_comm E G (U := U) (a := a) (unif (Vec 6 Fq)) A fun t r o j =>
      mean (around (2, 2) ((1024 : ℝ) • f + 0)) fun k => last E G A t r o (k + j)
    refine this.trans (congrArg (along E G U a A) (funext₃ fun r o j => ?_))
    rw [mean_comm]
    refine mean_congr _ fun k _ => ?_
    rw [← add_assoc]
    exact mean_unif_equiv (Equiv.addRight (image A (int (k + j + G.shift r.1 o)))) fun t =>
      val E (G.after r.1 o (frac (k + j + G.shift r.1 o)) t) r.2
  refine congrArg ENNReal.toReal ((lintegral_congr e1).trans ((lintegral_along E G _ fun A r o j => measurable_near two two _ _).trans
    (Eq.trans ?_ (law_sample ..).symm)))
  refine congrArg _ (funext fun A => Eq.trans ?_ (law_sample ..).symm)
  have e2 (t) : E.law (G.ideal U A t) True = mean (first E G A) fun r => mean (K.draw ρ) fun d => mean fractions fun φ =>
      val E (G.after r.1 (opened U d) φ t) r.2 :=
    (law_first E G A _).trans (congrArg _ (funext fun _ => (val_sample ..).trans (congrArg _ (funext fun _ => val_sample ..))))
  simp only [e2, mean_comm (unif (Vec 6 Fq))]
  refine mean_congr _ fun r _ => mean_congr _ fun d _ => (mean_congr _ fun j _ => ?_).trans (mean_const _ _)
  exact fraction_flat two two 0 (j + G.shift r.1 (opened U d)) (Φ r (opened U d))

theorem measurable_rounding (b : Pair) : Measurable (rounding · b) := by
  have e (y : RealPair) : rounding y = indep₂ (fun i => gauss 2 (1024 * y.1 i)) fun i => gauss 2 (1024 * y.2 i) := (rfl)
  simp only [e, indep₂_apply]
  exact (Finset.measurable_prod _ fun i _ => (measurable_gauss two_ne_zero _).comp (by fun_prop)).mul
    (Finset.measurable_prod _ fun i _ => (measurable_gauss two_ne_zero _).comp (by fun_prop))
theorem embeds : Embeds := by
  refine ⟨fun ρ K U a Q R E G row fit hU => ?_, fun ρ row ramp a a1 a2 a3 a4 => ?_⟩
  · intro D
    have e : D = normalForm (plain E G U a) := reading_eq E G
    have meas (A b) : Measurable (plain E G U a A · b) := measurable_along E G A fun r o j => measurable_near two two _ _
    have f := normalForm_fit (D := plain E G U a) meas (plain_le E G)
    refine ⟨(real_side E G row fit hU).trans ?_, e ▸ f.1, e ▸ f.2, measurable_rounding, fun o n m h h' M b => ?_⟩
    · have r := real_le (D := plain E G U a) a
      have u := uniform_le (D := plain E G U a) fit.2.1 fit.2.2.1 meas (plain_le E G)
      rw [← e] at r; rw [flat_side E G] at u
      have m0 : 0 ≤ mlweC a D := abs_nonneg _
      have b0 := E.pr_nonneg (do G.ideal U (← sample (unif _)) (← sample (unif _)))
      generalize mlweC a D = x at *
      generalize Ladder.realR a.1 a.2 _ = y at *
      generalize Ladder.uniformR a.1 a.2 _ = w at *
      generalize E.Pr _ = z at *
      norm_num at r u ⊢
      linarith
    · by_cases c : Regular M.1
      · rw [Reader.reduce, if_pos c]; exact calls_seq (h _) fun x _ _ _ _ => h' ..
      · rw [Reader.reduce, if_neg c]; trivial
  · obtain ⟨-, -, keep, ⟨l1, -⟩, l2, -⟩ := rampRows.1 ρ row ramp
    rw [le_div_iff₀ (by norm_num)] at l1 l2
    have room {x y w : ℝ} (h0 : 1 ≤ x) (h : x ≤ w) (hw : 1.475 ≤ w) (l : 1.00005 * (1024 * w) ^ 2 ≤ y) : 18 ≤ y - (1024 * x) ^ 2 - 4 := by
      nlinarith
    exact ⟨keep a (by linarith) a2 (by linarith) a4, a1, a3, room a1 a2 (by norm_num) l1, room a3 a4 le_rfl l2⟩

theorem decides_le (shape : Shape) (row : ρ ∈ rows) (keep : K.Keeps ρ a) (hU : #U = ρ.f)
    (D : K.Draw ρ × Pair → World.rom.Distinguisher (Vec 6 Fq)) :
    |decides ((K.deal ρ shape).map fun d => (K.seen U d.1, d.2)) D| ≤ mlweR a.1 a.2 (K.rounded U a D) + 2⁻¹ ^ 200 := by
  set shown := (K.deal ρ shape).map fun d => (K.seen U d.1, d.2)
  have near (t : Mat → Pair → PMF (Vec 6 Fq)) (ht : ∀ A s s' (g : Vec 6 Fq → ℝ≥0∞),
      mean (t A s) (fun b => g (b + image A s')) = mean (t A (s + s')) g) :
      |(chance do let x ← sample (unif (Rho × Mat)); let d ← sample shown; D d.1 x (← sample (t x.2 d.2))).toReal -
        (∫⁻ e, mean (unif Mat) fun A => mean (t A (Ladder.rounded e)) (K.rounded U a D A (Ladder.fraction e))
          ∂(normal 5 a.1).prod (normal 6 a.2)).toReal| ≤ 2⁻¹ ^ 202 := by
    let Φ (o : K.Draw ρ × Pair) (s : Pair) := mean (unif Mat) fun A => mean (t A s) fun b => mean (unif Rho) fun r => chance (D o (r, A) b)
    have one (o s) : Φ o s ≤ 1 := mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => chance_le _
    have e1 : (chance do let x ← sample (unif (Rho × Mat)); let d ← sample shown; D d.1 x (← sample (t x.2 d.2))) =
        mean shown fun d => Φ d.1 d.2 := by
      rw [chance_sample, mean_unif_prod, mean_comm, mean_comm shown]
      refine mean_congr _ fun A _ => ?_
      simp only [mean_comm _ (unif Rho)]
      exact mean_congr _ fun r _ => (chance_sample ..).trans (mean_congr _ fun d _ => chance_sample ..)
    have e2 (e : RealPair) : (mean (unif Mat) fun A => mean (t A (Ladder.rounded e)) (K.rounded U a D A (Ladder.fraction e))) =
        mean (K.lift U a (Ladder.fraction e)) fun o => Φ o.1 (Ladder.rounded e + o.2) := by
      refine Eq.trans (mean_congr _ fun A _ => ?_) (mean_comm ..)
      rw [mean_congr _ fun b _ => rounded_eq D A _ b, mean_comm]
      exact mean_congr _ fun o _ => ht A _ o.2 fun b => mean (unif Rho) fun r => chance (D o.1 (r, A) b)
    obtain ⟨b1, b2⟩ := both shape row keep hU Φ
    have l1 : mean shown (fun d => Φ d.1 d.2) ≤ 1 := mean_le_one _ fun _ => one ..
    have l2 : ∫⁻ e, mean (K.lift U a (Ladder.fraction e)) (fun o => Φ o.1 (Ladder.rounded e + o.2))
        ∂(normal 5 a.1).prod (normal 6 a.2) ≤ 1 := (lintegral_mono fun e => mean_le_one _ fun _ => one ..).trans (by simp)
    have b1 := toReal_le b1 l2; have b2 := toReal_le b2 l1
    have l1 := ENNReal.toReal_mono ENNReal.one_ne_top l1; have l2 := ENNReal.toReal_mono ENNReal.one_ne_top l2
    rw [e1, lintegral_congr e2, abs_le]
    rw [ENNReal.toReal_one] at l1 l2
    generalize ENNReal.toReal _ = x at b1 b2 l1 ⊢; generalize ENNReal.toReal _ = y at b1 b2 l2 ⊢
    norm_num at b1 b2 ⊢; constructor <;> linarith
  have h1 := near (fun A s => pure (image A s)) fun A s s' g => by rw [mean_pure', mean_pure', Ladder.image_add]
  have h2 := near (fun _ _ => unif _) fun A s s' g => mean_unif_equiv (Equiv.addRight (image A s')) g
  have e : (chance do let x ← sample (unif (Rho × Mat)); let d ← sample shown; D d.1 x (← sample (pure (image x.2 d.2)))) =
      (chance do let x ← sample (unif (Rho × Mat)); let d ← sample shown; D d.1 x (image x.2 d.2)) :=
    (chance_sample ..).trans ((mean_congr _ fun x _ => (chance_sample ..).trans ((mean_congr _ fun d _ =>
      (chance_sample _ (D d.1 x)).trans (mean_pure' ..)).trans (chance_sample ..).symm)).trans (chance_sample ..).symm)
  rw [e] at h1
  have join {x y x' y' : ℝ} (h : |x - x'| ≤ 2⁻¹ ^ 202) (h' : |y - y'| ≤ 2⁻¹ ^ 202) : |x - y| ≤ |x' - y'| + 2⁻¹ ^ 200 := by
    have := le_abs_self (x' - y'); have := neg_abs_le (x' - y')
    rw [abs_le] at *; norm_num at *; constructor <;> linarith [h.1, h.2, h'.1, h'.2]
  exact join h1 h2
theorem decides' : Decides := by
  intro ρ K shape U a row fit hU shown
  have keep := fit.1
  have size := Coin.Proof.rowSizes.2 ρ row
  obtain ⟨-, -, tn, -⟩ := size.corrupt; obtain ⟨ft, at', -⟩ := size.active
  have main (D : K.Draw ρ × Pair → World.rom.Distinguisher (Vec 6 Fq)) :
      (Pr do let x ← sample (unif (Rho × Mat)); let d ← sample shown; D d.1 x (image x.2 d.2)) ≤
      (1 + 2⁻¹ ^ 14) * (advantage U a D +
        Pr do let x ← sample (unif (Rho × Mat)); let o ← sample (K.blind U); D o x (← sample (unif _))) := by
    have h := (embeds.1 ρ K U a _ _ World.rom.env (dealer D) row fit hU).1
    have pr (p : Common.P Prop) : World.rom.env.Pr p = (chance p).toReal := World.rom_pr p
    have swap (f : Rho × Mat → Common.P Prop) : chance (sample (unif (Rho × Mat)) >>= f) =
        mean (unif Mat) fun A => mean (unif Rho) fun r => chance (f (r, A)) := by rw [chance_sample, mean_unif_prod, mean_comm]
    refine le_of_eq_of_le (Eq.trans (congrArg ENNReal.toReal ?_) (pr _).symm) (h.trans_eq (congrArg _ (congrArg₂ _
      (sameProblem _ a _ _ measurable_rounding).symm
      ((pr _).trans (congrArg ENNReal.toReal ?_)))))
    · refine (swap _).trans (Eq.trans (congrArg _ (funext fun A => Eq.trans (congrArg _ (funext fun r => ?_)) (chance_sample ..).symm))
        (chance_sample ..).symm)
      refine (chance_sample ..).trans (Eq.trans ?_ (chance_sample ..).symm)
      simp only [shown, Pingo.Ramp.deal, mean_map, mean_map', seen_deal shape _ keep.size (by omega) (at'.trans tn)]
      exact congrArg _ (funext fun d => by rw [total_eq U d]; rfl)
    · refine (chance_sample ..).trans (Eq.trans (congrArg _ (funext fun A => ?_)) (swap _).symm)
      refine (chance_sample ..).trans ((congrArg _ (funext fun t => chance_sample ..)).trans ((mean_comm ..).trans
        (congrArg _ (funext fun r => Eq.trans ?_ (chance_sample ..).symm))))
      simp only [Pingo.Ramp.blind, mean_bind', mean_pure']
      refine (congrArg _ (funext fun t => (chance_sample ..).trans (congrArg _ (funext fun d => chance_sample ..)))).trans
        ((mean_comm ..).trans (congrArg _ (funext fun d => (mean_comm ..).trans (congrArg _ (funext fun φ => (chance_sample ..).symm)))))
  refine ⟨main, fun B => (main (accepting B)).trans ?_, 
    fun D => ⟨decides_le shape row keep hU D, measurable_rounded keep D, rounded_le D⟩⟩
  refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by norm_num)
  have e := (JointTest.Proof.ends _ B).1 ((K.blind U).map (·, 0))
  rw [PMF.map_comp, show ((fun x : _ × Pair => x.1) ∘ fun x => (x, 0)) = id from rfl, PMF.map_id, decides] at e
  have same := JointTest.Proof.pr_same (Prog.Same.right (sample (unif (Rho × Mat))) fun x =>
    Prog.Same.sample_map (K.blind U) (·, (0 : Pair)) fun d => sample (unif _) >>= accepting B d.1 x)
  have cancel {x y z : ℝ} (h : x ≤ x - y + z) : y ≤ z := by linarith
  exact same.symm.trans_le (cancel e)
end Pingo.Ramp.Proof
