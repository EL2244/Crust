import Common.OracleGames.Proof.CountLaw
import Ml87.Glaze.Common.Ladder.Proof.Convolve
import Ml87.Glaze.Common.Ladder.Proof.Ring
import Ml87.Pingo.Proof.Base.Common.Tools.GaussBand
import Ml87.Pingo.Proof.Base.Game.Ramp.Law
import Ml87.Pingo.Proof.Base.Game.Ramp.Sides
import Ml87.Pingo.Proof.Base.Game.Ramp.Slots
import Ml87.Pingo.Proof.Base.Ramp.Same
-- A copy of `Pingo.Ramp.Proof.Embeds`, cut to what is used here.
/-! The reduction in normal form, and its chance of acceptance. -/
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
def last (A : Mat) (t : Vec 8 Fq) (r : G.X × E.σ) (o : K.Draw ρ) (z : Pair) : ℝ≥0∞ :=
  val E (G.after r.1 o (frac (z + G.shift r.1 o)) (t + image A (int (z + G.shift r.1 o)))) r.2
/-- The reduction in normal form. -/
def plain (U : Finset (Fin ρ.N)) (a : ℝ × ℝ) (A : Mat) (f : RealPair) (t : Vec 8 Fq) : ℝ≥0∞ :=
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

/-- A Gaussian of the whole variance against a rounded normal draw plus a Gaussian of the variance that is left, in both orders. -/
theorem two_steps {ϱ : ℝ × ℝ} (a1 : 2⁻¹ ≤ a.1) (a2 : 2⁻¹ ≤ a.2) (r1 : 18 ≤ ϱ.1 - (1024 * a.1) ^ 2 - 4) (r2 : 18 ≤ ϱ.2 - (1024 * a.2) ^ 2 - 4)
    (c : RealPair) (Ψ : Pair → ℝ≥0∞) :
    let two := mean (around (√(ϱ.1 - (1024 * a.1) ^ 2 - 4), √(ϱ.2 - (1024 * a.2) ^ 2 - 4)) c) fun j =>
        ∫⁻ e : RealPair, mean (around (2, 2) ((1024 : ℝ) • e + 0)) (fun k => Ψ (k + j)) ∂(normal 7 a.1).prod (normal 8 a.2)
    mean (around (√ϱ.1, √ϱ.2) c) Ψ ≤ .ofReal (Real.exp (2⁻¹ ^ 99)) * two ∧
      two ≤ .ofReal (Real.exp (2⁻¹ ^ 99)) * mean (around (√ϱ.1, √ϱ.2) c) Ψ := by
  have one {x y : ℝ} (hx : 2⁻¹ ≤ x) (hy : 18 ≤ y - (1024 * x) ^ 2 - 4) (u : ℝ) :
      RatioLe (.ofReal ((1 + delta 3) / (1 - delta 3))) (conv (gauss √(y - (1024 * x) ^ 2 - 4) u) (gauss √((1024 * x) ^ 2 + 4) 0)) (gauss √y u) ∧
      RatioLe (.ofReal ((1 + delta 3) / (1 - delta 3))) (gauss √y u) (conv (gauss √(y - (1024 * x) ^ 2 - 4) u) (gauss √((1024 * x) ^ 2 + 4) 0)) := by
    have s : 18 ≤ (1024 * x) ^ 2 + 4 := by nlinarith
    generalize (1024 * x) ^ 2 = w at *
    have := conv_gauss (c := √y) (α := 3) (Real.sqrt_pos.2 (show 0 < y - w - 4 by linarith)) (Real.sqrt_pos.2 (show 0 < w + 4 by linarith))
      (Real.sqrt_pos.2 (by linarith)) (by rw [Real.sq_sqrt, Real.sq_sqrt, Real.sq_sqrt] <;> linarith) (by norm_num) ?_ u 0
    · rwa [add_zero] at this
    rw [← Real.sqrt_mul (by linarith), show (3 : ℝ) = √9 from (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).2 (by norm_num) |>.symm,
      ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have three {x : ℝ} (hx : 2⁻¹ ≤ x) : 3 ≤ √((1024 * x) ^ 2 + 4) := Real.le_sqrt_of_sq_le (by nlinarith)
  have sum (x : ℝ) : √((1024 * x) ^ 2 + 4) ^ 2 = (1024 * x) ^ 2 + 2 ^ 2 := (Real.sq_sqrt (by positivity)).trans (by norm_num)
  have band {α : ℝ} (h : 1 ≤ α) : ENNReal.ofReal ((1 + delta α) / (1 - delta α)) ^ 3840 = .ofReal (Real.exp (logBand α 3840)) := by
    rw [← ENNReal.ofReal_pow (div_nonneg (one_add_delta_pos _).le (Gauss.one_sub_delta_pos h).le), div_pow, ← exp_logBand h]
  have k : ENNReal.ofReal ((1 + delta 3) / (1 - delta 3)) ^ 3840 * .ofReal ((1 + delta 2) / (1 - delta 2)) ^ 3840 ≤
      .ofReal (Real.exp (2⁻¹ ^ 99)) := by
    rw [band (by norm_num), band (by norm_num), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have b3 : (2 : ℝ) ^ (-242.2 : ℝ) ≤ 2⁻¹ ^ 200 := by
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have b2 : (2 : ℝ) ^ (-99.8 : ℝ) ≤ 2⁻¹ ^ 99 * 0.8 := by
      rw [show (-99.8 : ℝ) = -(99 : ℕ) + -0.8 by norm_num, Real.rpow_add two_pos, Real.rpow_neg two_pos.le, Real.rpow_natCast, inv_pow]
      refine mul_le_mul_of_nonneg_left (le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num) ?_) (by positivity)
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; norm_num
    have := logBand_three_le.trans b3; have := logBand_two_le.trans b2
    norm_num at *; linarith
  have c1 := (ratioLe_indep₂ (fun i => (one a1 r1 (c.1 i)).2) fun i => (one a2 r2 (c.2 i)).2).mean_le Ψ
  have c2 := (ratioLe_indep₂ (fun i => (one a1 r1 (c.1 i)).1) fun i => (one a2 r2 (c.2 i)).1).mean_le Ψ
  rw [Ladder.indep₂_conv, ← pow_add, conv, mean_bind'] at c1 c2
  simp only [mean_bind', mean_pure'] at c1 c2
  have rp (j : Pair) := round_pair (a := a) (g := (2, 2)) (s := (√((1024 * a.1) ^ 2 + 4), √((1024 * a.2) ^ 2 + 4))) (M := 1024) (α := 2) (β := 2)
    (by linarith) (by linarith) (by norm_num) le_rfl le_rfl (by norm_num) (by linarith [three a1]) (by linarith [three a2]) (sum _) (sum _)
    0 (fun k => Ψ (k + j)) rfl
  refine ⟨(c1.trans ?_).trans (mul_le_mul_left k _), le_trans ?_ (mul_le_mul_left k _)⟩
  · rw [mul_assoc]
    refine mul_le_mul' le_rfl (le_of_le_of_eq (mean_mono _ fun j _ => ?_) (mean_mul ..))
    simp only [add_comm j]
    exact (rp j).1
  · rw [mul_comm (ENNReal.ofReal ((1 + delta 3) / _) ^ _), mul_assoc]
    refine le_trans ?_ (mul_le_mul_right c2 _)
    refine le_of_le_of_eq (mean_mono _ fun j _ => ?_) (mean_mul ..)
    simp only [add_comm j]
    exact (rp j).2

theorem plain_le (A f t) : plain E G U a A f t ≤ 1 :=
  mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => val_le ..
theorem measurable_rounding (b : Pair) : Measurable (rounding · b) := by
  have e (y : RealPair) : rounding y = indep₂ (fun i => gauss 2 (1024 * y.1 i)) fun i => gauss 2 (1024 * y.2 i) := (rfl)
  simp only [e, indep₂_apply]
  exact (Finset.measurable_prod _ fun i _ => (measurable_gauss two_ne_zero _).comp (by fun_prop)).mul
    (Finset.measurable_prod _ fun i _ => (measurable_gauss two_ne_zero _).comp (by fun_prop))
end Pingo.Ramp.Proof
