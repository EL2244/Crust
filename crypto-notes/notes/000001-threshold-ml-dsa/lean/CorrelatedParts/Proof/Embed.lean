import CorrelatedParts.Statement.Embed
import CorrelatedParts.Proof.Hidden
import Pingo.Ramp.Proof.Embeds
import Common.Ladder.Proof.Law
/-! # The step to MLWE (`Embeds`), the split of the hidden sum (`Splits`), and the premise of the lift -/
noncomputable section
namespace CorrelatedParts.Proof
open Classical MeasureTheory Common Common.Gauss Real
open Finset hiding image
open Function (Bijective)
open JointTest (RealPair around real)
open Pingo (Square mlweC normalForm)
open Pingo.Ramp (frac int reading Regular)
open Pingo.Game.Ramp (round_pair measurable_near mean_around_add int_add real_le normalForm_fit measurable_around)
open Pingo.Ramp.Proof (val law_sample reading_apply normalForm_eq noisy_eq modq_lifted measurable_mean lintegral_mean_comm calls_seq)
open Glaze.Game (cancelling noisy)
open scoped ENNReal
variable {N : ℕ} {H : Finset (Fin N)} {κ v ρ : ℝ × ℝ} {Q : Type} {R : Q → Type}

/-- The widths of the reduction's Gaussian. -/
def left (H : Finset (Fin N)) (κ v ρ : ℝ × ℝ) : ℝ × ℝ :=
  (√(spread #H #Hᶜ κ.1 v.1 - 2 ^ 20 * ρ.1 ^ 2 + 4), √(spread #H #Hᶜ κ.2 v.2 - 2 ^ 20 * ρ.2 ^ 2 + 4))
theorem mean_planted (b : RealPair) (F : (Fin N → Pair) × Pair → ℝ≥0∞) : mean (planted H κ v ρ b) F = mean (deal N κ v) fun x =>
    mean (around (left H κ v ρ) ((1024 : ℝ) • b + centres H κ v (outside H x))) fun z => F (outside H x, z) := by
  simp only [planted, mean_bind', mean_pure']; rfl
theorem count (H : Finset (Fin N)) : #H + #Hᶜ = N := (card_add_card_compl H).trans (Fintype.card_fin N)
theorem Λemb_nonneg (N h : ℕ) (κ v : ℝ × ℝ) : 0 ≤ Λemb N h κ v := by
  have : 0 ≤ ϑ (least₂ N κ v) := delta_nonneg _
  unfold Λemb; positivity
theorem delta_two : 1.01 * delta 2 ≤ 2 ^ (-112.8 : ℝ) ∧ delta 2 ≤ 1 / 1000 := by
  have a : (2 : ℝ) ^ (-112.8 : ℝ) = 2 ^ (-112.9 : ℝ) * exp (log 2 * 0.1) := by
    rw [← rpow_def_of_pos two_pos, ← rpow_add two_pos]; norm_num
  have b := add_one_le_exp (log 2 * 0.1)
  have c := log_two_gt_d9
  have d : (0 : ℝ) < 2 ^ (-112.9 : ℝ) := by positivity
  have e := delta_two_le
  have f : (2 : ℝ) ^ (-112.9 : ℝ) ≤ 2 ^ (-10 : ℤ) := by
    rw [← rpow_intCast]; exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  rw [show (-(112.9 : ℝ)) = -112.9 from rfl] at e
  exact ⟨by rw [a]; nlinarith, by norm_num at f ⊢; linarith⟩
theorem factor {α d x c z : ℝ} {h n : ℕ} (hd : d = delta α) (d1 : d ≤ 1 / 1000) (h2 : (2 : ℝ) ≤ h) (hx : x ≤ exp c) (hc : c ≤ 1.1 * d + z) :
    (step α ^ h) ^ n * .ofReal x ^ n ≤ .ofReal (exp (n * (3 * h * d + z))) := by
  have d0 : 0 ≤ d := hd ▸ delta_nonneg α
  have s : step α ≤ .ofReal (exp (2.1 * d)) := by
    rw [step, ← hd]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by linarith)).2 (by nlinarith [add_one_le_exp (2.1 * d)]))
  refine (mul_le_mul' (pow_le_pow_left' (pow_le_pow_left' s _) _) (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hx) _)).trans ?_
  rw [← mul_pow, ← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add,
    ← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg n)))
theorem ratio_le {a b k : ℝ} (a0 : 0 ≤ a) (b1 : b ≤ 1 / 1000) {c : ℝ} (hc : b ≤ c) (b0 : 0 ≤ b) (hk : 1.01 ≤ k) {e : ℝ} (he : a ≤ e) :
    (1 + a) / (1 - b) ≤ exp (k * c + e) := by
  rw [div_le_iff₀ (by linarith), exp_add]
  have x : 1 ≤ exp (k * c) * (1 - b) := by nlinarith [add_one_le_exp (k * c), mul_le_mul_of_nonneg_right hk (b0.trans hc)]
  nlinarith [add_one_le_exp e, exp_pos e]
theorem join {X : Type} (P : PMF X) {f g m : X → ℝ≥0∞} {a b k : ℝ≥0∞} (h : a * b ≤ k) (h1 : ∀ x, f x ≤ a * m x) (h2 : ∀ x, m x ≤ b * g x) :
    mean P f ≤ k * mean P g := by
  refine le_trans ?_ (mul_le_mul_left h _)
  rw [← mean_mul]
  exact mean_mono _ fun x _ => (h1 x).trans ((mul_le_mul_right (h2 x) _).trans_eq (mul_assoc ..).symm)
section
variable (K : Keeps #H #Hᶜ κ v ρ)
include K
theorem left_two : 2 ≤ (left H κ v ρ).1 ∧ 2 ≤ (left H κ v ρ).2 :=
  ⟨le_sqrt_of_sq_le (by linarith [K.wide.1]), le_sqrt_of_sq_le (by linarith [K.wide.2])⟩
theorem left_ne : (left H κ v ρ).1 ≠ 0 ∧ (left H κ v ρ).2 ≠ 0 := ⟨by linarith [(left_two K).1], by linarith [(left_two K).2]⟩
theorem measurable_planted (F : (Fin N → Pair) × Pair → ℝ≥0∞) : Measurable fun b => mean (planted H κ v ρ b) F := by
  simp only [mean_planted]
  exact measurable_mean _ fun x => measurable_near (left_ne K).1 (left_ne K).2 _ _
/-- For each function of the known parts and the hidden sum, the deal and the reduction on normal errors give nearly one mean. -/
theorem both (Ψ : (Fin N → Pair) → Pair → ℝ≥0∞) :
    let dealt := mean (deal N κ v) fun x => Ψ (outside H x) (∑ i ∈ H, x i)
    let sim := ∫⁻ e, mean (planted H κ v ρ e) (fun d => Ψ d.1 d.2) ∂(normal 5 (errors ρ).1).prod (normal 6 (errors ρ).2)
    dealt ≤ .ofReal (exp (Λemb N #H κ v)) * sim ∧ sim ≤ .ofReal (exp (Λemb N #H κ v)) * dealt := by
  intro dealt sim
  have h2 : (2 : ℝ) ≤ #H := by exact_mod_cast K.two
  have ne : H.Nonempty := card_pos.1 (by have := K.two; omega)
  have w0 := least₂_pos N K.pos
  have small := K.small
  rw [count, Λemb] at small
  set d := ϑ (least₂ N κ v) with hd
  have d0 : 0 ≤ d := delta_nonneg _
  have z0 : (0 : ℝ) < 2 ^ (-112.8 : ℝ) := by positivity
  have d1 : d ≤ 1 / 1000 := by nlinarith
  obtain ⟨t1, t2⟩ := delta_two
  have t0 := delta_nonneg 2
  obtain ⟨k1, k2, v1, v2⟩ := K.pos
  have wide {k u r : ℝ} (k0 : 0 < k) (u0 : 0 < u) (l : least₂ N κ v ≤ least N k u) (a : 1 / 2 ^ 18 < r ^ 2) (b : 2 ^ 20 * r ^ 2 ≤ spread #H #Hᶜ k u) :
      max 2 √(least₂ N κ v) ≤ √(spread #H #Hᶜ k u) ∧ 0 < √(r ^ 2 - 1 / 2 ^ 18) ∧
        √(spread #H #Hᶜ k u) ^ 2 = (1024 * √(r ^ 2 - 1 / 2 ^ 18)) ^ 2 + √(spread #H #Hᶜ k u - 2 ^ 20 * r ^ 2 + 4) ^ 2 := by
    refine ⟨max_le (le_sqrt_of_sq_le (by linarith)) (sqrt_le_sqrt (l.trans ((min_le_left ..).trans ?_))), sqrt_pos.2 (by linarith), ?_⟩
    · have := narrowed_pos #Hᶜ k0 u0
      unfold spread; nlinarith [mul_nonneg (sq_nonneg (#H : ℝ)) this.le]
    · rw [mul_pow, sq_sqrt, sq_sqrt, sq_sqrt] <;> linarith
  obtain ⟨a1, a2, a3⟩ := wide k1 v1 (min_le_left ..) K.room.1 K.wide.1
  obtain ⟨b1, b2, b3⟩ := wide k2 v2 (min_le_right ..) K.room.2 K.wide.2
  have r (y : Fin N → Pair) := round_pair (a := errors ρ) (g := left H κ v ρ) (s := (√(spread #H #Hᶜ κ.1 v.1), √(spread #H #Hᶜ κ.2 v.2)))
    (M := 1024) (α := 2) (β := max 2 √(least₂ N κ v)) a2 b2 one_le_two (left_two K).1 (left_two K).2 (one_le_two.trans (le_max_left ..)) a1 b1 a3 b3
    (centres H κ v y) (Ψ y) rfl
  have β1 : delta (max 2 √(least₂ N κ v)) ≤ d := delta_antitone (sqrt_pos.2 w0) (le_max_right ..)
  have β0 := delta_nonneg (max 2 √(least₂ N κ v))
  generalize delta (max 2 √(least₂ N κ v)) = β at r β1 β0
  have f1 := factor (n := 2816) (z := 2 ^ (-112.8 : ℝ)) hd d1 h2 (ratio_le (k := 1.1) t0 (β1.trans d1) β1 β0 (by norm_num) le_rfl) (by linarith)
  have f2 := factor (n := 2816) (z := 2 ^ (-112.8 : ℝ)) hd d1 h2 (ratio_le (k := 1.01) β0 t2 le_rfl t0 le_rfl β1) (by linarith)
  rw [Nat.cast_ofNat] at f1 f2
  have e1 : dealt = _ := mean_hidden Ψ
  have e2 : sim = mean (deal N κ v) fun x => ∫⁻ e, mean (around (left H κ v ρ) ((1024 : ℝ) • e + centres H κ v (outside H x))) (Ψ (outside H x))
      ∂(normal 5 (errors ρ).1).prod (normal 6 (errors ρ).2) := by
    simp only [sim, mean_planted]
    exact lintegral_mean_comm _ _ fun x => measurable_near (left_ne K).1 (left_ne K).2 _ _
  have band := pair_band ne K.pos (show d < 1 by linarith)
  rw [e1, e2]
  exact ⟨join _ f1 (fun _ => (band _).1.mean_le _) fun _ => (r _).1, join _ ((mul_comm ..).trans_le f2) (fun _ => (r _).2) fun _ => (band _).2.mean_le _⟩
end

variable (E : Env Q R) (G : Reader N Q R)
/-- The chance of the event, on the sum `z` and with `t` added to the image. -/
def run (A : Mat) (t : Vec 6 Fq) (y : Fin N → Pair) (z : Pair) : ℝ≥0∞ :=
  E.law (G.before A y >>= fun r => G.after r.1 (frac (z + r.2)) (t + image A (int (z + r.2)))) True
theorem law_le (p : Prog Q R Prop) : E.law p True ≤ 1 := PMF.coe_le_one ..
theorem run_add (A t y z n) : run E G A t y (z + (1024 : ℤ) • n) = run E G A (t + image A n) y z := by
  simp only [run, add_right_comm _ ((1024 : ℤ) • n), Pingo.Game.Ramp.frac_add, int_add, Ladder.image_add, add_assoc t]
variable (H κ v ρ) in
/-- The reduction in normal form. -/
def plain (A : Mat) (f : RealPair) (t : Vec 6 Fq) : ℝ≥0∞ := mean (planted H κ v ρ f) fun d => run E G A t d.1 d.2
theorem plain_le (A f t) : plain H κ v ρ E G A f t ≤ 1 := mean_le_one _ fun _ => law_le ..
theorem plain_add (K : Keeps #H #Hᶜ κ v ρ) (A) (f : RealPair) (t) (n : Pair) :
    plain H κ v ρ E G A (f + real n) t = plain H κ v ρ E G A f (t + image A n) := by
  have (c : RealPair) : (1024 : ℝ) • (f + real n) + c = (1024 : ℝ) • f + c + real ((1024 : ℤ) • n) := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [real] <;> ring
  simp only [plain, mean_planted, this, mean_around_add (left_ne K).1 (left_ne K).2, run_add]
theorem reading_eq (K : Keeps #H #Hᶜ κ v ρ) : reading E (planted H κ v ρ) G.reduce = normalForm (plain H κ v ρ E G) := by
  funext M f b
  rw [reading_apply]
  by_cases h : Bijective M.1.app
  · have e1 : (noisy b.1 f.1, noisy b.2 f.2) = f + real (Pingo.Ramp.Proof.lifted b.1 f.1, Pingo.Ramp.Proof.lifted b.2 f.2) := by rw [noisy_eq, noisy_eq]; rfl
    have e2 : b.2 + (cancelling M).app b.1 = 0 + image (cancelling M) (Pingo.Ramp.Proof.lifted b.1 f.1, Pingo.Ramp.Proof.lifted b.2 f.2) := by
      rw [zero_add, add_comm, image, modq_lifted, modq_lifted]
    rw [normalForm_eq h, e2, ← plain_add E G K, ← e1, plain]
    refine congrArg _ (funext fun d => ?_)
    rw [Reader.reduce, if_pos (show Regular M.1 from h.1)]
    simp only [run, zero_add]
  · rw [normalForm, dif_neg fun c => h c.1]
    refine (mean_congr _ fun k _ => ?_).trans (mean_const _ 0)
    rw [Reader.reduce, if_neg fun c : Regular M.1 => h (Finite.injective_iff_bijective.1 c), Env.law_pure]
    exact PMF.pure_apply_of_ne _ _ (by simp)
theorem split_real (e : RealPair) : e = Ladder.fraction e + real (Ladder.rounded e) :=
  Prod.ext (funext fun _ => (sub_add_cancel ..).symm) (funext fun _ => (sub_add_cancel ..).symm)
theorem real_side (K : Keeps #H #Hᶜ κ v ρ) :
    E.Pr (G.play H κ v) ≤ exp (Λemb N #H κ v) * Ladder.realR (errors ρ).1 (errors ρ).2 (plain H κ v ρ E G) := by
  have e1 : E.law (G.play H κ v) True = mean (deal N κ v) fun x => mean (unif Mat) fun A => run E G A 0 (outside H x) (∑ i ∈ H, x i) := by
    rw [mean_comm]
    simp only [run, zero_add]
    exact (law_sample ..).trans (congrArg _ (funext fun A => law_sample ..))
  have e2 (e : RealPair) : (mean (unif Mat) fun A => mean (pure (image A (Ladder.rounded e))) (plain H κ v ρ E G A (Ladder.fraction e))) =
      mean (planted H κ v ρ e) fun d => mean (unif Mat) fun A => run E G A 0 d.1 d.2 := by
    rw [mean_comm (planted H κ v ρ e)]
    refine congrArg _ (funext fun A => ?_)
    rw [mean_pure', ← zero_add (image A _), ← plain_add E G K, ← split_real]; rfl
  have main := (both K fun y z => mean (unif Mat) fun A => run E G A 0 y z).1
  rw [← e1, ← lintegral_congr e2] at main
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top
    ((lintegral_mono fun e => mean_le_one _ fun A => mean_le_one _ (plain_le E G A _)).trans (by simp)))) main).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le]; rfl
theorem law_seq {X : Type} (p : Prog Q R X) (f : X → Prog Q R Prop) :
    E.law (p >>= f) True = mean (E.start.bind (lawWith E.answer p)) fun r => val E (f r.1) r.2 := by
  rw [Env.law_true, mean_bind]
  exact congrArg _ (funext fun s => mean_lawWith_seq ..)
theorem uniform_side (K : Keeps #H #Hᶜ κ v ρ) : Ladder.uniformR (errors ρ).1 (errors ρ).2 (plain H κ v ρ E G) ≤
    exp (Λemb N #H κ v) * E.Pr (do G.ideal H κ v (← sample (unif _)) (← sample (unif _))) := by
  let Φ (y : Fin N → Pair) (z : Pair) := mean (unif Mat) fun A => mean (unif (Vec 6 Fq)) fun t => run E G A t y z
  have e1 : E.law (do G.ideal H κ v (← sample (unif _)) (← sample (unif _))) True = mean (deal N κ v) fun x => Φ (outside H x) (∑ i ∈ H, x i) := by
    rw [mean_comm]
    refine (law_sample ..).trans (congrArg _ (funext fun A => (law_sample ..).trans ?_))
    rw [mean_comm (deal N κ v)]
    refine Eq.trans (congrArg _ (funext fun t => law_sample ..)) ?_
    rw [mean_comm, mean_comm (unif _)]
    refine congrArg _ (funext fun x => ?_)
    simp only [run, law_seq, mean_comm (unif (Vec 6 Fq))]
    exact congrArg _ (funext fun r => (mean_unif_equiv (Equiv.addRight (image A (int (∑ i ∈ H, x i + r.1.2)))) fun t =>
      val E (G.after r.1.1 (frac (∑ i ∈ H, x i + r.1.2)) t) r.2).symm)
  have e2 (e : RealPair) : (mean (unif Mat) fun A => mean (unif _) (plain H κ v ρ E G A (Ladder.fraction e))) =
      mean (planted H κ v ρ e) fun d => Φ d.1 d.2 := by
    rw [mean_comm (planted H κ v ρ e)]
    refine congrArg _ (funext fun A => ?_)
    rw [mean_comm (planted H κ v ρ e), ← mean_unif_equiv (Equiv.addRight (image A (Ladder.rounded e)))]
    refine congrArg _ (funext fun t => ?_)
    rw [Equiv.coe_addRight, ← plain_add E G K, ← split_real]; rfl
  have main := (both K Φ).2
  rw [← e1, ← lintegral_congr e2] at main
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)) main).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le]; rfl
theorem embeds : Embeds := by
  intro N H κ v ρ Q R E G K D
  have e : D = normalForm (plain H κ v ρ E G) := reading_eq E G K
  have f := normalForm_fit (D := plain H κ v ρ E G) (fun A b => measurable_planted K _) (plain_le E G)
  refine ⟨(real_side E G K).trans ?_, e ▸ f.1, e ▸ f.2, fun o n m h h' M d => ?_⟩
  · have r := real_le (D := plain H κ v ρ E G) (errors ρ)
    have u := uniform_side E G K
    rw [← e] at r
    have m0 : 0 ≤ mlweC (errors ρ) D := abs_nonneg _
    have b0 := E.pr_nonneg (do G.ideal H κ v (← sample (unif _)) (← sample (unif _)))
    have s := K.small
    rw [count] at s
    have x : exp (Λemb N #H κ v) ≤ 1 + 1 / 2 ^ 14 :=
      (exp_le_exp.2 s).trans ((exp_bound_div_one_sub_of_interval (by positivity) (by norm_num)).trans (by norm_num))
    rw [mul_comm (1 + _), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    have := mul_le_mul_of_nonneg_right x b0
    generalize mlweC (errors ρ) D = x at *
    generalize Ladder.realR _ _ _ = y at *
    generalize Ladder.uniformR _ _ _ = w at *
    generalize E.Pr _ = z at *
    norm_num at r this ⊢
    linarith
  · by_cases c : Regular M.1
    · rw [Reader.reduce, if_pos c]; exact calls_seq (h _ _) fun x => h' ..
    · rw [Reader.reduce, if_neg c]; trivial

theorem sum_outside {α : Type} [AddCommGroup α] {S : Finset (Fin N)} (h : H ⊆ S) (x : Fin N → α) :
    ∑ i ∈ H, x i + ∑ i ∈ S, outside H x i = ∑ i ∈ S, x i := by
  rw [← sum_sdiff h, ← sum_sdiff h, sum_eq_zero (s := H) (f := outside H x) fun i hi => if_pos hi, add_zero, add_comm]
  exact congrArg (· + _) (sum_congr rfl fun i hi => if_neg (mem_sdiff.1 hi).2)
theorem frac_back (s K : Pair) : frac s = frac (frac (s + K) - K) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp only [frac, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Pi.add_apply, Pi.sub_apply] <;> omega
theorem splits : Splits := by
  refine ⟨fun A s K => ⟨frac_back s K, ?_⟩, fun N H S x h => ?_⟩
  · have e : int (s + K) = int s + int (frac s + K) := by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp only [int, frac, Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> omega
    rw [e, Ladder.image_add, add_sub_cancel_right]
  · dsimp only
    rw [← sum_outside (subset_univ H) x, ← frac_back, ← sum_outside h x, ← add_assoc]
    generalize ∑ i ∈ H, x i = s
    refine congrArg (· + _) (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;>
      simp only [int, frac, Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply] <;> rw [nsmul_eq_mul] <;> push_cast <;> omega

theorem lifts : Lifts := by
  intro W N H κ v σ first last ne pos small G
  obtain ⟨a, b⟩ := part_band ne pos (small.trans_lt (by norm_num))
  have c (x : ℝ) : 2 ^ 10 * (x / 2 ^ 10) = x := by ring
  refine ⟨?_, fun y => ⟨fun j => ?_, fun j => ?_⟩⟩
  · have pair : (((deal N κ v).map (outside H)).bind fun y => (hidden (gauss₂ √κ.1 √κ.2) (gauss₂ √v.1 √v.2) H y).map (y, ·)) =
        (deal N κ v).map fun x => (outside H x, ∑ i ∈ H, x i) := ext_mean fun g => by
      simp only [mean_bind, mean_map]; exact (mean_hidden fun y s => g (y, s)).symm
    refine Ladder.Same.pr (.right _ fun A τ h s => ?_) _
    simp only [Ladder.lawWith_sample_bind, G, lifted, ← hidden_pair pos]
    have := congrArg (PMF.bind · fun d : (Fin N → Pair) × Pair => lawWith h (first A d.1 >>= fun r =>
      last r.1 (RoomLocal.fraction (d.2 + r.2)) (image A.2 (RoomLocal.whole (d.2 + r.2)))) s) pair
    simpa only [PMF.bind_bind, PMF.bind_map, Function.comp_def] using this
  · rw [c]; exact (a _).1.mono (step_pow_le small _)
  · rw [c]; exact (b _).1.mono (step_pow_le small _)
end CorrelatedParts.Proof
