import Gyre.Online.Proof.Hybrid
/-! # The four answers of one step, taken apart -/
noncomputable section
namespace Gyre.Online
open Classical Common.Regularity
open Finset hiding image
open Common hiding law
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal
variable (H : Bytes → Out) (L : ℕ) (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes) (φ : Shown × Option Sig → ℝ≥0∞)

/-- The arithmetic of one step. -/
theorem step_arith {x p y y' w κ c S η ε ps a f : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ p) (hy0 : 0 ≤ y) (hy : y ≤ 1)
    (hy' : y ≤ y' + ε) (hε : 0 ≤ ε) (hp : p = κ * w) (hp1 : p ≤ 1) (hw0 : 0 ≤ w) (hw : w ≤ ps) (hc0 : 0 ≤ c) (hcw : c * w ≤ 1)
    (hκ1 : 1 ≤ κ) (hκ : κ ≤ 7 / 2) (hS : κ ≤ S) (hη0 : 0 ≤ η) (hr : |ps - ps * c / S| ≤ |ps - a|)
    (hg : |ps - a| ≤ f / 2) :
    x + y ≤ (1 - η) * κ / S * (c * (x / κ) + (1 - c * w) * y) + (1 - (1 - η) * κ / S) * y + p * y' +
      (min 1 (7 / 4 * f) + (η + ε)) := by
  have hκ0 : 0 < κ := by linarith
  have hS0 : 0 < S := by linarith
  have hp0 : 0 ≤ p := hx0.trans hx
  set l := c / S with hl
  have hl0 : 0 ≤ l := div_nonneg hc0 hS0.le
  have e : (1 - η) * κ / S * (c * (x / κ) + (1 - c * w) * y) + (1 - (1 - η) * κ / S) * y =
      (1 - η) * l * (x - p * y) + y := by rw [hl, hp]; field_simp; ring
  have hlp : l * p ≤ 1 := by
    have : l * p = c * w * (κ / S) := by rw [hl, hp]; field_simp
    rw [this]; exact mul_le_one₀ hcw (div_nonneg hκ0.le hS0.le) ((div_le_one hS0).2 hS)
  have hd : |x - p * y| ≤ p := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have h1 : (1 - l) * (x - p * y) ≤ |1 - l| * p :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hd (abs_nonneg _))
  have h2 : |1 - l| * p ≤ 1 := by rcases abs_cases (1 - l) with h | h <;> rw [h.1] <;> nlinarith
  have h3 : |1 - l| * p ≤ 7 / 4 * f := by
    have hps : 0 ≤ ps := hw0.trans hw
    have e2 : |ps - ps * c / S| = |1 - l| * ps := by
      rw [show ps - ps * c / S = (1 - l) * ps by rw [hl]; ring, abs_mul, abs_of_nonneg hps]
    have a0 := abs_nonneg (1 - l)
    have : |1 - l| * w ≤ f / 2 := (mul_le_mul_of_nonneg_left hw a0).trans (by rw [← e2]; exact hr.trans hg)
    have b0 : 0 ≤ |1 - l| * w := mul_nonneg a0 hw0
    rw [hp, mul_left_comm]; nlinarith
  have h4 : η * (l * (x - p * y)) ≤ η := by
    refine mul_le_of_le_one_right hη0 (le_trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hd) hl0) hlp)
  have h5 : p * y ≤ p * y' + ε := by nlinarith
  have h6 := h1.trans (le_min h2 h3)
  rw [e]; nlinarith

/-- The mean of `φ` at a failing view with the entry `σ`. -/
def atFailing (n : ℕ) (σ : Option Sig) : ℝ≥0∞ :=
  mean (law (failing (fixedHash H) (image A s) mu n)) fun v => φ ((v, none), σ)
/-- The part of the real attempt's mean that lies on accepted attempts, and the part on rejected ones. -/
def onAccept : ℝ≥0∞ := mean (law (attempt (fixedHash H) A s d mu)) fun r => if r.2.isSome then φ r else 0
def onReject : ℝ≥0∞ := mean (law (attempt (fixedHash H) A s d mu)) fun r => if r.2.isSome then 0 else φ r
/-- The mean of `φ` over the answers that fit. -/
def onFit (o : Option Sig) : ℝ≥0∞ := o.elim 0 fun σ =>
  mean (law (fit (fixedHash H) A (image A s) σ)) fun x => x.elim 0 fun x => φ (x, some σ)
/-- The chance that an answer is missing or does not fit. -/
def noFit (o : Option Sig) : ℝ≥0∞ := o.elim 1 fun σ =>
  mean (law (fit (fixedHash H) A (image A s) σ)) fun x => x.elim 1 fun _ => 0

theorem real_eq : mean (law (attempt (fixedHash H) A s d mu)) φ = onAccept H A s d mu φ + onReject H A s d mu φ := by
  rw [onAccept, onReject, ← mean_add]
  exact congrArg _ (funext fun r => by split_ifs <;> simp)

theorem mean_attempt (ψ : Shown × Option Sig → ℝ≥0∞) : mean (law (attempt (fixedHash H) A s d mu)) ψ =
    mean masks fun m => mean (law (view (fixedHash H) A s (maskSample A m) d mu)) fun x =>
      if Passes (image A s) x.2.2 x.1 then ψ ((x.1, some m.1), some (signature A (image A s) x.2.1 x.2.2 x.1 m.1))
      else ψ ((x.1, none), none) := by
  unfold attempt
  rw [law_bind, law_sample, mean_bind]
  refine congrArg _ (funext fun m => ?_)
  rw [law_bind, mean_bind]
  refine congrArg _ (funext fun x => ?_)
  obtain ⟨v, ct, c⟩ := x
  dsimp only
  rw [law_pure, mean_pure]; split_ifs <;> rfl

theorem mean_probe (b : Vec 6 Fq) : mean (probe H A s b d mu) φ = mean (law (view (fixedHash H) A s b d mu)) fun x =>
    if Passes (image A s) x.2.2 x.1 then atFailing H A s mu φ 127 none else φ ((x.1, none), none) := by
  unfold probe
  rw [law_bind, mean_bind]
  refine congrArg _ (funext fun x => ?_)
  obtain ⟨v, ct, c⟩ := x
  dsimp only
  split_ifs
  · rw [law_bind, mean_bind]; simp only [law_pure, mean_pure]; rfl
  · rw [law_bind, law_pure, PMF.pure_bind, law_pure, mean_pure]

theorem true_eq : mean (masks.bind fun m => probe H A s (maskSample A m) d mu) φ =
    onAccept H A s d mu (fun _ => 1) * atFailing H A s mu φ 127 none + onReject H A s d mu φ := by
  rw [onAccept, onReject, mean_attempt, mean_attempt, mean_bind, ← mean_mul_const, ← mean_add]
  refine congrArg _ (funext fun m => ?_)
  rw [mean_probe, ← mean_mul_const, ← mean_add]
  exact congrArg _ (funext fun x => by split_ifs <;> simp_all)

theorem flat_eq (hu : UniformView) (hf : FailStep) (e : Vec 6 Fq) :
    mean ((unif _).bind fun b => probe H A s (b + e) d mu) φ = atFailing H A s mu φ 128 none := by
  have := congrArg (mean · fun x : View × Bytes × (Fin 256 → ℤ) =>
    if Passes (image A s) x.2.2 x.1 then atFailing H A s mu φ 127 none else φ ((x.1, none), none)) (hu H A s e d mu)
  rw [mean_bind, mean_map] at this
  rw [mean_bind]
  refine (mean_congr _ fun b _ => mean_probe H A s d mu φ (b + e)).trans ?_
  rw [this]
  conv_rhs => rw [atFailing, ← hf, mean_bind]
  refine mean_congr _ fun v _ => ?_
  dsimp only
  split_ifs
  · rfl
  · exact (mean_pure v fun v => φ ((v, none), none)).symm

theorem mean_option {α : Type} (p : PMF (Option α)) (ψ : Option α → ℝ≥0∞) :
    mean p ψ = p none * ψ none + ∑' a, p (some a) * ψ (some a) := by
  unfold mean
  rw [← (Equiv.optionEquivSumPUnit.{0} α).symm.tsum_eq, Summable.tsum_sum ENNReal.summable ENNReal.summable, add_comm]
  simp

theorem accept_eq (ho : OneMass) (hs : Short s) :
    onAccept H A s d mu φ = .ofReal kappa * mean (pass H A s mu) (onFit H A s φ) := by
  rw [mean_option, onAccept]
  simp only [onFit, Option.elim_none, Option.elim_some, mul_zero, zero_add, mean_option]
  unfold mean
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  rw [← (Equiv.optionEquivSumPUnit.{0} Sig).symm.tsum_eq, Summable.tsum_sum ENNReal.summable ENNReal.summable]
  simp only [Equiv.optionEquivSumPUnit_symm_inl, Equiv.optionEquivSumPUnit_symm_inr, Option.isSome_some, Option.isSome_none,
    if_true, Bool.false_eq_true, if_false, mul_zero, tsum_zero, add_zero, ho H A s d mu _ _ hs, ← ENNReal.tsum_mul_left,
    mul_assoc]

theorem fit_add (o : Option Sig) : onFit H A s (fun _ => 1) o + noFit H A s o = 1 := by
  cases o with
  | none => simp [onFit, noFit]
  | some σ =>
    simp only [onFit, noFit, Option.elim_some]
    rw [← mean_add, ← mean_const (law (fit (fixedHash H) A (image A s) σ)) 1]
    exact congrArg _ (funext fun x => by cases x <;> simp)

/-- What follows an answer of the signer. -/
def afterAnswer (o : Option Sig) : ℝ≥0∞ := mean (law (o.elim (pure none) (fit (fixedHash H) A (image A s)))) fun x =>
  x.elim (atFailing H A s mu φ 128 o) fun x => φ (x, o)

theorem own_eq : mean (own H L A s mu) φ = mean (law (asks (fixedHash H) L (image A s) mu)) fun b =>
    if b then mean (law (firstSome (Stock.attempt (fixedHash H) 55 A s mu) L)) (afterAnswer H A s mu φ)
    else atFailing H A s mu φ 128 none := by
  have tail (o : Option Sig) : mean (law (do
      let shown ← o.elim (pure none) (fit (fixedHash H) A (image A s))
      pure (← shown.elim ((·, none) <$> failing (fixedHash H) (image A s) mu 128) pure, o) : Closed _)) φ =
      afterAnswer H A s mu φ o := by
    rw [law_bind, mean_bind]
    refine congrArg _ (funext fun x => ?_)
    rw [law_bind, mean_bind]
    simp only [law_pure, mean_pure]
    cases x with
    | none => rw [Option.elim_none, law_map, mean_map]; rfl
    | some x => rw [Option.elim_some, law_pure, mean_pure]; rfl
  unfold own simulated
  rw [law_bind, mean_bind]
  refine congrArg _ (funext fun b => ?_)
  split_ifs
  · rw [law_bind, mean_bind]; exact congrArg _ (funext tail)
  · refine (tail none).trans ?_
    rw [afterAnswer, Option.elim_none, law_pure, mean_pure]; rfl

theorem after_ge {g : View → Sig → ℝ≥0∞} (hg : ∀ v σ, φ ((v, none), none) ≤ φ ((v, none), some σ) + g v σ) (o : Option Sig) :
    onFit H A s φ o + noFit H A s o * atFailing H A s mu φ 128 none ≤ afterAnswer H A s mu φ o +
      o.elim 0 fun σ => mean (law (failing (fixedHash H) (image A s) mu 128)) (g · σ) := by
  cases o with
  | none => simp [onFit, noFit, afterAnswer, law_pure]
  | some σ =>
    simp only [onFit, noFit, afterAnswer, Option.elim_some]
    rw [← mean_mul_const, ← mean_add, ← mean_add_const]
    refine mean_mono _ fun x _ => ?_
    cases x with
    | none =>
      simp only [Option.elim_none, zero_add, one_mul, atFailing, ← mean_add]
      exact mean_mono _ fun v _ => hg v σ
    | some x => simp
end Gyre.Online
