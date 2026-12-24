import Wrapped.Proof.Hybrid
import Gyre.Online.Proof.OneCall
/-! # One attempt of the hybrid, for any preprocessing with the properties

At one attempt, the true answer and the probe on a uniform sample are compared with the simulated answer and the probe on
the true masks, as in Gyre's step. The true attempt's accepted outcomes are stock passes that fit (`Fit`), so Gyre's one
call of the stock signer shows them with their law. On a uniform sample the view is uniform (`Uniform`), and the probe then
shows the first failing view among 128, which the simulated attempt shows when it has no signature. On the true masks the
probe shows the rejected outcomes as they are (`Masks`) and the first failing view among 127 in place of an accepted one;
a uniform view passes with chance under `19/100` (`Rare`), so the two failing views are within `2^-300` of each other. -/
noncomputable section
namespace Wrapped
open Classical Finset Function Common.Regularity
open Common hiding law
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

namespace Prep
variable (P : Prep)

/-! ## The answers at one attempt -/
section Answers
variable (H : Bytes → Out)
/-- The simulated answer, with the key's own stock signer. -/
def simAns (L : ℕ) (a : Rho × Mat) (s : Pair) : P.Ans := fun _ k g x msg mu => do
  let r ← P.simulated H L a.2 (image a.2 s) k g x (Stock.sign (fixedHash H) 55 L a s msg) mu
  pure (r.1, r.2, false)
/-- The answer of a probe on the value `b`. -/
def probeAns (A : Mat) (s : Pair) (b : Vec 6 Fq) : P.Ans := fun _ k g x _ mu => P.probe H A s k g x mu b
end Answers

/-! ## Failing views -/
section Failing
variable (H : Bytes → Out) (k : P.Kn) (g : P.Pub) (t : Vec 6 Fq) (mu : Bytes)

/-- A uniform view, replaced by the first failing one among `n` if it passes, is the first failing one among `n + 1`. -/
theorem failStep (n : ℕ) :
    ((unif P.View).bind fun v => if P.Passes k g t (chal H mu (P.high v)) v then law (P.failing H k g t mu n : Gyre.Online.Closed _)
      else PMF.pure v) = law (P.failing H k g t mu (n + 1) : Gyre.Online.Closed _) := by
  rw [failing, failing, firstSome, Gyre.Online.law_map, Gyre.Online.law_map, Gyre.Online.law_bind,
    Gyre.Online.law_bind, Gyre.Online.law_sample, PMF.bind_bind, PMF.map_bind]
  refine congrArg _ (funext fun v => ?_)
  simp only [Gyre.Online.law_pure, PMF.pure_bind]
  split_ifs
  · rfl
  · simp only [Option.elim_some, Gyre.Online.law_pure, PMF.pure_map, Option.getD_some]

/-- The chance that a uniform view passes, with its challenge from its high bits. -/
def viewRate : ℝ≥0∞ := mean (unif P.View) fun v => ind (P.Passes k g t (chal H mu (P.high v)) v)

theorem failing_succ (φ : P.View → ℝ≥0∞) (n : ℕ) :
    mean (law (P.failing H k g t mu (n + 1) : Gyre.Online.Closed _)) φ = mean (unif P.View) fun v =>
      if P.Passes k g t (chal H mu (P.high v)) v then mean (law (P.failing H k g t mu n : Gyre.Online.Closed _)) φ else φ v := by
  rw [← failStep, mean_bind]
  refine congrArg _ (funext fun v => ?_)
  split_ifs
  · rfl
  · exact mean_pure _ _

theorem failing_near {φ : P.View → ℝ≥0∞} (hφ : ∀ v, φ v ≤ 1) (n : ℕ) :
    mean (law (P.failing H k g t mu (n + 1) : Gyre.Online.Closed _)) φ ≤
      mean (law (P.failing H k g t mu n : Gyre.Online.Closed _)) φ + P.viewRate H k g t mu ^ n := by
  induction n with
  | zero => exact (mean_le_one _ hφ).trans (by rw [pow_zero]; exact le_add_self)
  | succ n ih =>
    rw [pow_succ']
    generalize P.viewRate H k g t mu ^ n = e at ih ⊢
    rw [P.failing_succ H k g t mu φ (n + 1)]
    conv_rhs => rw [P.failing_succ H k g t mu φ n, viewRate, ← mean_mul_const, ← mean_add]
    refine mean_mono _ fun v _ => ?_
    split_ifs with h
    · rw [ind_pos h, one_mul]; exact ih
    · exact le_self_add

theorem viewRate_le (hr : P.Rare) : P.viewRate H k g t mu ≤ .ofReal (19 / 100) := by
  rw [viewRate, mean_ind]
  refine (hr k g t fun v => chal H mu (P.high v)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

set_option exponentiation.threshold 400 in
theorem failNear (hr : P.Rare) {φ : P.View → ℝ≥0∞} (hφ : ∀ v, φ v ≤ 1) :
    mean (law (P.failing H k g t mu 128 : Gyre.Online.Closed _)) φ ≤
      mean (law (P.failing H k g t mu 127 : Gyre.Online.Closed _)) φ + 2⁻¹ ^ 300 := by
  refine (P.failing_near H k g t mu hφ 127).trans (add_le_add le_rfl ((pow_le_pow_left' (P.viewRate_le H k g t mu hr) 127).trans ?_))
  have e : (2⁻¹ : ℝ≥0∞) = .ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos two_pos]; simp
  rw [e, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
end Failing
end Prep

namespace Prep
variable (P : Prep)

/-! ## The four answers -/
section Four
variable (H : Bytes → Out) (ψ : (P.View × Option P.Rel) × Bool → ℝ≥0∞)

theorem mean_true (A : Mat) (s : Pair) (j : ℕ) (k : P.Kn) (g : P.Pub) (x : P.Arg) (msg mu : Bytes) :
    mean (law (P.trueAnswer H A s j k g x msg mu)) (fun r => ψ (r.1, r.2.2)) =
      mean (P.real H A s k g x mu) fun r => ψ (r.1, false) := by
  rw [trueAnswer, Gyre.Online.law_bind, Gyre.Online.law_sample, mean_bind]
  refine congrArg _ (funext fun r => ?_)
  rw [Gyre.Online.law_pure, mean_pure]

theorem law_simulated (L : ℕ) (a : Rho × Mat) (s : Pair) (k : P.Kn) (g : P.Pub) (x : P.Arg) (msg : Bytes) :
    law (P.simulated H L a.2 (image a.2 s) k g x (Stock.sign (fixedHash H) 55 L a s msg)
        (Gyre.Online.muOf H (PK.of a (image a.2 s)) msg) : Gyre.Online.Closed _) =
      Gyre.Online.callOnce H L a.2 s (Gyre.Online.muOf H (PK.of a (image a.2 s)) msg)
        (fun σ => sample (P.fit H a.2 (image a.2 s) k g x σ))
        ((·, none) <$> P.failing H k g (image a.2 s) (Gyre.Online.muOf H (PK.of a (image a.2 s)) msg) 128) := rfl

theorem mean_sim (L : ℕ) (a : Rho × Mat) (s : Pair) (j : ℕ) (k : P.Kn) (g : P.Pub) (x : P.Arg) (msg : Bytes) :
    mean (law (P.simAns H L a s j k g x msg (Gyre.Online.muOf H (PK.of a (image a.2 s)) msg))) (fun r => ψ (r.1, r.2.2)) =
      mean (Gyre.Online.callOnce H L a.2 s (Gyre.Online.muOf H (PK.of a (image a.2 s)) msg)
        (fun σ => sample (P.fit H a.2 (image a.2 s) k g x σ))
        ((·, none) <$> P.failing H k g (image a.2 s) (Gyre.Online.muOf H (PK.of a (image a.2 s)) msg) 128))
        fun r => ψ (r.1, false) := by
  rw [simAns, Gyre.Online.law_bind, mean_bind, law_simulated]
  refine congrArg _ (funext fun r => ?_)
  rw [Gyre.Online.law_pure, mean_pure]

/-- The value of a view at the probe: the first failing view among 127 if it passes, else the view itself. -/
def atProbe (k : P.Kn) (g : P.Pub) (t : Vec 6 Fq) (mu : Bytes) (v : P.View) : ℝ≥0∞ :=
  if P.Passes k g t (chal H mu (P.high v)) v then
    mean (law (P.failing H k g t mu 127 : Gyre.Online.Closed _)) (fun v' => ψ ((v', none), false))
  else ψ ((v, none), false)

theorem mean_probe (A : Mat) (s : Pair) (b : Vec 6 Fq) (j : ℕ) (k : P.Kn) (g : P.Pub) (x : P.Arg) (msg mu : Bytes) :
    mean (law (P.probeAns H A s b j k g x msg mu)) (fun r => ψ (r.1, r.2.2)) =
      mean (P.view H A s k g x mu b) (P.atProbe H ψ k g (image A s) mu) := by
  rw [probeAns, probe, Gyre.Online.law_bind, Gyre.Online.law_sample, mean_bind]
  refine congrArg _ (funext fun v => ?_)
  unfold atProbe
  split_ifs
  · rw [Gyre.Online.law_bind, mean_bind]; simp only [Gyre.Online.law_pure, mean_pure]
  · rw [Gyre.Online.law_bind, Gyre.Online.law_pure, PMF.pure_bind, Gyre.Online.law_pure, mean_pure]

theorem flat_eq (hu : P.Uniform) (A : Mat) (s : Pair) (j : ℕ) (k : P.Kn) (g : P.Pub) (x : P.Arg) (msg mu : Bytes) :
    mean (unif (Vec 6 Fq)) (fun b => mean (law (P.probeAns H A s b j k g x msg mu)) fun r => ψ (r.1, r.2.2)) =
      mean (law (P.failing H k g (image A s) mu 128 : Gyre.Online.Closed _)) fun v => ψ ((v, none), false) := by
  simp only [mean_probe]
  rw [← mean_bind, hu, show (128 : ℕ) = 127 + 1 from rfl, failing_succ]
  rfl

theorem true_eq (hm : P.Masks) (A : Mat) (s : Pair) (j : ℕ) (k : P.Kn) (g : P.Pub) (x : P.Arg) (msg mu : Bytes) :
    mean P.masks (fun e => mean (law (P.probeAns H A s (image A e) j k g x msg mu)) fun r => ψ (r.1, r.2.2)) =
      Gyre.Online.acceptedBy (P.real H A s k g x mu) (fun _ => 1) *
          mean (law (P.failing H k g (image A s) mu 127 : Gyre.Online.Closed _)) (fun v => ψ ((v, none), false)) +
        mean (P.real H A s k g x mu) (fun r => if r.2.isSome then 0 else ψ (r.1, false)) := by
  obtain ⟨h1, h2⟩ := hm H A s k g x mu
  have pull (f : P.View × Bool → ℝ≥0∞) : mean (P.real H A s k g x mu) (fun r => f (r.1.1, r.2.isSome)) =
      mean (P.masks.bind fun e => P.view H A s k g x mu (image A e))
        (fun v => f (v, decide (P.Passes k g (image A s) (chal H mu (P.high v)) v))) := by
    have := congrArg (mean · f) h1
    simpa only [mean_map] using this
  simp only [mean_probe]
  rw [← mean_bind]
  set Y := mean (law (P.failing H k g (image A s) mu 127 : Gyre.Online.Closed _)) fun v => ψ ((v, none), false)
  have ea : Gyre.Online.acceptedBy (P.real H A s k g x mu) (fun _ => 1) =
      mean (P.real H A s k g x mu) (fun r => (fun z : P.View × Bool => if z.2 then (1 : ℝ≥0∞) else 0) (r.1.1, r.2.isSome)) := rfl
  have er : mean (P.real H A s k g x mu) (fun r => if r.2.isSome then 0 else ψ (r.1, false)) =
      mean (P.real H A s k g x mu) (fun r =>
        (fun z : P.View × Bool => if z.2 then (0 : ℝ≥0∞) else ψ ((z.1, none), false)) (r.1.1, r.2.isSome)) := by
    refine mean_congr _ fun r hr => ?_
    dsimp only
    by_cases h : r.2.isSome = true
    · simp [h]
    · have hn : r.2 = none := by simpa using h
      have := h2 r hr hn
      simp only [h, if_false, Bool.false_eq_true]
      rw [show r.1 = (r.1.1, none) from Prod.ext rfl this]
  rw [ea, er, pull (fun z => if z.2 = true then (1 : ℝ≥0∞) else 0),
    pull (fun z => if z.2 = true then (0 : ℝ≥0∞) else ψ ((z.1, none), false)), ← mean_mul_const, ← mean_add]
  refine congrArg _ (funext fun v => ?_)
  unfold atProbe
  by_cases h : P.Passes k g (image A s) (chal H mu (P.high v)) v <;> simp [h] <;> rfl
end Four
end Prep

/-! ## The step -/

set_option exponentiation.threshold 400 in
theorem stepLoss_le (A : Mat) (hf : 0 ≤ fine A) :
    ENNReal.ofReal (min 1 (7 / 4 * fine A) + 1 / 2 ^ 300) + 2⁻¹ ^ 300 ≤ .ofReal (Gyre.Online.stepLoss A) := by
  have hm : 0 ≤ min 1 (7 / 4 * fine A) := le_min zero_le_one (mul_nonneg (by norm_num) hf)
  have e : (2⁻¹ : ℝ≥0∞) ^ 300 = .ofReal (1 / 2 ^ 300) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat, one_div, ENNReal.inv_pow]
  rw [e, ← ENNReal.ofReal_add (add_nonneg hm (by positivity)) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  unfold Gyre.Online.stepLoss
  have : (1 : ℝ) / 2 ^ 300 + 1 / 2 ^ 300 = 1 / 2 ^ 299 := by
    rw [← add_div, show (2 : ℝ) ^ 300 = 2 * 2 ^ 299 by rw [pow_succ']]; field_simp; norm_num
  linarith

namespace Prep
variable (P : Prep)

/-- **One attempt of the hybrid.** The true answer and the probe on a uniform sample are at most the simulated answer and
the probe on the true masks, up to Gyre's statistical term and `2^-299`, for every test of what the attempt shows. -/
theorem step (hm : P.Masks) (hu : P.Uniform) (hf : P.Fit) (hr : P.Rare) (H : Bytes → Out) (L : ℕ) (a : Rho × Mat)
    (s : Pair) (k : P.Kn) (g : P.Pub) (x : P.Arg) (msg : Bytes) (τ : ℕ) (ψ : (P.View × Option P.Rel) × Bool → ℝ≥0∞)
    (hs : Gyre.Online.Short s) (hL : 6 ≤ L) (hψ : ∀ z, ψ z ≤ 1) :
    let mu := Gyre.Online.muOf H (PK.of a (image a.2 s)) msg
    let onF (F : P.Ans) := mean (law (F τ k g x msg mu)) fun r => ψ (r.1, r.2.2)
    onF (P.trueAnswer H a.2 s) + mean (unif (Vec 6 Fq)) (fun b => onF (P.probeAns H a.2 s b)) ≤
      onF (P.simAns H L a s) + mean P.masks (fun e => onF (P.probeAns H a.2 s (image a.2 e))) +
        .ofReal (Gyre.Online.stepLoss a.2) := by
  intro mu onF
  simp only [onF]
  rw [mean_true, flat_eq P H ψ hu, mean_sim, true_eq P H ψ hm]
  set att := P.real H a.2 s k g x mu
  set fitK : Sig → Gyre.Online.Closed (Option (P.View × Option P.Rel)) := fun σ => sample (P.fit H a.2 (image a.2 s) k g x σ)
  set fail : Gyre.Online.Closed (P.View × Option P.Rel) := (·, none) <$> P.failing H k g (image a.2 s) mu 128
  set φ : (P.View × Option P.Rel) × Option Sig → ℝ≥0∞ := fun r => ψ (r.1, false) with hφ
  set Y := mean (law (P.failing H k g (image a.2 s) mu 128 : Gyre.Online.Closed _)) fun v => ψ ((v, none), false)
  set Y' := mean (law (P.failing H k g (image a.2 s) mu 127 : Gyre.Online.Closed _)) fun v => ψ ((v, none), false)
  set P1 := Gyre.Online.acceptedBy att fun _ => 1
  set rej := mean att fun r => if r.2.isSome then 0 else ψ (r.1, false)
  have mass (x' : P.View × Option P.Rel) (σ : Sig) : att (x', some σ) =
      .ofReal Gyre.Online.kappa * (Gyre.Online.pass H a.2 s mu (some σ) * law (fitK σ) (some x')) := by
    rw [hf H a.2 s k g x mu x' σ hs.1 hs.2, Gyre.Online.law_sample]; rfl
  have hc := Gyre.Online.oneCall H L a.2 s mu fitK fail att φ (fun _ _ => 0) 0 hs hL mass (fun r => hψ _)
    (fun x σ => by simp [hφ]) (fun x => by simp)
  have hfail : mean (law fail) (fun x => φ (x, none)) = Y := by
    rw [Gyre.Online.law_map, mean_map]
  rw [hfail, zero_mul, add_zero] at hc
  set C := mean (Gyre.Online.callOnce H L a.2 s mu fitK fail) φ
  have hsplit : mean att φ = Gyre.Online.acceptedBy att φ + rej := by
    rw [Gyre.Online.acceptedBy, ← mean_add]
    exact congrArg _ (funext fun r => by split_ifs <;> simp [hφ])
  have hP1 : P1 ≤ 1 := mean_le_one _ fun r => by split_ifs <;> simp
  have hY : Y = (1 - P1) * Y + P1 * Y := by rw [← add_mul, tsub_add_cancel_of_le hP1, one_mul]
  have hnear : Y ≤ Y' + 2⁻¹ ^ 300 := P.failNear H k g (image a.2 s) mu hr fun v => hψ _
  have hf0 : 0 ≤ fine a.2 := by
    have := Gyre.Online.gapHolds H a.2 s mu hs
    linarith [abs_nonneg (Gyre.Online.signRate H a.2 s mu - Gyre.Online.simRate H (image a.2 s) mu)]
  have hl := stepLoss_le a.2 hf0
  show mean att φ + Y ≤ C + (P1 * Y' + rej) + .ofReal (Gyre.Online.stepLoss a.2)
  calc mean att φ + Y = (Gyre.Online.acceptedBy att φ + (1 - P1) * Y) + rej + P1 * Y := by
        rw [hsplit]; conv_lhs => rw [hY]
        ring
    _ ≤ (C + .ofReal (min 1 (7 / 4 * fine a.2) + 1 / 2 ^ 300)) + rej + P1 * (Y' + 2⁻¹ ^ 300) :=
        add_le_add (add_le_add hc le_rfl) (mul_le_mul' le_rfl hnear)
    _ ≤ (C + .ofReal (min 1 (7 / 4 * fine a.2) + 1 / 2 ^ 300)) + rej + (P1 * Y' + 2⁻¹ ^ 300) := by
        rw [mul_add]
        exact add_le_add le_rfl (add_le_add le_rfl (mul_le_of_le_one_left' hP1))
    _ = C + (P1 * Y' + rej) + (.ofReal (min 1 (7 / 4 * fine a.2) + 1 / 2 ^ 300) + 2⁻¹ ^ 300) := by ring
    _ ≤ C + (P1 * Y' + rej) + .ofReal (Gyre.Online.stepLoss a.2) := add_le_add le_rfl hl
end Prep
end Wrapped
