import Gyre.Online.Proof.Step
import Gyre.Online.Proof.RateLoop
import Gyre.Online.Proof.RateGap
import Gyre.Online.Proof.RateCount
import Gyre.Online.Proof.LawCount
/-! # One call of the stock signer for each attempt, for any circuit whose accepted attempts are stock passes that fit -/
noncomputable section
namespace Gyre.Online
open Classical Common.Regularity
open Finset hiding image
open Common hiding law
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-! The lemma below reads of a circuit only three things: the law of an attempt's outcome, how a stock signature is fitted
into an accepted outcome (`fitK`), and a law of failing outcomes that the simulation shows (`fail`). If accepted outcomes
have `κ` times the chance of a stock pass that signs and fits, then the simulation shows accepted outcomes with their real
law and nearly their real chance, at one call of the signer. How the rejected outcomes compare with `fail` is left to each
circuit: Gyre's short masks pay one MLWE term, and wide masks pay a statistical term. -/

section Generic
variable {Sh : Type} (H : Bytes → Out) (L : ℕ) (A : Mat) (s : Pair) (mu : Bytes) (fitK : Sig → Closed (Option Sh))
  (fail : Closed Sh)

/-- The simulated attempt: ask the signer at most once, show its answer if it fits, and else a failing outcome. The
second part is the signer's answer, shown or not. -/
def callOnce : PMF (Sh × Option Sig) := law (do
  let σ ← if ← asks (fixedHash H) L (image A s) mu then firstSome (Stock.attempt (fixedHash H) 55 A s mu) L
    else pure none
  let shown ← σ.elim (pure none) fitK
  pure (← shown.elim fail pure, σ))

/-- The accepted part of a law of outcomes, weighed by `φ`. -/
def acceptedBy (att : PMF (Sh × Option Sig)) (φ : Sh × Option Sig → ℝ≥0∞) : ℝ≥0∞ :=
  mean att fun r => if r.2.isSome then φ r else 0

/-- The claim: the accepted part of the real attempt, with the failing law on the rest, is at most the simulated attempt,
up to `min(1, 7/4 fine A) + 2^-300` and the chance that a discarded answer of the signer is the forgery. -/
def OneCallBound : Prop := ∀ (att : PMF (Sh × Option Sig)) (φ : Sh × Option Sig → ℝ≥0∞) (g : Sh → Sig → ℝ≥0∞)
    (G : ℝ≥0∞), Short s → 6 ≤ L →
  (∀ x σ, att (x, some σ) = .ofReal kappa * (pass H A s mu (some σ) * law (fitK σ) (some x))) →
  (∀ r, φ r ≤ 1) → (∀ x σ, φ (x, none) ≤ φ (x, some σ) + g x σ) → (∀ x, ∑' σ, g x σ ≤ G) →
  acceptedBy att φ + (1 - acceptedBy att fun _ => 1) * mean (law fail) (fun x => φ (x, none)) ≤
    mean (callOnce H L A s mu fitK fail) φ + .ofReal (min 1 (7 / 4 * fine A) + 1 / 2 ^ 300) + G * (L * 2⁻¹ ^ 25600)

/-- What follows an answer. -/
def afterK (φ : Sh × Option Sig → ℝ≥0∞) (o : Option Sig) : ℝ≥0∞ :=
  mean (law (o.elim (pure none) fitK)) fun x => x.elim (mean (law fail) fun y => φ (y, o)) fun x => φ (x, o)
def fitPart (φ : Sh × Option Sig → ℝ≥0∞) (o : Option Sig) : ℝ≥0∞ :=
  o.elim 0 fun σ => mean (law (fitK σ)) fun x => x.elim 0 fun x => φ (x, some σ)
def noFitK (o : Option Sig) : ℝ≥0∞ := o.elim 1 fun σ => mean (law (fitK σ)) fun x => x.elim 1 fun _ => 0

theorem callOnce_eq (φ : Sh × Option Sig → ℝ≥0∞) : mean (callOnce H L A s mu fitK fail) φ =
    mean (law (asks (fixedHash H) L (image A s) mu)) fun b =>
      if b then mean (law (firstSome (Stock.attempt (fixedHash H) 55 A s mu) L)) (afterK fitK fail φ)
      else afterK fitK fail φ none := by
  have tail (o : Option Sig) : mean (law (do
      let shown ← o.elim (pure none) fitK
      pure (← shown.elim fail pure, o) : Closed _)) φ = afterK fitK fail φ o := by
    rw [law_bind, mean_bind]
    refine congrArg _ (funext fun x => ?_)
    rw [law_bind, mean_bind]
    cases x with
    | none =>
      simp only [Option.elim_none]
      exact congrArg _ (funext fun y => by rw [law_pure, mean_pure])
    | some x => simp only [Option.elim_some]; rw [law_pure, mean_pure, law_pure, mean_pure]
  unfold callOnce
  rw [law_bind, mean_bind]
  refine congrArg _ (funext fun b => ?_)
  dsimp only
  split_ifs
  · rw [law_bind, mean_bind]; exact congrArg _ (funext tail)
  · rw [law_bind, law_pure, PMF.pure_bind]; exact tail none

theorem afterK_ge {φ : Sh × Option Sig → ℝ≥0∞} {g : Sh → Sig → ℝ≥0∞}
    (hg : ∀ x σ, φ (x, none) ≤ φ (x, some σ) + g x σ) (o : Option Sig) :
    fitPart fitK φ o + noFitK fitK o * mean (law fail) (fun y => φ (y, none)) ≤ afterK fitK fail φ o +
      o.elim 0 fun σ => mean (law fail) (g · σ) := by
  cases o with
  | none => simp [fitPart, noFitK, afterK]
  | some σ =>
    simp only [fitPart, noFitK, afterK, Option.elim_some]
    rw [← mean_mul_const, ← mean_add, ← mean_add_const]
    refine mean_mono _ fun x _ => ?_
    cases x with
    | none =>
      simp only [Option.elim_none, zero_add, one_mul, ← mean_add]
      exact mean_mono _ fun v _ => hg v σ
    | some x => simp

theorem fitK_add (o : Option Sig) : fitPart fitK (fun _ => 1) o + noFitK fitK o = 1 := by
  cases o with
  | none => simp [fitPart, noFitK]
  | some σ =>
    simp only [fitPart, noFitK, Option.elim_some]
    rw [← mean_add]
    exact (mean_congr _ fun x _ => by cases x <;> simp).trans (mean_const _ _)

theorem accepted_eq {att : PMF (Sh × Option Sig)}
    (h : ∀ x σ, att (x, some σ) = .ofReal kappa * (pass H A s mu (some σ) * law (fitK σ) (some x)))
    (φ : Sh × Option Sig → ℝ≥0∞) : acceptedBy att φ = .ofReal kappa * mean (pass H A s mu) (fitPart fitK φ) := by
  rw [mean_option, acceptedBy]
  simp only [fitPart, Option.elim_none, Option.elim_some, mul_zero, zero_add, mean_option]
  unfold Common.mean
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  rw [← (Equiv.optionEquivSumPUnit.{0} Sig).symm.tsum_eq, Summable.tsum_sum ENNReal.summable ENNReal.summable]
  simp only [Equiv.optionEquivSumPUnit_symm_inl, Equiv.optionEquivSumPUnit_symm_inr, Option.isSome_some,
    Option.isSome_none, if_true, Bool.false_eq_true, if_false, mul_zero, tsum_zero, add_zero, h,
    ← ENNReal.tsum_mul_left, mul_assoc]
/-- From the real inequality back to the extended reals, with the failing law on the rest. -/
theorem glue' {X Y P π πF W N c w x' : ℝ≥0∞} {κ η S ℓ : ℝ} (hX1 : X ≤ P) (hY1 : Y ≤ 1) (hP1 : P ≤ 1)
    (hπ : π + πF = 1) (hW : W = c * x') (hXe : X = .ofReal κ * x') (hcfin : c ≠ ⊤) (hx'fin : x' ≠ ⊤)
    (hN : N.toReal = 1 - c.toReal * w.toReal) (hNfin : N ≠ ⊤) (hπe : π.toReal = (1 - η) * κ / S) (hκ : 0 < κ)
    (key : X.toReal + Y.toReal ≤ (1 - η) * κ / S * (c.toReal * (X.toReal / κ) + (1 - c.toReal * w.toReal) * Y.toReal) +
      (1 - (1 - η) * κ / S) * Y.toReal + P.toReal * Y.toReal + ℓ) (hℓ : 0 ≤ ℓ) :
    X + (1 - P) * Y ≤ π * (W + N * Y) + πF * Y + .ofReal ℓ := by
  have f1 : π ≠ ⊤ := le_one_ne_top (hπ ▸ le_self_add)
  have f2 : πF ≠ ⊤ := le_one_ne_top (hπ ▸ le_add_self)
  have fW : W ≠ ⊤ := hW ▸ ENNReal.mul_ne_top hcfin hx'fin
  have fY := le_one_ne_top hY1
  have fP := le_one_ne_top hP1
  have fA : π * (W + N * Y) ≠ ⊤ := ENNReal.mul_ne_top f1 (ENNReal.add_ne_top.2 ⟨fW, ENNReal.mul_ne_top hNfin fY⟩)
  have fB : πF * Y ≠ ⊤ := ENNReal.mul_ne_top f2 fY
  have f1P : 1 - P ≠ ⊤ := ENNReal.sub_ne_top ENNReal.one_ne_top
  have hF : π.toReal + πF.toReal = 1 := by rw [← ENNReal.toReal_add f1 f2, hπ, ENNReal.toReal_one]
  have hWr : W.toReal = c.toReal * (X.toReal / κ) := by
    rw [hW, hXe, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hκ.le]; field_simp
  refine (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.2 ⟨le_one_ne_top (hX1.trans hP1), ENNReal.mul_ne_top f1P fY⟩)
    (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨fA, fB⟩, ENNReal.ofReal_ne_top⟩)).1 ?_
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨fA, fB⟩) ENNReal.ofReal_ne_top, ENNReal.toReal_add fA fB,
    ENNReal.toReal_ofReal hℓ, ENNReal.toReal_add (le_one_ne_top (hX1.trans hP1)) (ENNReal.mul_ne_top f1P fY),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_sub_of_le hP1 ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_add fW (ENNReal.mul_ne_top hNfin fY), ENNReal.toReal_mul, hWr, hN, hπe]
  have : πF.toReal = 1 - (1 - η) * κ / S := by linarith
  rw [this]; nlinarith

theorem oneCall : OneCallBound H L A s mu fitK fail := by
  intro att φ g G hs hL hatt h1 hg hG
  rw [callOnce_eq, mean_prop]
  simp only [if_pos trivial, if_neg not_false]
  have hnone : afterK fitK fail φ none = mean (law fail) fun x => φ (x, none) := by
    simp only [afterK, Option.elim_none]; rw [law_pure, mean_pure]; rfl
  rw [hnone]
  set t := image A s
  set X := acceptedBy att φ
  set P := acceptedBy att fun _ => 1
  set Y := mean (law fail) fun x => φ (x, none)
  set Sg := law (firstSome (Stock.attempt (fixedHash H) 55 A s mu) L)
  set π := law (asks (fixedHash H) L t mu) True
  set πF := law (asks (fixedHash H) L t mu) False
  set Wφ := mean Sg (fitPart fitK φ)
  set W1 := mean Sg (fitPart fitK fun _ => 1)
  set Nf := mean Sg (noFitK fitK)
  set w := mean (pass H A s mu) (fitPart fitK fun _ => 1)
  set x' := mean (pass H A s mu) (fitPart fitK φ)
  set c := ∑ i ∈ range L, pass H A s mu none ^ i
  have fin := fun {x : ℝ≥0∞} (h : x ≤ 1) => le_one_ne_top h
  have hfit1 (ψ : Sh × Option Sig → ℝ≥0∞) (hψ : ∀ r, ψ r ≤ 1) (o : Option Sig) : fitPart fitK ψ o ≤ 1 := by
    cases o <;> simp only [fitPart, Option.elim_none, Option.elim_some, zero_le]
    exact mean_le_one _ fun x => by cases x <;> simp [hψ]
  have hX : X ≤ P := mean_mono _ fun r _ => by split_ifs <;> simp [h1]
  have hP1 : P ≤ 1 := mean_le_one _ fun r => by split_ifs <;> simp
  have hY1 : Y ≤ 1 := mean_le_one _ fun v => h1 _
  have hXe : X = .ofReal kappa * x' := accepted_eq H A s mu fitK hatt φ
  have hPe : P = .ofReal kappa * w := accepted_eq H A s mu fitK hatt _
  have hSg (ψ : Option Sig → ℝ≥0∞) (h0 : ψ none = 0) : mean Sg ψ = c * mean (pass H A s mu) ψ := by
    rw [mean_option, mean_option, h0, mul_zero, zero_add, mul_zero, zero_add, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun σ => by rw [show Sg (some σ) = _ from (firstLaw _ _ L).2 σ, mul_assoc]; rfl
  have hWφ : Wφ = c * x' := hSg _ rfl
  have hW1 : W1 = c * w := hSg _ rfl
  have hWN : W1 + Nf = 1 := by
    rw [← mean_add]; exact (mean_congr _ fun o _ => fitK_add fitK o).trans (mean_const _ _)
  have hw : w + pass H A s mu none ≤ 1 := by
    calc w + pass H A s mu none = mean (pass H A s mu) fun o => fitPart fitK (fun _ => 1) o + ind (o = none) := by
          rw [mean_add, mean_ind_eq]
      _ ≤ mean (pass H A s mu) fun _ => 1 := mean_mono _ fun o _ => by
          cases o with
          | none => simp [fitPart]
          | some σ => simp only [ind_neg (Option.some_ne_none σ), add_zero]; exact hfit1 _ (fun _ => le_rfl) _
      _ = 1 := mean_const _ _
  have hM : Wφ + Nf * Y ≤ mean Sg (afterK fitK fail φ) + G * (L * 2⁻¹ ^ 25600) := by
    calc Wφ + Nf * Y = mean Sg fun o => fitPart fitK φ o + noFitK fitK o * Y := by rw [mean_add, mean_mul_const]
      _ ≤ mean Sg fun o => afterK fitK fail φ o + o.elim 0 fun σ => mean (law fail) (g · σ) :=
          mean_mono _ fun o _ => afterK_ge fitK fail hg o
      _ ≤ _ := by
          rw [mean_add]
          refine add_le_add le_rfl (discarded firstLaw passMass H L A s mu (fun σ => mean (law fail) (g · σ)) G ?_)
          rw [tsum_mean]; exact mean_le _ fun v _ => hG v
  obtain ⟨hκS, η, hη0, hη1, hπe⟩ := asksLaw H t mu L hL
  have hk := kappaRange
  have hk0 : 0 < kappa := by linarith [hk.1]
  have hc1 : c * w ≤ 1 := hW1 ▸ mean_le_one _ fun o => hfit1 _ (fun _ => le_rfl) o
  have hcfin : c ≠ ⊤ := ENNReal.sum_ne_top.2 fun i _ => ENNReal.pow_ne_top (fin (PMF.coe_le_one _ _))
  have hπ1 : π ≤ 1 := PMF.coe_le_one _ _
  have hx'fin : x' ≠ ⊤ := fin (mean_le_one _ fun o => hfit1 _ h1 o)
  have hwfin : w ≠ ⊤ := fin (le_trans le_self_add hw)
  have hwps : w.toReal ≤ signRate H A s mu := by
    have := ENNReal.toReal_mono (by simp) hw
    rw [ENNReal.toReal_add hwfin (fin (PMF.coe_le_one _ _)), ENNReal.toReal_one] at this
    unfold signRate; linarith
  have hr : |signRate H A s mu - signRate H A s mu * c.toReal / geo L (simRate H t mu)| ≤
      |signRate H A s mu - simRate H t mu| := by
    have hc : c.toReal = geo L (signRate H A s mu) := by
      rw [ENNReal.toReal_sum fun i _ => ENNReal.pow_ne_top (fin (PMF.coe_le_one _ _))]
      exact sum_congr rfl fun i _ => by rw [ENNReal.toReal_pow, signRate]; ring
    have hp0 : 0 ≤ signRate H A s mu := le_trans ENNReal.toReal_nonneg hwps
    have hp1 : signRate H A s mu ≤ 1 := by
      unfold signRate; linarith [(ENNReal.toReal_nonneg : 0 ≤ (pass H A s mu none).toReal)]
    rw [hc]
    exact ratio L _ _ (by omega) hp0 hp1 simRate_nonneg
      (ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact mean_le_one _ fun _ => ind_le_one _))
  have key := step_arith (x := X.toReal) (p := P.toReal) (y := Y.toReal) (y' := Y.toReal) (w := w.toReal) (κ := kappa)
    (c := c.toReal) (S := geo L (simRate H t mu)) (η := η) (ε := 0) (ps := signRate H A s mu)
    (a := simRate H t mu) (f := fine A) ENNReal.toReal_nonneg (ENNReal.toReal_mono (fin hP1) hX) ENNReal.toReal_nonneg
    (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hY1)) (by linarith) le_rfl
    (by rw [hPe, ENNReal.toReal_mul, ENNReal.toReal_ofReal hk0.le])
    (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hP1)) ENNReal.toReal_nonneg hwps ENNReal.toReal_nonneg
    (by rw [← ENNReal.toReal_mul]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hc1)) hk.1 hk.2 hκS
    hη0 hr (gapHolds H A s mu hs)
  have hNf : Nf.toReal = 1 - c.toReal * w.toReal := by
    have := congrArg ENNReal.toReal hWN
    rw [ENNReal.toReal_add (fin (hWN ▸ le_self_add)) (fin (hWN ▸ le_add_self)), hW1, ENNReal.toReal_mul,
      ENNReal.toReal_one] at this; linarith
  have hf0 : 0 ≤ fine A := by
    have := gapHolds H A s mu hs; linarith [abs_nonneg (signRate H A s mu - simRate H t mu)]
  have hπ' : π + πF = 1 := prop_total _
  have hπe' : π.toReal = (1 - η) * kappa / geo L (simRate H t mu) := hπe
  clear_value X P Y Sg π πF Wφ W1 Nf w x' c
  have main := glue' hX hY1 hP1 hπ' hWφ hXe hcfin hx'fin hNf (fin (hWN ▸ le_add_self)) hπe' hk0
    (key.trans (by rw [add_zero]; exact add_le_add le_rfl (add_le_add le_rfl hη1))) (add_nonneg (le_min zero_le_one (by linarith)) (div_nonneg zero_le_one (pow_nonneg zero_le_two _)))
  generalize G * ((L : ℝ≥0∞) * 2⁻¹ ^ 25600) = K at *
  generalize Common.mean Sg (afterK fitK fail φ) = Mv at *
  have hMe : π * (Wφ + Nf * Y) ≤ π * Mv + K :=
    (mul_le_mul' le_rfl hM).trans (by rw [mul_add]; exact add_le_add le_rfl (mul_le_of_le_one_left' hπ1))
  calc X + (1 - P) * Y ≤ π * (Wφ + Nf * Y) + πF * Y + .ofReal (min 1 (7 / 4 * fine A) + 1 / 2 ^ 300) := main
    _ ≤ π * Mv + K + πF * Y + .ofReal (min 1 (7 / 4 * fine A) + 1 / 2 ^ 300) :=
        add_le_add (add_le_add hMe le_rfl) le_rfl
    _ = _ := by ring
end Generic
end Gyre.Online
