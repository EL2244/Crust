import Gyre.Online.Proof.OneCall
/-! # One call of the stock signer, with the loss of discarded answers counted on failing outcomes alone

Gyre's `oneCall` bounds the chance that a discarded answer of the signer is the forgery by a bound on every outcome. The
simulation discards an answer only when it shows a failing outcome in its place, so a bound on the failing outcomes alone
suffices. The proof is Gyre's, with that one change. -/
noncomputable section
namespace Nunatak
open Classical Common.Regularity Gyre.Online
open Finset hiding image
open Common hiding law
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

theorem oneCallFit {Sh : Type} (H : Bytes → Out) (L : ℕ) (A : Mat) (s : Pair) (mu : Bytes) (fitK : Sig → Closed (Option Sh))
    (fail : Closed Sh) (att : PMF (Sh × Option Sig)) (φ : Sh × Option Sig → ℝ≥0∞) (g : Sh → Sig → ℝ≥0∞) (G : ℝ≥0∞)
    (hs : Short s) (hL : 6 ≤ L)
    (hatt : ∀ x σ, att (x, some σ) = .ofReal kappa * (pass H A s mu (some σ) * law (fitK σ) (some x)))
    (h1 : ∀ r, φ r ≤ 1) (hg : ∀ x σ, φ (x, none) ≤ φ (x, some σ) + g x σ) (hG : ∑' σ, mean (law fail) (g · σ) ≤ G) :
    acceptedBy att φ + (1 - acceptedBy att fun _ => 1) * mean (law fail) (fun x => φ (x, none)) ≤
      mean (callOnce H L A s mu fitK fail) φ + .ofReal (min 1 (7 / 4 * fine A) + 1 / 2 ^ 300) + G * (L * 2⁻¹ ^ 25600) := by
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
          exact add_le_add le_rfl (discarded firstLaw passMass H L A s mu (fun σ => mean (law fail) (g · σ)) G hG)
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

end Nunatak
