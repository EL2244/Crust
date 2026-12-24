import Graupel.Gyre.Online.Proof.Rate
/-! # One call of the stock signer, for any factor `κ` that the coin can serve, at the loss `κ/2 · fine`

These are the proofs of `Graupel.Gyre.Online` with the range of `κ` and `L` left open. -/
noncomputable section
namespace DealtWrap.Call
open Classical Common.Regularity
open Gyre.Online hiding asks asksLaw callOnce callOnce_eq accepted_eq oneCall
open Graupel.Gyre.Online (asks callOnce callOnce_eq accepted_eq)
open Finset hiding image
open Common hiding law
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-- The arithmetic of one step. -/
theorem step_sharp {x p y y' w κ c S η ε ps a f : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ p) (hy0 : 0 ≤ y) (hy : y ≤ 1)
    (hy' : y ≤ y' + ε) (hε : 0 ≤ ε) (hp : p = κ * w) (hp1 : p ≤ 1) (hw0 : 0 ≤ w) (hw : w ≤ ps) (hc0 : 0 ≤ c) (hcw : c * w ≤ 1)
    (hκ1 : 1 ≤ κ) (hS : κ ≤ S) (hη0 : 0 ≤ η) (hr : |ps - ps * c / S| ≤ |ps - a|)
    (hg : |ps - a| ≤ f / 2) :
    x + y ≤ (1 - η) * κ / S * (c * (x / κ) + (1 - c * w) * y) + (1 - (1 - η) * κ / S) * y + p * y' +
      (min 1 (κ / 2 * f) + (η + ε)) := by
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
  have h3 : |1 - l| * p ≤ κ / 2 * f := by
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

variable {κ : ℝ}
theorem asksLaw (k1 : 1 ≤ κ) (H t mu L) (L1 : 1 ≤ L) (k0 : κ ≤ geo L normRate) : κ ≤ geo L (simRate H t mu) ∧ ∃ η : ℝ, 0 ≤ η ∧ η ≤ 1 / 2 ^ 300 ∧
    (law (asks κ (fixedHash H) L t mu) True).toReal = (1 - η) * κ / geo L (simRate H t mu) := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast L1
  have n1 : normRate ≤ 1 := normRate_le.trans (by norm_num)
  have a1 : simRate H t mu ≤ 1 := simRate_le.trans n1
  have g1 := one_le_geo L1 a1
  have gL := geo_le L (simRate_nonneg (H := H) (t := t) (mu := mu)) a1
  refine ⟨k0.trans (geo_anti L n1 simRate_le), ?_⟩
  set g := geo L (simRate H t mu) with hg
  set p : Closed (Option Prop) := do failures (fixedHash H) t mu (← sample (unif (Fin (L - 1 + 1)))) with hp
  have x0 : 0 ≤ 1 - g / L := sub_nonneg.2 ((div_le_one L0).2 gL)
  have none_ : law p none = .ofReal (1 - g / L) := by
    rw [← mean_ind_eq, ← mean_not (law p) (· ≠ none) (by positivity)]
    · simp only [ne_eq, not_not]
    · simp only [hp, law_bind, law_sample, mean_bind, failures_stand]; exact mean_geo L1 a1
  have true_ : law p (some True) = .ofReal (geo L normRate / L) := by
    rw [← mean_ind_eq]
    simp only [hp, law_bind, law_sample, mean_bind, failures_true]; exact mean_geo L1 n1
  refine ⟨(1 - g / L) ^ (208 * L), pow_nonneg x0 _,
    rounds_fail L1 x0 (sub_le_sub_left (div_le_div_of_nonneg_right g1 L0.le) 1), ?_⟩
  have all : law (asks κ (fixedHash H) L t mu) True =
      law (firstSome p (208 * L)) (some True) * .ofReal (κ / geo L normRate) := by
    rw [← mean_ind_true, ← mean_ind_eq, ← mean_mul_const, asks, law_bind, mean_bind]
    refine congrArg _ (funext fun f => ?_)
    rw [law_bind, law_sample, mean_bind]
    simp only [law_pure, mean_pure, ind_and, mean_mul]
    rw [mean_ind_true, coin_true]
    · rfl
    · exact ENNReal.ofReal_le_one.2 ((div_le_one (show 0 < geo L normRate by linarith)).2 k0)
  have sum : (∑ i ∈ range (208 * L), ENNReal.ofReal (1 - g / L) ^ i).toReal = geo (208 * L) (g / L) := by
    rw [ENNReal.toReal_sum fun i _ => ENNReal.pow_ne_top ENNReal.ofReal_ne_top, geo]
    simp only [ENNReal.toReal_pow, ENNReal.toReal_ofReal x0]
  rw [all, (firstLaw _ p _).2, none_, true_, ENNReal.toReal_mul, ENNReal.toReal_mul, sum,
    ENNReal.toReal_ofReal (div_nonneg (by linarith) L0.le),
    ENNReal.toReal_ofReal (div_nonneg (by linarith) (by linarith)), ← mul_geo]
  have : geo L normRate ≠ 0 := by linarith
  have : g ≠ 0 := by linarith
  field_simp

variable {Sh : Type} (H : Bytes → Out) (L : ℕ) (A : Mat) (s : Pair) (mu : Bytes) (fitK : Sig → Closed (Option Sh))
  (fail : Closed Sh)
theorem oneCall (k1 : 1 ≤ κ) (hL : 1 ≤ L) (k0 : κ ≤ geo L normRate) (att : PMF (Sh × Option Sig)) (φ : Sh × Option Sig → ℝ≥0∞) (g : Sh → Sig → ℝ≥0∞) (G : ℝ≥0∞)
    (hs : Short s)
    (hatt : ∀ x σ, att (x, some σ) = .ofReal κ * (Gyre.Online.pass H A s mu (some σ) * law (fitK σ) (some x)))
    (h1 : ∀ r, φ r ≤ 1) (hg : ∀ x σ, φ (x, none) ≤ φ (x, some σ) + g x σ) (hG : ∀ x, ∑' σ, g x σ ≤ G) :
    acceptedBy att φ + (1 - acceptedBy att fun _ => 1) * mean (law fail) (fun x => φ (x, none)) ≤
      mean (callOnce κ H L A s mu fitK fail) φ + .ofReal (min 1 (κ / 2 * fine A) + 1 / 2 ^ 300) + G * (L * 2⁻¹ ^ 25600) := by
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
  set π := law (asks κ (fixedHash H) L t mu) True
  set πF := law (asks κ (fixedHash H) L t mu) False
  set Wφ := mean Sg (fitPart fitK φ)
  set W1 := mean Sg (fitPart fitK fun _ => 1)
  set Nf := mean Sg (noFitK fitK)
  set w := mean (Gyre.Online.pass H A s mu) (fitPart fitK fun _ => 1)
  set x' := mean (Gyre.Online.pass H A s mu) (fitPart fitK φ)
  set c := ∑ i ∈ range L, Gyre.Online.pass H A s mu none ^ i
  have fin := fun {x : ℝ≥0∞} (h : x ≤ 1) => le_one_ne_top h
  have hfit1 (ψ : Sh × Option Sig → ℝ≥0∞) (hψ : ∀ r, ψ r ≤ 1) (o : Option Sig) : fitPart fitK ψ o ≤ 1 := by
    cases o <;> simp only [fitPart, Option.elim_none, Option.elim_some, zero_le]
    exact mean_le_one _ fun x => by cases x <;> simp [hψ]
  have hX : X ≤ P := mean_mono _ fun r _ => by split_ifs <;> simp [h1]
  have hP1 : P ≤ 1 := mean_le_one _ fun r => by split_ifs <;> simp
  have hY1 : Y ≤ 1 := mean_le_one _ fun v => h1 _
  have hXe : X = .ofReal κ * x' := accepted_eq κ H A s mu fitK hatt φ
  have hPe : P = .ofReal κ * w := accepted_eq κ H A s mu fitK hatt _
  have hSg (ψ : Option Sig → ℝ≥0∞) (h0 : ψ none = 0) : mean Sg ψ = c * mean (Gyre.Online.pass H A s mu) ψ := by
    rw [mean_option, mean_option, h0, mul_zero, zero_add, mul_zero, zero_add, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun σ => by rw [show Sg (some σ) = _ from (firstLaw _ _ L).2 σ, mul_assoc]; rfl
  have hWφ : Wφ = c * x' := hSg _ rfl
  have hW1 : W1 = c * w := hSg _ rfl
  have hWN : W1 + Nf = 1 := by
    rw [← mean_add]; exact (mean_congr _ fun o _ => fitK_add fitK o).trans (mean_const _ _)
  have hw : w + Gyre.Online.pass H A s mu none ≤ 1 := by
    calc w + Gyre.Online.pass H A s mu none = mean (Gyre.Online.pass H A s mu) fun o => fitPart fitK (fun _ => 1) o + ind (o = none) := by
          rw [mean_add, mean_ind_eq]
      _ ≤ mean (Gyre.Online.pass H A s mu) fun _ => 1 := mean_mono _ fun o _ => by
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
  obtain ⟨hκS, η, hη0, hη1, hπe⟩ := asksLaw k1 H t mu L hL k0
  have hk0 : 0 < κ := by linarith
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
      unfold signRate; linarith [(ENNReal.toReal_nonneg : 0 ≤ (Gyre.Online.pass H A s mu none).toReal)]
    rw [hc]
    exact ratio L _ _ hL hp0 hp1 simRate_nonneg
      (ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact mean_le_one _ fun _ => ind_le_one _))
  have key := step_sharp (x := X.toReal) (p := P.toReal) (y := Y.toReal) (y' := Y.toReal) (w := w.toReal) (κ := κ)
    (c := c.toReal) (S := geo L (simRate H t mu)) (η := η) (ε := 0) (ps := signRate H A s mu)
    (a := simRate H t mu) (f := fine A) ENNReal.toReal_nonneg (ENNReal.toReal_mono (fin hP1) hX) ENNReal.toReal_nonneg
    (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hY1)) (by linarith) le_rfl
    (by rw [hPe, ENNReal.toReal_mul, ENNReal.toReal_ofReal hk0.le])
    (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hP1)) ENNReal.toReal_nonneg hwps ENNReal.toReal_nonneg
    (by rw [← ENNReal.toReal_mul]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hc1)) k1 hκS
    hη0 hr (gapHolds H A s mu hs)
  have hNf : Nf.toReal = 1 - c.toReal * w.toReal := by
    have := congrArg ENNReal.toReal hWN
    rw [ENNReal.toReal_add (fin (hWN ▸ le_self_add)) (fin (hWN ▸ le_add_self)), hW1, ENNReal.toReal_mul,
      ENNReal.toReal_one] at this; linarith
  have hf0 : 0 ≤ fine A := by
    have := gapHolds H A s mu hs; linarith [abs_nonneg (signRate H A s mu - simRate H t mu)]
  have hπ' : π + πF = 1 := prop_total _
  have hπe' : π.toReal = (1 - η) * κ / geo L (simRate H t mu) := hπe
  clear_value X P Y Sg π πF Wφ W1 Nf w x' c
  have main := glue' hX hY1 hP1 hπ' hWφ hXe hcfin hx'fin hNf (fin (hWN ▸ le_add_self)) hπe' hk0
    (key.trans (by rw [add_zero]; exact add_le_add le_rfl (add_le_add le_rfl hη1))) (add_nonneg (le_min zero_le_one (mul_nonneg (div_nonneg hk0.le zero_le_two) hf0)) (div_nonneg zero_le_one (pow_nonneg zero_le_two _)))
  generalize G * ((L : ℝ≥0∞) * 2⁻¹ ^ 25600) = K at *
  generalize Common.mean Sg (afterK fitK fail φ) = Mv at *
  have hMe : π * (Wφ + Nf * Y) ≤ π * Mv + K :=
    (mul_le_mul' le_rfl hM).trans (by rw [mul_add]; exact add_le_add le_rfl (mul_le_of_le_one_left' hπ1))
  calc X + (1 - P) * Y ≤ π * (Wφ + Nf * Y) + πF * Y + .ofReal (min 1 (κ / 2 * fine A) + 1 / 2 ^ 300) := main
    _ ≤ π * Mv + K + πF * Y + .ofReal (min 1 (κ / 2 * fine A) + 1 / 2 ^ 300) :=
        add_le_add (add_le_add hMe le_rfl) le_rfl
    _ = _ := by ring
end DealtWrap.Call
