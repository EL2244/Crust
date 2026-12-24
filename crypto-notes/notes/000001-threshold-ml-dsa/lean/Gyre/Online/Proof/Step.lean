import Gyre.Online.Proof.StepParts
import Gyre.Online.Proof.RateAsks
/-! # One step of the hybrid -/
noncomputable section
namespace Gyre.Online
open Classical Common.Regularity
open Finset hiding image
open Common hiding law
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal
theorem tsum_prop (F : Prop → ℝ≥0∞) : ∑' b, F b = F True + F False := by
  rw [← Equiv.propEquivBool.symm.tsum_eq, tsum_fintype, Fintype.sum_bool]
  simp [Equiv.propEquivBool]

theorem mean_prop (p : PMF Prop) (F : Prop → ℝ≥0∞) : Common.mean p F = p True * F True + p False * F False := by
  unfold Common.mean; rw [tsum_prop]

theorem prop_total (p : PMF Prop) : p True + p False = 1 := by
  have := p.tsum_coe; rwa [tsum_prop] at this

theorem le_one_ne_top {x : ℝ≥0∞} (h : x ≤ 1) : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h

/-- The signer's answers that are shown or discarded weigh at most `L⋅2^-25600` each. -/
theorem discarded (hf : FirstLaw) (hm : PassMass) (H : Bytes → Out) (L : ℕ) (A : Mat) (s : Pair) (mu : Bytes)
    (γ : Sig → ℝ≥0∞) (G : ℝ≥0∞) (hγ : ∑' σ, γ σ ≤ G) :
    mean (law (firstSome (Stock.attempt (fixedHash H) 55 A s mu) L)) (fun o => o.elim 0 γ) ≤ G * (L * 2⁻¹ ^ 25600) := by
  rw [mean_option]
  simp only [Option.elim_none, mul_zero, zero_add]
  have hs (σ : Sig) : law (firstSome (Stock.attempt (fixedHash H) 55 A s mu) L) (some σ) ≤ L * 2⁻¹ ^ 25600 := by
    rw [(hf _ _ L).2]
    refine mul_le_mul' ?_ (hm H A s mu σ)
    refine (sum_le_sum fun i _ => pow_le_one₀ (zero_le) (PMF.coe_le_one _ _)).trans ?_
    simp
  calc ∑' σ, law (firstSome (Stock.attempt (fixedHash H) 55 A s mu) L) (some σ) * γ σ
      ≤ ∑' σ, L * 2⁻¹ ^ 25600 * γ σ := ENNReal.tsum_le_tsum fun σ => mul_le_mul' (hs σ) le_rfl
    _ = L * 2⁻¹ ^ 25600 * ∑' σ, γ σ := ENNReal.tsum_mul_left
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul' hγ le_rfl

/-- From the real inequality back to the extended reals. -/
theorem glue {X Y Y' P π πF W N c w x' : ℝ≥0∞} {κ η S ε ℓ : ℝ} (hX1 : X ≤ 1) (hY1 : Y ≤ 1) (hY'1 : Y' ≤ 1) (hP1 : P ≤ 1)
    (hπ : π + πF = 1) (hW : W = c * x') (hXe : X = .ofReal κ * x') (hcfin : c ≠ ⊤) (hx'fin : x' ≠ ⊤)
    (hN : N.toReal = 1 - c.toReal * w.toReal) (hNfin : N ≠ ⊤) (hπe : π.toReal = (1 - η) * κ / S) (hκ : 0 < κ)
    (key : X.toReal + Y.toReal ≤ (1 - η) * κ / S * (c.toReal * (X.toReal / κ) + (1 - c.toReal * w.toReal) * Y.toReal) +
      (1 - (1 - η) * κ / S) * Y.toReal + P.toReal * Y'.toReal + ε) (hε : ε ≤ ℓ) (hℓ : 0 ≤ ℓ) :
    X + Y ≤ π * (W + N * Y) + πF * Y + P * Y' + .ofReal ℓ := by
  have f1 : π ≠ ⊤ := le_one_ne_top (hπ ▸ le_self_add)
  have f2 : πF ≠ ⊤ := le_one_ne_top (hπ ▸ le_add_self)
  have fW : W ≠ ⊤ := hW ▸ ENNReal.mul_ne_top hcfin hx'fin
  have fY := le_one_ne_top hY1
  have fA : π * (W + N * Y) ≠ ⊤ := ENNReal.mul_ne_top f1 (ENNReal.add_ne_top.2 ⟨fW, ENNReal.mul_ne_top hNfin fY⟩)
  have fB : πF * Y ≠ ⊤ := ENNReal.mul_ne_top f2 fY
  have fC : P * Y' ≠ ⊤ := ENNReal.mul_ne_top (le_one_ne_top hP1) (le_one_ne_top hY'1)
  have hF : π.toReal + πF.toReal = 1 := by rw [← ENNReal.toReal_add f1 f2, hπ, ENNReal.toReal_one]
  have hWr : W.toReal = c.toReal * (X.toReal / κ) := by
    rw [hW, hXe, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hκ.le]; field_simp
  refine (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.2 ⟨le_one_ne_top hX1, fY⟩)
    (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨fA, fB⟩, fC⟩, ENNReal.ofReal_ne_top⟩)).1 ?_
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨fA, fB⟩, fC⟩) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨fA, fB⟩) fC, ENNReal.toReal_add fA fB, ENNReal.toReal_ofReal hℓ,
    ENNReal.toReal_add (le_one_ne_top hX1) fY, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_add fW (ENNReal.mul_ne_top hNfin fY), ENNReal.toReal_mul, hWr, hN, hπe]
  have : πF.toReal = 1 - (1 - η) * κ / S := by linarith
  rw [this]; linarith

theorem step (hone : OneMass) (hmass : PassMass) (hfirst : FirstLaw) (hask : AsksLaw) (hgap : Gap) (hrat : Ratio)
    (hk : KappaRange) (hu : UniformView) (hfs : FailStep) (hfn : FailNear) : Step := by
  intro H L A s e d mu φ g G hs hL h1 hg hG
  rw [real_eq, true_eq, flat_eq H A s d mu φ hu hfs e, own_eq, mean_prop]
  simp only [if_pos trivial, if_neg not_false]
  set t := image A s
  set X := onAccept H A s d mu φ
  set Z := onReject H A s d mu φ
  set P := onAccept H A s d mu fun _ => 1
  set Y := atFailing H A s mu φ 128 none
  set Y' := atFailing H A s mu φ 127 none
  set Sg := law (firstSome (Stock.attempt (fixedHash H) 55 A s mu) L)
  set π := law (asks (fixedHash H) L t mu) True
  set Wφ := mean Sg (onFit H A s φ)
  set W1 := mean Sg (onFit H A s fun _ => 1)
  set Nf := mean Sg (noFit H A s)
  set w := mean (pass H A s mu) (onFit H A s fun _ => 1)
  set c := ∑ i ∈ range L, pass H A s mu none ^ i
  have hφ1 : ∀ v, (fun v => φ ((v, none), none)) v ≤ 1 := fun v => h1 _
  -- bounds on the parts
  have hX : X ≤ P := mean_mono _ fun r _ => by split_ifs <;> simp [h1]
  have hP1 : P ≤ 1 := mean_le_one _ fun r => by split_ifs <;> simp
  have hY1 : Y ≤ 1 := mean_le_one _ fun v => h1 _
  have hY'1 : Y' ≤ 1 := mean_le_one _ fun v => h1 _
  have hYY : Y ≤ Y' + 2⁻¹ ^ 301 := hfn H t mu _ hφ1
  have hXe : X = .ofReal kappa * mean (pass H A s mu) (onFit H A s φ) := accept_eq H A s d mu φ hone hs
  have hPe : P = .ofReal kappa * w := accept_eq H A s d mu _ hone hs
  have hSg (ψ : Option Sig → ℝ≥0∞) (h0 : ψ none = 0) : mean Sg ψ = c * mean (pass H A s mu) ψ := by
    rw [mean_option, mean_option, h0, mul_zero, zero_add, mul_zero, zero_add, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun σ => by rw [show Sg (some σ) = _ from (hfirst _ _ L).2 σ, mul_assoc]; rfl
  have hWφ : Wφ = c * mean (pass H A s mu) (onFit H A s φ) := hSg _ rfl
  have hW1 : W1 = c * w := hSg _ rfl
  have hWN : W1 + Nf = 1 := by
    rw [← mean_add]; exact (mean_congr _ fun o _ => fit_add H A s o).trans (mean_const _ _)
  have hw : w + pass H A s mu none ≤ 1 := by
    calc w + pass H A s mu none = mean (pass H A s mu) fun o => onFit H A s (fun _ => 1) o + ind (o = none) := by
          rw [mean_add, mean_ind_eq]
      _ ≤ mean (pass H A s mu) fun _ => 1 := mean_mono _ fun o _ => by
          cases o with
          | none => simp [onFit]
          | some σ => simp only [onFit, Option.elim_some, ind_neg (Option.some_ne_none σ), add_zero]
                      exact mean_le_one _ fun x => by cases x <;> simp
      _ = 1 := mean_const _ _
  -- the simulated attempt from below
  have hM : Wφ + Nf * Y ≤ mean Sg (afterAnswer H A s mu φ) + G * (L * 2⁻¹ ^ 25600) := by
    calc Wφ + Nf * Y = mean Sg fun o => onFit H A s φ o + noFit H A s o * Y := by rw [mean_add, mean_mul_const]
      _ ≤ mean Sg fun o => afterAnswer H A s mu φ o +
            o.elim 0 fun σ => mean (law (failing (fixedHash H) t mu 128)) (g · σ) :=
          mean_mono _ fun o _ => after_ge H A s mu φ hg o
      _ ≤ _ := by
          rw [mean_add]
          refine add_le_add le_rfl (discarded hfirst hmass H L A s mu (fun σ => mean (law (failing (fixedHash H) t mu 128)) (g · σ)) G ?_)
          rw [tsum_mean]; exact mean_le _ fun v _ => hG v
  have hπ := prop_total (law (asks (fixedHash H) L t mu))
  -- to reals
  obtain ⟨hκS, η, hη0, hη1, hπe⟩ := hask H t mu L hL
  have fin := fun {x : ℝ≥0∞} (h : x ≤ 1) => le_one_ne_top h
  have hc1 : c * w ≤ 1 := hW1 ▸ mean_le_one _ fun o => by cases o <;> simp [onFit]; exact mean_le_one _ fun x => by cases x <;> simp
  have hcfin : c ≠ ⊤ := ENNReal.sum_ne_top.2 fun i _ => ENNReal.pow_ne_top (fin (PMF.coe_le_one _ _))
  have hπ1 : π ≤ 1 := PMF.coe_le_one _ _
  have hk0 : 0 < kappa := by linarith [hk.1]
  set x' := mean (pass H A s mu) (onFit H A s φ)
  have hx'fin : x' ≠ ⊤ := fin (mean_le_one _ fun o => by cases o <;> simp [onFit]; exact mean_le_one _ fun x => by cases x <;> simp [h1])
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
    have hp1 : signRate H A s mu ≤ 1 := by unfold signRate; linarith [(ENNReal.toReal_nonneg : 0 ≤ (pass H A s mu none).toReal)]
    rw [hc]
    exact hrat L _ _ (by omega) hp0 hp1 simRate_nonneg (ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact mean_le_one _ fun _ => ind_le_one _))
  have hε : ((2⁻¹ : ℝ≥0∞) ^ 301).toReal = (2⁻¹ : ℝ) ^ 301 := by simp
  have hYr : Y.toReal ≤ Y'.toReal + (2⁻¹ : ℝ) ^ 301 := by
    have := ENNReal.toReal_mono (by simp [fin hY'1]) hYY
    rwa [ENNReal.toReal_add (fin hY'1) (by simp), hε] at this
  have key := step_arith (x := X.toReal) (p := P.toReal) (y := Y.toReal) (y' := Y'.toReal) (w := w.toReal) (κ := kappa)
    (c := c.toReal) (S := geo L (simRate H t mu)) (η := η) (ε := (2⁻¹ : ℝ) ^ 301) (ps := signRate H A s mu)
    (a := simRate H t mu) (f := fine A) ENNReal.toReal_nonneg (ENNReal.toReal_mono (fin hP1) hX) ENNReal.toReal_nonneg
    (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hY1)) hYr (by positivity)
    (by rw [hPe, ENNReal.toReal_mul, ENNReal.toReal_ofReal hk0.le])
    (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hP1)) ENNReal.toReal_nonneg hwps ENNReal.toReal_nonneg
    (by rw [← ENNReal.toReal_mul]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hc1)) hk.1 hk.2 hκS
    hη0 hr (hgap H A s mu hs)
  -- back to the extended reals
  set πF := law (asks (fixedHash H) L t mu) False
  have hπF : πF.toReal = 1 - π.toReal := by
    have := congrArg ENNReal.toReal hπ
    rw [ENNReal.toReal_add (fin hπ1) (fin (PMF.coe_le_one _ _)), ENNReal.toReal_one] at this; linarith
  have hNf : Nf.toReal = 1 - c.toReal * w.toReal := by
    have := congrArg ENNReal.toReal hWN
    rw [ENNReal.toReal_add (fin (hWN ▸ le_self_add)) (fin (hWN ▸ le_add_self)), hW1, ENNReal.toReal_mul,
      ENNReal.toReal_one] at this; linarith
  have hWr : Wφ.toReal = c.toReal * (X.toReal / kappa) := by
    rw [hWφ, hXe, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hk0.le]; field_simp
  have hloss : min 1 (7 / 4 * fine A) + (η + (2⁻¹ : ℝ) ^ 301) ≤ stepLoss A := by
    unfold stepLoss
    have h2 : (0 : ℝ) < 2 ^ 299 := by positivity
    have : η + (2⁻¹ : ℝ) ^ 301 ≤ 1 / 2 ^ 299 := by
      rw [inv_pow, show (2 : ℝ) ^ 301 = 4 * 2 ^ 299 by rw [show (301 : ℕ) = 299 + 2 from rfl, pow_add]; ring]
      rw [show (2 : ℝ) ^ 300 = 2 * 2 ^ 299 by rw [show (300 : ℕ) = 299 + 1 from rfl, pow_add]; ring] at hη1
      have e1 : 1 / (2 * (2 : ℝ) ^ 299) = 1 / 2 / 2 ^ 299 := by field_simp
      have e2 : (4 * (2 : ℝ) ^ 299)⁻¹ = 1 / 4 / 2 ^ 299 := by field_simp
      rw [e1] at hη1; rw [e2]
      have : 1 / 2 / (2 : ℝ) ^ 299 + 1 / 4 / 2 ^ 299 ≤ 1 / 2 ^ 299 := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) h2.le
      linarith
    linarith
  have hπ' : π + πF = 1 := prop_total _
  have hπe' : π.toReal = (1 - η) * kappa / geo L (simRate H t mu) := hπe
  clear_value X Z P Y Y' Sg π Wφ W1 Nf w c x' πF
  have main := glue (hX.trans hP1) hY1 hY'1 hP1 hπ' hWφ hXe hcfin hx'fin hNf (fin (hWN ▸ le_add_self)) hπe' hk0 key hloss
    (add_nonneg (le_min zero_le_one (by have := hgap H A s mu hs; linarith [abs_nonneg (signRate H A s mu - simRate H t mu)]))
      (div_nonneg zero_le_one (pow_nonneg zero_le_two _)))
  generalize G * ((L : ℝ≥0∞) * 2⁻¹ ^ 25600) = K at *
  generalize Common.mean Sg (afterAnswer H A s mu φ) = Mv at *
  have hMe : π * (Wφ + Nf * Y) ≤ π * Mv + K :=
    (mul_le_mul' le_rfl hM).trans (by rw [mul_add]; exact add_le_add le_rfl (mul_le_of_le_one_left' hπ1))
  calc X + Z + Y = (X + Y) + Z := by ring
    _ ≤ (π * (Wφ + Nf * Y) + πF * Y + P * Y' + .ofReal (stepLoss A)) + Z := add_le_add main le_rfl
    _ ≤ (π * Mv + K + πF * Y + P * Y' + .ofReal (stepLoss A)) + Z :=
        add_le_add (add_le_add (add_le_add (add_le_add hMe le_rfl) le_rfl) le_rfl) le_rfl
    _ = _ := by ring
end Gyre.Online
