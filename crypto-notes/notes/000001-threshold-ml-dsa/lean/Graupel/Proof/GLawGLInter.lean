import Graupel.Proof.GLawGLInterCut
import Graupel.Proof.Rejection.AdInter
import Graupel.Proof.Rejection.AdTameUpd
import Graupel.Proof.Rejection.LSpec
import Graupel.Proof.Rejection.OneLem
import Shared.Gauss.Lemmas.RenyiCoreGraupel
open Graupel.Rejection.Abstract Shared.MldsaGraupel

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Lb.Inter

open Graupel.Rejection.Abstract (Layout Move)
open Mldsa.LawG.Ad (Acts St Dst init accU rejU nfree nused Estep nI)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V : Type} [Countable V] {Λ : Type} [Fintype Λ] {Ξ : Type} [Fintype Ξ] {Y : Layout ι J}
variable {β : Type} [Fintype β] [DecidableEq β] {A₀ : Type} [MeasurableSpace A₀]

theorem core (S : Source Ξ ι) {ρ : ℝ} (hρ : ρ ^ 2 < 1) {A : Tests Y V Λ Ξ} (hA : Ok A) {a : ℕ}
    (ha : 2 ≤ a) (μ : Measure A₀) [IsProbabilityMeasure μ] {ch : ∀ t, Past A₀ Λ ι t → Move β J V}
    (hch : ∀ t, Measurable (ch t)) (hLeg : Legal ch) (T : ℕ) {E : Set (Past A₀ Λ ι T)}
    (hE : MeasurableSet E) (R1 Ψ1 : St ι J (V × Λ) → ℝ)
    (hR1m : ∀ d, Measurable fun y => R1 (d, y)) (hΨ1m : ∀ d, Measurable fun y => Ψ1 (d, y))
    (hR10 : ∀ s, 0 ≤ R1 s) (hR1le : ∀ s, R1 s ≤ Rp S ρ A s)
    (hRΨ : ∀ (h : Past A₀ Λ ι T) B, R1 (stB Y ch B T h) ^ a / Rp S ρ A.simulated (stB Y ch B T h) ^ (a - 1) ≤
      Ψ1 (stB Y ch B T h))
    {K1 : ℝ} (hK1 : 0 ≤ K1)
    (hΨint : ∫⁻ h, ENNReal.ofReal (∏ B, Ψ1 (stB Y ch B T h)) ∂(run μ (K0 A ch hch) T) ≤
      ENNReal.ofReal K1)
    {K2 : ℝ≥0∞}
    (hdiff : ∫⁻ h, ∑ B, ENNReal.ofReal ((Rp S ρ A (stB Y ch B T h) - R1 (stB Y ch B T h)) *
      ∏ B' ∈ univ.erase B, Rp S ρ A (stB Y ch B' T h)) ∂(run μ (K0 A ch hch) T) ≤ K2) :
    process S ρ A μ ch hch T E ≤
      ENNReal.ofReal K1 ^ (1 / (a : ℝ)) * process S ρ A.simulated μ ch hch T E ^ (((a : ℝ) - 1) / a) + K2 := by
  have hAs := hA.sim
  have := K0_finite (fun j b l => (hA.g0 j b l).le) (fun j b l => (hA.g1 j b l).le)
    (fun j b l => (hA.P0 j b l).le) hA.Ps ch hch
  have := Renyi.finite_law μ (K0 A ch hch) T
  set Base := run μ (K0 A ch hch) T
  have hms : ∀ (f : St ι J (V × Λ) → ℝ), (∀ d, Measurable fun y => f (d, y)) →
      Measurable fun h : Past A₀ Λ ι T => ∏ B, f (stB Y ch B T h) := fun f hf =>
    Finset.measurable_prod _ fun B _ => meas_state Y ch hch B T hf
  have hRpm := Rp_meas S hρ hA (Y := Y)
  have hQm := Rp_meas S hρ hAs (Y := Y)
  set Dp : Past A₀ Λ ι T → ℝ := fun h => ∏ B, Rp S ρ A (stB Y ch B T h)
  set D1 : Past A₀ Λ ι T → ℝ := fun h => ∏ B, R1 (stB Y ch B T h)
  set Dq : Past A₀ Λ ι T → ℝ := fun h => ∏ B, Rp S ρ A.simulated (stB Y ch B T h)
  set DΨ : Past A₀ Λ ι T → ℝ := fun h => ∏ B, Ψ1 (stB Y ch B T h)
  have hD1m : Measurable D1 := hms _ hR1m
  have hDqm : Measurable Dq := hms _ hQm
  have hQpos : ∀ s, 0 < Rp S ρ A.simulated s := Rp_sim_pos S hρ hA
  have hDq0 : ∀ h, 0 < Dq h := fun h => prod_pos fun B _ => hQpos _
  have hD10 : ∀ h, 0 ≤ D1 h := fun h => prod_nonneg fun B _ => hR10 _
  have hRp0 : ∀ s, 0 ≤ Rp S ρ A s := Rp_nonneg hρ hA
  have vR := proc_apply S hρ hA μ hch hLeg T hE
  have vS := proc_apply S hρ hAs μ hch hLeg T hE
  have eK : K0 A.simulated ch hch = K0 A ch hch := rfl
  rw [eK] at vS
  set ν := Base.withDensity fun h => ENNReal.ofReal (D1 h)
  have step1 : process S ρ A μ ch hch T E ≤ ν E + K2 := by
    rw [vR, withDensity_apply _ hE, withDensity_apply _ hE]
    have pw : ∀ h, ENNReal.ofReal (Dp h) ≤ ENNReal.ofReal (D1 h) +
        ∑ B, ENNReal.ofReal ((Rp S ρ A (stB Y ch B T h) - R1 (stB Y ch B T h)) *
          ∏ B' ∈ univ.erase B, Rp S ρ A (stB Y ch B' T h)) := fun h => by
      have hterm : ∀ B ∈ (univ : Finset β), 0 ≤ (Rp S ρ A (stB Y ch B T h) - R1 (stB Y ch B T h)) *
          ∏ B' ∈ univ.erase B, Rp S ρ A (stB Y ch B' T h) := fun B _ =>
        mul_nonneg (sub_nonneg.2 (hR1le _)) (prod_nonneg fun _ _ => hRp0 _)
      rw [← ENNReal.ofReal_sum_of_nonneg hterm, ← ENNReal.ofReal_add (hD10 h)
        (sum_nonneg hterm)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := Ad.Inter.prod_sub_le univ (fun B => Rp S ρ A (stB Y ch B T h))
        (fun B => R1 (stB Y ch B T h)) (fun B => hR10 _) (fun B => hR1le _)
      simp only [Dp, D1]
      linarith
    calc ∫⁻ h in E, ENNReal.ofReal (Dp h) ∂Base
        ≤ ∫⁻ h in E, (ENNReal.ofReal (D1 h) + ∑ B, ENNReal.ofReal
          ((Rp S ρ A (stB Y ch B T h) - R1 (stB Y ch B T h)) *
            ∏ B' ∈ univ.erase B, Rp S ρ A (stB Y ch B' T h))) ∂Base := lintegral_mono fun h => pw h
      _ = ∫⁻ h in E, ENNReal.ofReal (D1 h) ∂Base + ∫⁻ h in E, ∑ B, ENNReal.ofReal
          ((Rp S ρ A (stB Y ch B T h) - R1 (stB Y ch B T h)) *
            ∏ B' ∈ univ.erase B, Rp S ρ A (stB Y ch B' T h)) ∂Base :=
          lintegral_add_left hD1m.ennreal_ofReal _
      _ ≤ ∫⁻ h in E, ENNReal.ofReal (D1 h) ∂Base + K2 := by
          gcongr
          exact (setLIntegral_le_lintegral _ _).trans hdiff
  have hΦ : ∀ h, Dq h * (D1 h / Dq h) ^ a ≤ DΨ h := fun h => by
    have e : Dq h * (D1 h / Dq h) ^ a = ∏ B, (R1 (stB Y ch B T h) ^ a /
        Rp S ρ A.simulated (stB Y ch B T h) ^ (a - 1)) := by
      rw [Ad.Inter.qpow (hDq0 h) (by omega), Finset.prod_div_distrib, Finset.prod_pow,
        Finset.prod_pow]
    rw [e]
    exact prod_le_prod₀ (fun B _ => div_nonneg (pow_nonneg (hR10 _) _) (pow_nonneg (hQpos _).le _))
      fun B _ => hRΨ h B
  have hΦ0 : ∀ h, 0 ≤ Dq h * (D1 h / Dq h) ^ a := fun h =>
    mul_nonneg (hDq0 h).le (pow_nonneg (div_nonneg (hD10 h) (hDq0 h).le) _)
  have hΦm : Measurable fun h => Dq h * (D1 h / Dq h) ^ a := hDqm.mul ((hD1m.div hDqm).pow_const _)
  have hlΦ : ∫⁻ h, ENNReal.ofReal (Dq h * (D1 h / Dq h) ^ a) ∂Base ≤ ENNReal.ofReal K1 :=
    (lintegral_mono fun h => ENNReal.ofReal_le_ofReal (hΦ h)).trans hΨint
  have hiΦ : Integrable (fun h => Dq h * (D1 h / Dq h) ^ a) Base :=
    ⟨hΦm.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hΦ0)]
      exact hlΦ.trans_lt ENNReal.ofReal_lt_top⟩
  have hiQ : Integrable Dq Base := by
    refine ⟨hDqm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun h => (hDq0 h).le)]
    have hs := Rp_sup S hρ hAs (Y := Y)
    have := supProd hA μ hch (fun _ => Rp S ρ A.simulated) le_rfl (fun _ s => (hQpos s).le)
      (fun _ => hQm) (fun t h B j b hc => ⟨fun l => hs.int _ j (b, l) (free_of_legal hLeg hc),
        hs.le _ j b (free_of_legal hLeg hc)⟩) T
    refine this.trans_lt ?_
    simp [Rp_init S hρ hAs]
  have hS := LawG.S_cut Base hD1m hDqm hD10 (fun h => le_rfl) hDq0 hiQ MeasurableSet.univ a
    (by omega) hiΦ.integrableOn
  simp only [Set.indicator_univ, Measure.restrict_univ] at hS
  have hint : ∫ h, Dq h * (D1 h / Dq h) ^ a ∂Base ≤ K1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hΦ0)
      hΦm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hK1 hlΦ
  have hS' : Renyi.S a ν (Base.withDensity fun h => ENNReal.ofReal (Dq h)) ≤ ENNReal.ofReal K1 :=
    hS.trans (ENNReal.ofReal_le_ofReal hint)
  have ha' : (1 : ℝ) < a := by exact_mod_cast (by omega : 1 < a)
  have hdom := Renyi.dom_of_S_le ha' ENNReal.ofReal_ne_top hS'
  have hev := hdom.event ha' hE
  rw [vS]
  exact step1.trans (add_le_add hev le_rfl)

end Mldsa.LawG.Lb.Inter

namespace Mldsa.LawG.Lb

open Graupel.Rejection.Abstract (Layout Move)
open Mldsa.LawG.Ad (Acts St Dst init accU rejU nfree nused Estep nI)
open Mldsa.LawG.Lb.Inter

variable {Ξ ι J V Λ : Type} [Fintype Ξ] [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [Countable V] [Fintype Λ]

theorem specInter : SpecInter Ξ ι J V Λ := by
  intro Y S ρ A a s0 σ eps hρ hg0 hg1 hP0 hPs hpa hpr htot ha hs0 hσ heps hBP
  have hA : Ok A := ⟨hg0, hg1, hP0, hPs, hpa, hpr, htot⟩
  obtain ⟨R', Ψ, hR'm, hR'0, hR'le, hRΨ, hΨ, hΨi, Λf, hΛ, hΛ0, hΛd, hΛi⟩ := hBP
  intro β _ _ A₀ _ μ _ ch hch hLeg T M hMT E hE
  classical
  have hQpos : ∀ s, 0 < Rp S ρ A.simulated s := Rp_sim_pos S hρ hA
  have hRp0 : ∀ s, 0 ≤ Rp S ρ A s := Rp_nonneg hρ hA
  have hRpm := Rp_meas S hρ hA (Y := Y)
  have hRps := Rp_sup S hρ hA (Y := Y)
  have hRp1 := Rp_init S hρ hA (Y := Y)
  have hQ1 := Rp_init S hρ hA.sim (Y := Y)
  have hΨ0 : ∀ s, 0 ≤ Ψ s := fun s => (div_nonneg (pow_nonneg (hR'0 s) _)
    (pow_nonneg (hQpos s).le _)).trans (hRΨ s)
  have hΛRp : ∀ s, Rp S ρ A s - R' s ≤ Λf s := hΛd
  have hs0p : 0 < s0 := by linarith
  have hσp : 0 < σ := by linarith
  have hU : ∀ t ≤ T, ∀ h : Past A₀ Λ ι t, (used ch t h).card ≤ M := used_le ch T hMT
  have hNT : ∀ t ≤ T, ∀ h : Past A₀ Λ ι t, ntouch Y ch t h ≤ M := fun t ht h =>
    (ntouch_le_sum ch t h).trans ((sum_nused_le ch t h).trans (hU t ht h))
  let R1 : St ι J (V × Λ) → ℝ := fun s => if nused s.1 = 0 then Rp S ρ A s else R' s
  let Ψ1 : St ι J (V × Λ) → ℝ := fun s => if nused s.1 = 0 then 1 else Ψ s
  let Ψh : St ι J (V × Λ) → ℝ := fun s =>
    if nused s.1 = 0 then 1 else Ψ s / (s0 * σ ^ nused s.1)
  have hR1m : ∀ d, Measurable fun y => R1 (d, y) := fun d => by
    by_cases h : nused d = 0
    · simpa [R1, h] using hRpm d
    · simpa [R1, h] using hR'm d
  have hΨ1m : ∀ d, Measurable fun y => Ψ1 (d, y) := fun d => by
    by_cases h : nused d = 0
    · simp [Ψ1, h]
    · simpa [Ψ1, h] using hΨ.meas d
  have hΨhm : ∀ d, Measurable fun y => Ψh (d, y) := fun d => by
    by_cases h : nused d = 0
    · simp [Ψh, h]
    · simpa [Ψh, h] using (hΨ.meas d).div_const _
  have hR10 : ∀ s, 0 ≤ R1 s := fun s => by simp only [R1]; split; exacts [hRp0 s, hR'0 s]
  have hR1le : ∀ s, R1 s ≤ Rp S ρ A s := fun s => by
    simp only [R1]; split; exacts [le_rfl, hR'le s]
  have hΨ10 : ∀ s, 0 ≤ Ψ1 s := fun s => by simp only [Ψ1]; split; exacts [zero_le_one, hΨ0 s]
  have hΨh0 : ∀ s, 0 ≤ Ψh s := fun s => by
    simp only [Ψh]; split
    · exact zero_le_one
    · exact div_nonneg (hΨ0 s) (by positivity)
  have hfac : ∀ s, Ψ1 s = (if nused s.1 = 0 then 1 else s0) * σ ^ nused s.1 * Ψh s := fun s => by
    simp only [Ψ1, Ψh]
    by_cases h : nused s.1 = 0
    · simp [h]
    · simp only [h, if_false]
      field_simp
  have hnu : ∀ (s : St ι J (V × Λ)) j b, s.1 j = none →
      (∀ z, nused (accU Y s j b z).1 = nused s.1 + 1) ∧ nused (rejU s j b).1 = nused s.1 + 1 :=
    fun s j b hs => ⟨fun z => Ad.Upd.nused_upd s.1 j hs (b, true),
      Ad.Upd.nused_upd s.1 j hs (b, false)⟩
  have hstep : ∀ t (h : Past A₀ Λ ι t) B j b, ch t h = (some (B, j, b) : Option (β × J × V)) →
      (∀ l, Integrable (fun z => Ψh (accU Y (stB Y ch B t h) j (b, l) z)) (gaussian ι)) ∧
      EstepL A Ψh (stB Y ch B t h) j b ≤ 1 * Ψh (stB Y ch B t h) := by
    intro t h B j b hc
    have hfree := free_of_legal (Y := Y) hLeg hc
    set s := stB Y ch B t h
    set c := s0 * σ ^ (nused s.1 + 1)
    have hc0 : 0 < c := by positivity
    have ea : ∀ l z, Ψh (accU Y s j (b, l) z) = Ψ (accU Y s j (b, l) z) / c := fun l z => by
      simp only [Ψh, (hnu s j (b, l) hfree).1 z, Nat.add_one_ne_zero, if_false]; rfl
    have er : ∀ l, Ψh (rejU s j (b, l)) = Ψ (rejU s j (b, l)) / c := fun l => by
      simp only [Ψh, (hnu s j (b, l) hfree).2, Nat.add_one_ne_zero, if_false]; rfl
    refine ⟨fun l => ?_, ?_⟩
    · simp only [ea l]; exact (hΨ.int s j (b, l) hfree).div_const _
    have eE : EstepL A Ψh s j b = EstepL A Ψ s j b / c := by
      simp only [EstepL, Estep, ea, er, integral_div, Finset.sum_div]
      exact sum_congr rfl fun l _ => by ring
    rw [eE, one_mul, div_le_iff₀ hc0]
    have hle := hΨ.le s j b hfree
    by_cases hu : nused s.1 = 0
    · have hinit : s = init ι J (V × Λ) := stB_init ch B t h ((Ad.Inter.nused_eq_zero _).1 hu)
      have : Ψh s = 1 := by simp [Ψh, hu]
      rw [this, one_mul]
      calc EstepL A Ψ s j b ≤ σ * Ψ s := hle
        _ ≤ σ * s0 := by rw [hinit]; gcongr
        _ = c := by simp only [c, hu, zero_add, pow_one]; ring
    · have : Ψh s * c = σ * Ψ s := by
        simp only [Ψh, hu, if_false, c, pow_succ]
        field_simp
      rw [this]; exact hle
  have hK : ∫⁻ h, ENNReal.ofReal (∏ B, Ψ1 (stB Y ch B T h)) ∂(run μ (K0 A ch hch) T) ≤
      ENNReal.ofReal (s0 ^ min (Fintype.card β) M * σ ^ M) := by
    have hsup := supProd hA μ hch (fun _ => Ψh) le_rfl (fun _ => hΨh0) (fun _ => hΨhm) hstep T
    have hi : ∏ _B : β, Ψh (init ι J (V × Λ)) = 1 := by simp [Ψh, nused, init]
    rw [hi, ENNReal.ofReal_one, one_pow, one_mul] at hsup
    have pw : ∀ h : Past A₀ Λ ι T, ENNReal.ofReal (∏ B, Ψ1 (stB Y ch B T h)) ≤
        ENNReal.ofReal (s0 ^ min (Fintype.card β) M * σ ^ M) *
          ENNReal.ofReal (∏ B, Ψh (stB Y ch B T h)) := fun h => by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [hfac, prod_mul_distrib, prod_pow_eq_pow_sum]
      have e1 : ∏ B, (if nused (stB Y ch B T h).1 = 0 then 1 else s0) = s0 ^ ntouch Y ch T h := by
        rw [prod_ite, prod_const_one, one_mul, prod_const]
        rfl
      rw [e1]
      have hn1 : ntouch Y ch T h ≤ min (Fintype.card β) M :=
        le_min (ntouch_le_card ch T h) (hNT T le_rfl h)
      have hn2 : ∑ B, nused (stB Y ch B T h).1 ≤ M := (sum_nused_le ch T h).trans (hMT h)
      have hp := prod_nonneg fun B (_ : B ∈ univ) => hΨh0 (stB Y ch B T h)
      exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ hs0 hn1)
        (pow_le_pow_right₀ hσ hn2) (by positivity) (by positivity)) hp
    calc ∫⁻ h, ENNReal.ofReal (∏ B, Ψ1 (stB Y ch B T h)) ∂(run μ (K0 A ch hch) T)
        ≤ ∫⁻ h, ENNReal.ofReal (s0 ^ min (Fintype.card β) M * σ ^ M) *
          ENNReal.ofReal (∏ B, Ψh (stB Y ch B T h)) ∂(run μ (K0 A ch hch) T) :=
          lintegral_mono pw
      _ = ENNReal.ofReal (s0 ^ min (Fintype.card β) M * σ ^ M) *
          ∫⁻ h, ENNReal.ofReal (∏ B, Ψh (stB Y ch B T h)) ∂(run μ (K0 A ch hch) T) :=
          lintegral_const_mul _ (Finset.measurable_prod _ fun B _ =>
            meas_state Y ch hch B T hΨhm).ennreal_ofReal
      _ ≤ ENNReal.ofReal (s0 ^ min (Fintype.card β) M * σ ^ M) * 1 := by gcongr
      _ = _ := mul_one _
  have hΛR1 : ∀ s, Rp S ρ A s - R1 s ≤ Λf s := fun s => by
    simp only [R1]; split
    · rw [sub_self]; exact hΛ0 s
    · exact hΛRp s
  have hdiff : ∫⁻ h, ∑ B, ENNReal.ofReal ((Rp S ρ A (stB Y ch B T h) - R1 (stB Y ch B T h)) *
      ∏ B' ∈ univ.erase B, Rp S ρ A (stB Y ch B' T h)) ∂(run μ (K0 A ch hch) T) ≤
      (min (Fintype.card β) M : ℕ) * ENNReal.ofReal eps := by
    rcases le_total (Fintype.card β) M with hb | hb
    · rw [min_eq_left hb]
      refine (lintegral_finsetSum _ fun B _ => ?_).trans_le ?_
      · exact (((meas_state Y ch hch B T hRpm).sub
          (meas_state Y ch hch B T hR1m)).mul (Finset.measurable_prod _ fun B' _ =>
            meas_state Y ch hch B' T hRpm)).ennreal_ofReal
      have each : ∀ B, ∫⁻ h, ENNReal.ofReal ((Rp S ρ A (stB Y ch B T h) - R1 (stB Y ch B T h)) *
          ∏ B' ∈ univ.erase B, Rp S ρ A (stB Y ch B' T h)) ∂(run μ (K0 A ch hch) T) ≤
          ENNReal.ofReal eps := by
        intro B
        let Φ : β → St ι J (V × Λ) → ℝ := fun B' => if B' = B then Λf else Rp S ρ A
        have hle : ∀ h : Past A₀ Λ ι T, (Rp S ρ A (stB Y ch B T h) - R1 (stB Y ch B T h)) *
            ∏ B' ∈ univ.erase B, Rp S ρ A (stB Y ch B' T h) ≤ ∏ B', Φ B' (stB Y ch B' T h) :=
          fun h => by
            rw [← Finset.mul_prod_erase _ _ (mem_univ B)]
            simp only [Φ, if_pos]
            have e : ∏ B' ∈ univ.erase B, (if B' = B then Λf else Rp S ρ A) (stB Y ch B' T h) =
                ∏ B' ∈ univ.erase B, Rp S ρ A (stB Y ch B' T h) :=
              prod_congr rfl fun B' hB' => by rw [if_neg (ne_of_mem_erase hB')]
            rw [e]
            exact mul_le_mul_of_nonneg_right (hΛR1 _) (prod_nonneg fun _ _ => hRp0 _)
        have hsup := supProd hA μ hch Φ le_rfl
          (fun B' s => by simp only [Φ]; split; exacts [hΛ0 s, hRp0 s])
          (fun B' d => by simp only [Φ]; split; exacts [hΛ.meas d, hRpm d])
          (fun t h B' j b hc => by
            simp only [Φ]
            split
            · exact ⟨fun l => hΛ.int _ j (b, l) (free_of_legal hLeg hc),
                hΛ.le _ j b (free_of_legal hLeg hc)⟩
            · exact ⟨fun l => hRps.int _ j (b, l) (free_of_legal hLeg hc),
                hRps.le _ j b (free_of_legal hLeg hc)⟩) T
        refine (lintegral_mono fun h => ENNReal.ofReal_le_ofReal (hle h)).trans (hsup.trans ?_)
        rw [ENNReal.ofReal_one, one_pow, one_mul]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.mul_prod_erase _ _ (mem_univ B)]
        simp only [Φ, if_pos]
        have e : ∏ B' ∈ univ.erase B, (if B' = B then Λf else Rp S ρ A) (init ι J (V × Λ)) = 1 :=
          prod_eq_one fun B' hB' => by rw [if_neg (ne_of_mem_erase hB'), hRp1]
        rw [e, mul_one]; exact hΛi
      calc ∑ B, ∫⁻ h, _ ∂(run μ (K0 A ch hch) T) ≤ ∑ _B : β, ENNReal.ofReal eps :=
            Finset.sum_le_sum fun B _ => each B
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    · rw [min_eq_right hb]
      have hcut := sumTouchM (Y := Y) hA hch hLeg hRps hRp0 hRp1 hΛ hΛ0 hΛi μ M T hNT
      refine le_trans (lintegral_mono fun h => ?_) (hcut.trans (le_of_eq (mul_comm _ _)))
      refine le_trans ?_ le_self_add
      refine Finset.sum_le_sum fun B _ => ?_
      by_cases hu : nused (stB Y ch B T h).1 = 0
      · simp [R1, hu]
      · simp only [R1, hu, if_false]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hΛRp _)
          (prod_nonneg fun _ _ => hRp0 _))
  refine core S hρ hA ha μ hch hLeg T hE R1 Ψ1 hR1m hΨ1m hR10 hR1le
    (fun h B => ?_) (by positivity) hK hdiff
  by_cases hu : nused (stB Y ch B T h).1 = 0
  · have hinit : stB Y ch B T h = init ι J (V × Λ) :=
      stB_init ch B T h ((Ad.Inter.nused_eq_zero _).1 hu)
    simp only [R1, Ψ1, hu, if_true]
    rw [hinit, hRp1, hQ1]; simp
  · simp only [R1, Ψ1, hu, if_false]; exact hRΨ _

end Mldsa.LawG.Lb
