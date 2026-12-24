import Moulin.Model.Renyi.Conclusion
import Moulin.Proof.Renyi.AdInter
import Moulin.Proof.Renyi.AdInterMCut
import Moulin.Proof.Renyi.AdTameUpd
open Shared.Mldsa

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Moulin.Proof.Renyi.Ad

open Moulin.Proof.Renyi.Ad.Inter Moulin.Proof.Renyi.Ad.InterM

variable {Ξ ι J V : Type} [Fintype Ξ] [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [Countable V]

theorem specInterM (hL : SpecLik ι J V) : SpecInterM Ξ ι J V := by
  intro Y S ρ A a s0 σ eps hρ hg0 hg1 hp0 hp1 ha hs0 hσ heps hBP
  obtain ⟨R', Ψ, hR'm, hR'0, hR'le, hRΨ, hΨ, hΨi, Λ, hΛ, hΛ0, hΛd, hΛi⟩ := hBP
  intro β _ _ A₀ _ μ _ ch hch hLeg T M hMT E hE
  classical
  have hgs0 : ∀ j b, 0 ≤ A.g j b := fun j b => (hg0 j b).le
  have hgs1 : ∀ j b, A.g j b ≤ 1 := fun j b => (hg1 j b).le
  have hQpos : ∀ s, 0 < Rp S ρ A.sim s := Rp_sim_pos hL S hρ hg0 hg1
  have hRp0 : ∀ s, 0 ≤ Rp S ρ A s := Rp_nonneg hρ hg0 hg1 hp0 hp1
  have hRpm := Rp_meas hL S hρ hg0 hg1 (A := A)
  have hRps := Rp_sup hL S hρ hg0 hg1 (A := A)
  have hRp1 := Rp_init hL S hρ hg0 hg1 (A := A)
  have hQ1 := Rp_init hL S hρ hg0 hg1 (A := A.sim)
  have hΨ0 : ∀ s, 0 ≤ Ψ s := fun s => (div_nonneg (pow_nonneg (hR'0 s) _)
    (pow_nonneg (hQpos s).le _)).trans (hRΨ s)
  have hΛRp : ∀ s, Rp S ρ A s - R' s ≤ Λ s := hΛd
  have hs0p : 0 < s0 := by linarith
  have hσp : 0 < σ := by linarith
  have hU : ∀ t ≤ T, ∀ h : Hs A₀ ι t, (used ch t h).card ≤ M := used_le ch T hMT
  have hNT : ∀ t ≤ T, ∀ h : Hs A₀ ι t, ntouch Y ch t h ≤ M := fun t ht h =>
    (ntouch_le_sum ch t h).trans ((sum_nused_le ch t h).trans (hU t ht h))
  let R1 : St ι J V → ℝ := fun s => if nused s.1 = 0 then Rp S ρ A s else R' s
  let Ψ1 : St ι J V → ℝ := fun s => if nused s.1 = 0 then 1 else Ψ s
  let Ψh : St ι J V → ℝ := fun s => if nused s.1 = 0 then 1 else Ψ s / (s0 * σ ^ nused s.1)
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
  have hnu : ∀ (s : St ι J V) j b, s.1 j = none → (∀ z, nused (accU Y s j b z).1 = nused s.1 + 1) ∧
      nused (rejU s j b).1 = nused s.1 + 1 := fun s j b hs =>
    ⟨fun z => Upd.nused_upd s.1 j hs (b, true), Upd.nused_upd s.1 j hs (b, false)⟩
  have hstep : ∀ t (h : Hs A₀ ι t) B j b, ch t h = (some (B, j, b) : Option (β × J × V)) →
      Integrable (fun z => Ψh (accU Y (stB Y ch B t h) j b z)) (γ ι) ∧
      Estep A Ψh (stB Y ch B t h) j b ≤ 1 * Ψh (stB Y ch B t h) := by
    intro t h B j b hc
    have hfree := free_of_legal (Y := Y) hLeg hc
    set s := stB Y ch B t h
    obtain ⟨h1, h2⟩ := hnu s j b hfree
    set c := s0 * σ ^ (nused s.1 + 1)
    have hc0 : 0 < c := by positivity
    have ea : ∀ z, Ψh (accU Y s j b z) = Ψ (accU Y s j b z) / c := fun z => by
      simp only [Ψh, h1 z, Nat.add_one_ne_zero, if_false]; rfl
    have er : Ψh (rejU s j b) = Ψ (rejU s j b) / c := by
      simp only [Ψh, h2, Nat.add_one_ne_zero, if_false]; rfl
    have hint : Integrable (fun z => Ψh (accU Y s j b z)) (γ ι) := by
      simp only [ea]; exact (hΨ.int s j b hfree).div_const _
    refine ⟨hint, ?_⟩
    have eE : Estep A Ψh s j b = Estep A Ψ s j b / c := by
      simp only [Estep, ea, er, integral_div]
      ring
    rw [eE, one_mul, div_le_iff₀ hc0]
    have hle := hΨ.le s j b hfree
    by_cases hu : nused s.1 = 0
    · have hinit : s = init ι J V := stB_init ch B t h ((nused_eq_zero _).1 hu)
      have : Ψh s = 1 := by simp [Ψh, hu]
      rw [this, one_mul]
      calc Estep A Ψ s j b ≤ σ * Ψ s := hle
        _ ≤ σ * s0 := by rw [hinit]; gcongr
        _ = c := by simp only [c, hu, zero_add, pow_one]; ring
    · have : Ψh s * c = σ * Ψ s := by
        simp only [Ψh, hu, if_false, c, pow_succ]
        field_simp
      rw [this]; exact hle
  have hK : ∫⁻ h, ENNReal.ofReal (∏ B, Ψ1 (stB Y ch B T h)) ∂(Renyi.law μ (K0 A ch hch) T) ≤
      ENNReal.ofReal (s0 ^ min (Fintype.card β) M * σ ^ M) := by
    have hsup := supProd hgs0 hgs1 μ hch (fun _ => Ψh) le_rfl (fun _ => hΨh0) (fun _ => hΨhm)
      hstep T
    have hi : ∏ _B : β, Ψh (init ι J V) = 1 := by simp [Ψh, nused, init]
    rw [hi, ENNReal.ofReal_one, one_pow, one_mul] at hsup
    have pw : ∀ h : Hs A₀ ι T, ENNReal.ofReal (∏ B, Ψ1 (stB Y ch B T h)) ≤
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
    calc ∫⁻ h, ENNReal.ofReal (∏ B, Ψ1 (stB Y ch B T h)) ∂(Renyi.law μ (K0 A ch hch) T)
        ≤ ∫⁻ h, ENNReal.ofReal (s0 ^ min (Fintype.card β) M * σ ^ M) *
          ENNReal.ofReal (∏ B, Ψh (stB Y ch B T h)) ∂(Renyi.law μ (K0 A ch hch) T) :=
          lintegral_mono pw
      _ = ENNReal.ofReal (s0 ^ min (Fintype.card β) M * σ ^ M) *
          ∫⁻ h, ENNReal.ofReal (∏ B, Ψh (stB Y ch B T h)) ∂(Renyi.law μ (K0 A ch hch) T) :=
          lintegral_const_mul _ (Finset.measurable_prod _ fun B _ =>
            meas_state Y ch hch B T hΨhm).ennreal_ofReal
      _ ≤ ENNReal.ofReal (s0 ^ min (Fintype.card β) M * σ ^ M) * 1 := by gcongr
      _ = _ := mul_one _
  have hΛR1 : ∀ s, Rp S ρ A s - R1 s ≤ Λ s := fun s => by
    simp only [R1]; split
    · rw [sub_self]; exact hΛ0 s
    · exact hΛRp s
  have hdiff : ∫⁻ h, ∑ B, ENNReal.ofReal ((Rp S ρ A (stB Y ch B T h) - R1 (stB Y ch B T h)) *
      ∏ B' ∈ univ.erase B, Rp S ρ A (stB Y ch B' T h)) ∂(Renyi.law μ (K0 A ch hch) T) ≤
      (min (Fintype.card β) M : ℕ) * ENNReal.ofReal eps := by
    rcases le_total (Fintype.card β) M with hb | hb
    ·
      rw [min_eq_left hb]
      refine (lintegral_finsetSum _ fun B _ => ?_).trans_le ?_
      · exact (((meas_state Y ch hch B T hRpm).sub
          (meas_state Y ch hch B T hR1m)).mul (Finset.measurable_prod _ fun B' _ =>
            meas_state Y ch hch B' T hRpm)).ennreal_ofReal
      have each : ∀ B, ∫⁻ h, ENNReal.ofReal ((Rp S ρ A (stB Y ch B T h) - R1 (stB Y ch B T h)) *
          ∏ B' ∈ univ.erase B, Rp S ρ A (stB Y ch B' T h)) ∂(Renyi.law μ (K0 A ch hch) T) ≤
          ENNReal.ofReal eps := by
        intro B
        let Φ : β → St ι J V → ℝ := fun B' => if B' = B then Λ else Rp S ρ A
        have hle : ∀ h : Hs A₀ ι T, (Rp S ρ A (stB Y ch B T h) - R1 (stB Y ch B T h)) *
            ∏ B' ∈ univ.erase B, Rp S ρ A (stB Y ch B' T h) ≤ ∏ B', Φ B' (stB Y ch B' T h) :=
          fun h => by
            rw [← Finset.mul_prod_erase _ _ (mem_univ B)]
            simp only [Φ, if_pos]
            have e : ∏ B' ∈ univ.erase B, (if B' = B then Λ else Rp S ρ A) (stB Y ch B' T h) =
                ∏ B' ∈ univ.erase B, Rp S ρ A (stB Y ch B' T h) :=
              prod_congr rfl fun B' hB' => by rw [if_neg (ne_of_mem_erase hB')]
            rw [e]
            exact mul_le_mul_of_nonneg_right (hΛR1 _) (prod_nonneg fun _ _ => hRp0 _)
        have hsup := supProd hgs0 hgs1 μ hch Φ le_rfl
          (fun B' s => by simp only [Φ]; split; exacts [hΛ0 s, hRp0 s])
          (fun B' d => by simp only [Φ]; split; exacts [hΛ.meas d, hRpm d])
          (fun t h B' j b hc => by
            simp only [Φ]
            split
            · exact ⟨hΛ.int _ j b (free_of_legal hLeg hc), hΛ.le _ j b (free_of_legal hLeg hc)⟩
            · exact ⟨hRps.int _ j b (free_of_legal hLeg hc),
                hRps.le _ j b (free_of_legal hLeg hc)⟩) T
        refine (lintegral_mono fun h => ENNReal.ofReal_le_ofReal (hle h)).trans (hsup.trans ?_)
        rw [ENNReal.ofReal_one, one_pow, one_mul]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.mul_prod_erase _ _ (mem_univ B)]
        simp only [Φ, if_pos]
        have e : ∏ B' ∈ univ.erase B, (if B' = B then Λ else Rp S ρ A) (init ι J V) = 1 :=
          prod_eq_one fun B' hB' => by rw [if_neg (ne_of_mem_erase hB'), hRp1]
        rw [e, mul_one]; exact hΛi
      calc ∑ B, ∫⁻ h, _ ∂(Renyi.law μ (K0 A ch hch) T) ≤ ∑ _B : β, ENNReal.ofReal eps :=
            Finset.sum_le_sum fun B _ => each B
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ·
      rw [min_eq_right hb]
      have hcut := sumTouchM (Y := Y) hgs0 hgs1 hch hLeg hRps hRp0 hRp1 hΛ hΛ0 hΛi μ M T hNT
      refine le_trans (lintegral_mono fun h => ?_) (hcut.trans (le_of_eq (mul_comm _ _)))
      refine le_trans ?_ le_self_add
      refine Finset.sum_le_sum fun B _ => ?_
      by_cases hu : nused (stB Y ch B T h).1 = 0
      · simp [R1, hu]
      · simp only [R1, hu, if_false]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hΛRp _)
          (prod_nonneg fun _ _ => hRp0 _))
  refine core hL S hρ hg0 hg1 hp0 hp1 ha μ hch hLeg T hE R1 Ψ1 hR1m hΨ1m hR10 hR1le hΨ10
    (fun h B => ?_) (by positivity) hK hdiff
  by_cases hu : nused (stB Y ch B T h).1 = 0
  · have hinit : stB Y ch B T h = init ι J V := stB_init ch B T h ((nused_eq_zero _).1 hu)
    simp only [R1, Ψ1, hu, if_true]
    rw [hinit, hRp1, hQ1]; simp
  · simp only [R1, Ψ1, hu, if_false]; exact hRΨ _

end Moulin.Proof.Renyi.Ad
