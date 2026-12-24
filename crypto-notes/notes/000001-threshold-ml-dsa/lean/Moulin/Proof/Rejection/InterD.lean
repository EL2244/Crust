import Moulin.Proof.Nonce.Theorem
import Moulin.Proof.Outcomes.Asm
import Moulin.Proof.Outcomes.Block
import Moulin.Proof.Outcomes.Cap
import Moulin.Proof.Rejection.InterB
import Moulin.Proof.Rejection.InterC
open Shared
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal
set_option linter.unusedSectionVars false
namespace Moulin.Proof.Outcomes.Blocks
open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad Moulin.Proof.Renyi.Ad.Inter Moulin.Proof.Outcomes Moulin.Proof.Outcomes.InterD Moulin.Proof.Renyi.Ad.XL
variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V D : Type} [Countable V] [Fintype D] {Y : Layout ι J}
variable {β : Type} [Fintype β] [DecidableEq β] {A₀ : Type} [MeasurableSpace A₀]
variable {Ξ : Type} [Fintype Ξ]
variable {ρ : ℝ} {Smax cap : β → ℝ} {A : β → ActsD Y V D}
def ConclB (S : Src Ξ ι) (ρ : ℝ) (A : β → ActsD Y V D) (a : ℕ) (s0 σ eps : ℝ) : Prop :=
  ∀ (A₀ : Type) [MeasurableSpace A₀] (μ : Measure A₀)
    [IsProbabilityMeasure μ] (ch : ∀ t, HsD A₀ D ι t → Move β J V) (hch : ∀ t, Measurable (ch t)),
    LegalD ch → ∀ (T M : ℕ), (∀ h, (usedD ch T h).card ≤ M) →
      ∀ E : Set (HsD A₀ D ι T), MeasurableSet E →
      procB S ρ A μ ch hch T E ≤
        ENNReal.ofReal (s0 ^ min (Fintype.card β) M * σ ^ M) ^ (1 / (a : ℝ)) *
            procB S ρ (fun B => (A B).sim) μ ch hch T E ^ (((a : ℝ) - 1) / a) +
          (min (Fintype.card β) M : ℕ) * ENNReal.ofReal eps
theorem interB (S : Src Ξ ι) {a : ℕ} {s0 σ eps : ℝ} (hρ : ρ ^ 2 < 1) (h0 : ∀ B j a d, 0 ≤ (A B).g j a d)
    (hpos : ∀ B j a, 0 < ∑ d, (A B).g j a d) (hlt : ∀ B j a, ∑ d, (A B).g j a d < 1)
    (hp0 : ∀ B j a d x, 0 ≤ (A B).p j a d x) (hp1 : ∀ B j a x, ∑ d, (A B).p j a d x ≤ 1)
    (hshut : ∀ B j a d x, (A B).g j a d = 0 → (A B).p j a d x = 0)
    (hbe : ∀ B j b x, 0 ≤ (A B).beL ρ (Smax B) (cap B) j b x) (ha : 2 ≤ a) (hs0 : 1 ≤ s0) (hσ : 1 ≤ σ)
    (heps : 0 ≤ eps) (hBP : ∀ B, BlockPotD S ρ (Smax B) (cap B) (A B) a s0 σ eps) : ConclB S ρ A a s0 σ eps := by
  choose R' Ψ Λ hR'm hR'0 hR'le hRΨ hΨ hΨi hΛ hΛ0 hΛd hΛi using hBP
  intro A₀ _ μ _ ch hch hLeg T M hMT E hE
  classical
  have hg0' : ∀ B j b, 0 < ((A B).lab ρ (Smax B) (cap B)).g j b := fun B j b => hpos B j b.1
  have hg1' : ∀ B j b, ((A B).lab ρ (Smax B) (cap B)).g j b < 1 := fun B j b => hlt B j b.1
  have hL : SpecLik ι J (V × D) := specLik
  have hQpos : ∀ B s, 0 < Rp S ρ ((A B).lab ρ (Smax B) (cap B)).sim s := fun B => Rp_sim_pos hL S hρ (hg0' B) (hg1' B)
  have hRp0 : ∀ B s, 0 ≤ RpL S ρ (Smax B) (cap B) (A B) s := fun B =>
    RpL_nonneg hρ (h0 B) (hpos B) (hlt B) (hp0 B) (hbe B) S
  have hRpm := fun B => RpL_meas (Smax := Smax B) (cap := cap B) (A := A B) hρ (hpos B) (hlt B) S
  have hRp1 := fun B => RpL_init (Smax := Smax B) (cap := cap B) (A := A B) hρ (hpos B) (hlt B) S
  have hQ1 := fun B => Rp_init hL S hρ (A := ((A B).lab ρ (Smax B) (cap B)).sim) (hg0' B) (hg1' B)
  have hΨ0 : ∀ B s, 0 ≤ Ψ B s := fun B s => (div_nonneg (pow_nonneg (hR'0 B s) _)
    (pow_nonneg (hQpos B s).le _)).trans (hRΨ B s)
  have hs0p : 0 < s0 := by linarith
  have hσp : 0 < σ := by linarith
  let R1 : β → St ι J (V × D) → ℝ := fun B s => if nused s.1 = 0 then RpL S ρ (Smax B) (cap B) (A B) s else R' B s
  let Ψ1 : β → St ι J (V × D) → ℝ := fun B s => if nused s.1 = 0 then 1 else Ψ B s
  let Ψh : β → St ι J (V × D) → ℝ := fun B s => if nused s.1 = 0 then 1 else Ψ B s / (s0 * σ ^ nused s.1)
  have hR1m : ∀ B d, Measurable fun y => R1 B (d, y) := fun B d => by
    by_cases h : nused d = 0
    · simpa [R1, h] using hRpm B d
    · simpa [R1, h] using hR'm B d
  have hΨ1m : ∀ B d, Measurable fun y => Ψ1 B (d, y) := fun B d => by
    by_cases h : nused d = 0
    · simp [Ψ1, h]
    · simpa [Ψ1, h] using (hΨ B).meas d
  have hΨhm : ∀ B d, Measurable fun y => Ψh B (d, y) := fun B d => by
    by_cases h : nused d = 0
    · simp [Ψh, h]
    · simpa [Ψh, h] using ((hΨ B).meas d).div_const _
  have hR10 : ∀ B s, 0 ≤ R1 B s := fun B s => by simp only [R1]; split; exacts [hRp0 B s, hR'0 B s]
  have hR1le : ∀ B s, R1 B s ≤ RpL S ρ (Smax B) (cap B) (A B) s := fun B s => by
    simp only [R1]; split; exacts [le_rfl, hR'le B s]
  have hΨh0 : ∀ B s, 0 ≤ Ψh B s := fun B s => by
    simp only [Ψh]; split
    · exact zero_le_one
    · exact div_nonneg (hΨ0 B s) (by positivity)
  have hfac : ∀ B s, Ψ1 B s = (if nused s.1 = 0 then 1 else s0) * σ ^ nused s.1 * Ψh B s := fun B s => by
    simp only [Ψ1, Ψh]
    by_cases h : nused s.1 = 0
    · simp [h]
    · simp only [h, if_false]
      field_simp
  have hstep : ∀ t (h : HsL A₀ D ι t) B j a, ch t (projH t h) = (some (B, j, a) : Option (β × J × V)) →
      (∀ d, Integrable (fun z => Ψh B (accU Y (stL Y ch B t h) j (a, d) z)) (γ ι)) ∧
      (A B).EstepD ρ (Smax B) (cap B) (Ψh B) (stL Y ch B t h) j a ≤ 1 * Ψh B (stL Y ch B t h) := by
    intro t h B j a hc
    have hfree := free_of_legalL (Y := Y) hLeg hc
    have one : ∀ d, Integrable (fun z => Ψh B (accU Y (stL Y ch B t h) j (a, d) z)) (γ ι) ∧
        Estep ((A B).lab ρ (Smax B) (cap B)) (Ψh B) (stL Y ch B t h) j (a, d) ≤ Ψh B (stL Y ch B t h) := by
      intro d
      set s := stL Y ch B t h with hsdef
      have h1 : ∀ z, nused (accU Y s j (a, d) z).1 = nused s.1 + 1 := fun z =>
        XL.nused_acc s j hfree (a, d) z
      have h2 : nused (rejU s j (a, d)).1 = nused s.1 + 1 := XL.nused_rej s j hfree (a, d)
      set c := s0 * σ ^ (nused s.1 + 1)
      have hc0 : 0 < c := by positivity
      have ea : ∀ z, Ψh B (accU Y s j (a, d) z) = Ψ B (accU Y s j (a, d) z) / c := fun z => by
        simp only [Ψh, h1 z, Nat.add_one_ne_zero, if_false]; rfl
      have er : Ψh B (rejU s j (a, d)) = Ψ B (rejU s j (a, d)) / c := by
        simp only [Ψh, h2, Nat.add_one_ne_zero, if_false]; rfl
      have hint : Integrable (fun z => Ψh B (accU Y s j (a, d) z)) (γ ι) := by
        simp only [ea]; exact ((hΨ B).int s j (a, d) hfree).div_const _
      refine ⟨hint, ?_⟩
      have eE : Estep ((A B).lab ρ (Smax B) (cap B)) (Ψh B) s j (a, d) =
          Estep ((A B).lab ρ (Smax B) (cap B)) (Ψ B) s j (a, d) / c := by
        simp only [Estep, ea, er, integral_div]
        ring
      rw [eE, div_le_iff₀ hc0]
      have hle := (hΨ B).le s j (a, d) hfree
      by_cases hu : nused s.1 = 0
      · have hinit : s = init ι J (V × D) := stL_init ch B t h ((nused_eq_zero _).1 hu)
        have : Ψh B s = 1 := by simp [Ψh, hu]
        rw [this, one_mul]
        calc Estep ((A B).lab ρ (Smax B) (cap B)) (Ψ B) s j (a, d) ≤ σ * Ψ B s := hle
          _ ≤ σ * s0 := by rw [hinit]; gcongr; exact hΨi B
          _ = c := by simp only [c, hu, zero_add, pow_one]; ring
      · have : Ψh B s * c = σ * Ψ B s := by
          simp only [Ψh, hu, if_false, c, pow_succ]
          field_simp
        rw [this]; exact hle
    refine ⟨fun d => (one d).1, ?_⟩
    rw [one_mul]
    calc (A B).EstepD ρ (Smax B) (cap B) (Ψh B) (stL Y ch B t h) j a ≤ ∑ d, (A B).w j a d * Ψh B (stL Y ch B t h) :=
          sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (one d).2 (w_nonneg (h0 B) j a d)
      _ = Ψh B (stL Y ch B t h) := by rw [← sum_mul, sum_w (hpos B), one_mul]
  have hK : ∫⁻ h, ENNReal.ofReal (∏ B, Ψ1 B (stL Y ch B T h))
      ∂(Mldsa.Renyi.law μ (K0B A ρ Smax cap ch hch) T) ≤
      ENNReal.ofReal (s0 ^ min (Fintype.card β) M * σ ^ M) := by
    have hsup := supProdB (ρ := ρ) (Smax := Smax) (cap := cap) h0 hpos hlt μ hch Ψh le_rfl
      hΨh0 hΨhm hstep T
    have hi : ∏ B : β, Ψh B (init ι J (V × D)) = 1 := by simp [Ψh, nused, init]
    rw [hi, ENNReal.ofReal_one, one_pow, one_mul] at hsup
    have pw : ∀ h : HsL A₀ D ι T, ENNReal.ofReal (∏ B, Ψ1 B (stL Y ch B T h)) ≤
        ENNReal.ofReal (s0 ^ min (Fintype.card β) M * σ ^ M) *
          ENNReal.ofReal (∏ B, Ψh B (stL Y ch B T h)) := fun h => by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [hfac, prod_mul_distrib, prod_pow_eq_pow_sum]
      have e1 : ∏ B, (if nused (stL Y ch B T h).1 = 0 then 1 else s0) = s0 ^ ntouchL Y ch T h := by
        rw [prod_ite, prod_const_one, one_mul, prod_const]
        rfl
      rw [e1]
      have hn1 : ntouchL Y ch T h ≤ min (Fintype.card β) M := ntouchL_le ch T h (hMT (projH T h))
      have hn2 : ∑ B, nused (stL Y ch B T h).1 ≤ M := (sum_nusedL_le ch T h).trans (hMT _)
      have hp := prod_nonneg fun B (_ : B ∈ univ) => hΨh0 B (stL Y ch B T h)
      exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ hs0 hn1)
        (pow_le_pow_right₀ hσ hn2) (by positivity) (by positivity)) hp
    calc ∫⁻ h, ENNReal.ofReal (∏ B, Ψ1 B (stL Y ch B T h)) ∂(Mldsa.Renyi.law μ (K0B A ρ Smax cap ch hch) T)
        ≤ ∫⁻ h, ENNReal.ofReal (s0 ^ min (Fintype.card β) M * σ ^ M) *
          ENNReal.ofReal (∏ B, Ψh B (stL Y ch B T h)) ∂(Mldsa.Renyi.law μ (K0B A ρ Smax cap ch hch) T) :=
          lintegral_mono pw
      _ = ENNReal.ofReal (s0 ^ min (Fintype.card β) M * σ ^ M) *
          ∫⁻ h, ENNReal.ofReal (∏ B, Ψh B (stL Y ch B T h))
            ∂(Mldsa.Renyi.law μ (K0B A ρ Smax cap ch hch) T) :=
          lintegral_const_mul _ (Finset.measurable_prod _ fun B _ =>
            meas_stateL Y ch hch B T (hΨhm B)).ennreal_ofReal
      _ ≤ ENNReal.ofReal (s0 ^ min (Fintype.card β) M * σ ^ M) * 1 := by gcongr
      _ = _ := mul_one _
  have hdiff := cutB hρ h0 hpos hlt hp0 hp1 hshut hbe S μ hch hLeg hMT R1 Λ hR1m
    (fun B s hs => by simp only [R1, if_pos hs, sub_self, le_refl]) hΛ hΛ0
    (fun B s => by
      simp only [R1]
      split
      · rw [sub_self]; exact hΛ0 B s
      · exact hΛd B s) heps hΛi
  refine coreB hρ h0 hpos hlt hp0 hp1 hshut hbe ha S μ hch hLeg T hE R1 Ψ1 hR1m hΨ1m hR10 hR1le
    (fun h B => ?_) (by positivity) hK hdiff
  by_cases hu : nused (stL Y ch B T h).1 = 0
  · have hinit := stL_init ch B T h ((nused_eq_zero _).1 hu)
    simp only [R1, Ψ1, hu, if_true]
    rw [hinit, hRp1, hQ1]; simp
  · simp only [R1, Ψ1, hu, if_false]; exact hRΨ _ _

theorem blockPot [Nonempty D] {S : Src Ξ ι} {ρ bb Smax cap gb cb ρ0 s0 σ eps : ℝ} {d : ℕ → ℝ} {U : Matrix ι ι ℝ}
    {A : ActsD Y V D} {c : StepC} {P : Type} [Fintype P] {nc : NormC P} {n a2 : ℕ} (h0 : 0 < ρ) (h1 : ρ < 1) (hU : Flat U)
    (hρ0 : 0 ≤ ρ0) (hn : Fintype.card J ≤ n) (hcb : cb * (1 + ρ0) ≤ 1) (hG : GateD ρ bb Smax cap gb cb ρ0 A)
    (hS : StepOK ρ Smax cap gb ρ0 A.one c) (hN0 : NormOK (S.F ρ) d U nc)
    (hC : Close2 n (Fintype.card ι) a2 gb cb ρ0 c nc s0 σ eps) : BlockPotD S ρ Smax cap A (a2 + 2) s0 σ eps := by
  have hN := hN0
  classical
  have hGL := gate_lab hG hρ0 hcb
  have hSL := stepOK_lab (ρ := ρ) (Smax := Smax) (cap := cap) hS
  obtain ⟨Cs, Ψ, e1, hCm, hΨ0, hRΨ, hΨs, hΨi, ⟨Λp, hΛps, hΛp0, hΛpd, hΛpi⟩, he1⟩ :=
    (specBlockR : SpecBlockR Ξ ι J (V × D)) Y S ρ bb Smax cap gb cb ρ0 s0 σ eps d U (A.lab ρ Smax cap) c P nc n a2 h0 h1 hU hρ0 hn hGL hSL hN hC
  obtain ⟨⟨G, hGt, hF, hGN⟩, -, -⟩ := hN
  obtain ⟨sβ, -, sμ1, s1c, s2c, s1r, s2r, s1t, s2t, smc, -, -, -, -, -, -⟩ := hC.signs
  obtain ⟨e1', e2', e3', e4'⟩ := hC.hη1
  have hn' : (Fintype.card J : ℝ) ≤ n := by exact_mod_cast hn
  have hη1 : 0 ≤ hC.η1 := hρ0.trans e1'
  have hnm : 0 ≤ n * hC.mc := by positivity
  have hμ' : (1 + c.μ1) ^ Fintype.card J ≤ 1 + hC.μ := (pow_le_pow_right₀ (by linarith) hn).trans hC.hμ
  have hω : c.ω1 ^ Fintype.card J ≤ hC.ω := (pow_le_pow_right₀ hSL.one_le hn).trans hC.hω
  have heb : Real.exp (Fintype.card J * c.β) ≤ hC.eb :=
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hn' sβ)).trans hC.heb
  have Cx : XL.Ctx S ρ bb Smax cap gb cb ρ0 hC.η1 hC.η hC.μ hC.ω hC.eb hC.mc (A.lab ρ Smax cap) c P nc G
      hC.tc hC.tt :=
    ⟨specLik, specIdealA, specPot, specTame Ξ ι J (V × D), specPrim ι J (V × D), specPair ι J (V × D),
      h0, h1, hC.gb_lt, hC.cb_lt, hρ0, hGL, hSL, hGt, hF, hC.q_pos, hC.N_pos, hGN, e1', e2',
      (pow_le_pow_right₀ (by linarith) hn).trans e3', by linarith, sμ1, hμ', hω, sβ, heb, s1c, s2c, s1r,
      s2r, s1t, s2t, hC.tc_pos, hC.tt_pos, hC.tc_lt, smc, hC.hmc⟩
  obtain ⟨hRgm, -, hRg, Λc, hΛc, hΛc0, hΛcd, hΛci⟩ :=
    specCapD Y S ρ bb Smax cap gb cb ρ0 hC.η1 hC.η hC.μ hC.ω hC.eb hC.mc A c P nc G hC.tc hC.tt hG hcb Cx
  have hQ : ∀ s, 0 < Rp S ρ (A.lab ρ Smax cap).sim s := Cx.ideal.2.2.1
  have hRp_ge : ∀ s, 0 ≤ RpL S ρ Smax cap A s := fun s => (hRg s).1.trans (hRg s).2.2
  have hterm : 0 ≤ (1 + hC.η) * (c.m1t * (1 + hC.μ + ∑ π, hC.tt π) + c.m2t * zOf nc hC.ω hC.eb hC.tt) := by
    have := Cx.η_nn
    have := Cx.μ_nn
    have hT : 0 ≤ ∑ π, hC.tt π := sum_nonneg fun π _ => (hC.tt_pos π).le
    have hz : 0 ≤ zOf nc hC.ω hC.eb hC.tt := sum_nonneg fun π _ => by
      have := hC.tt_pos π; have := hC.N_pos π; have := Cx.ω_ge
      have : 0 ≤ hC.eb := (Real.exp_pos _).le.trans heb
      positivity
    exact mul_nonneg (by linarith) (add_nonneg (mul_nonneg s1t (by linarith)) (mul_nonneg s2t hz))
  have hBP : BlockPotD S ρ Smax cap A (a2 + 2) s0 σ eps := by
    refine ⟨fun s => if Cs s then RgL S ρ Smax cap A s else 0, Ψ, fun s => Λc s + Λp s,
      fun dd => Measurable.ite (hCm dd) (hRgm dd) measurable_const, fun s => ?_, fun s => ?_,
      fun s => ?_, hΨs, hΨi, supGD_add hΛc (supGD_of hG.g_nonneg hG.g_pos hΛps),
      fun s => add_nonneg (hΛc0 s) (hΛp0 s), fun s => ?_, ?_⟩
    · dsimp only; split
      · exact (hRg s).1
      · exact le_rfl
    · dsimp only; split
      · exact (hRg s).2.2
      · exact hRp_ge s
    · dsimp only; split
      · next h =>
        refine le_trans ?_ (hRΨ s h)
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (hRg s).1 (hRg s).2.1 _) (pow_nonneg (hQ s).le _)
      · rw [zero_pow (by omega), zero_div]
        exact hΨ0 s
    · dsimp only; split
      · next h => have := hΛcd s; have := hΛp0 s; linarith
      · next h =>
        have h1 := hΛcd s
        have h2 := hΛpd s
        simp only [if_neg h] at h2
        have h3 := (hRg s).2.1
        linarith
    · have := mul_le_mul_of_nonneg_right hn' hterm
      linarith
  exact hBP
end Moulin.Proof.Outcomes.Blocks
namespace Moulin.Proof.Nonce
open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad Moulin.Proof.Outcomes Moulin.Proof.Outcomes.Blocks
theorem blocks {ι J Act D β : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] [Countable Act] [Fintype D]
    [Nonempty D] [Fintype β] [DecidableEq β] {Y : Layout ι J} {U : Matrix ι ι ℝ} {A : β → ActsD Y Act D}
    {bb Smax cap ρ0 : β → ℝ} (hH : Fintype.card ι = 11264) (hU : Flat U) (hJ : Fintype.card J ≤ 4) (hb0 : ∀ B, 0 < bb B)
    (hb : ∀ B, bb B ^ 2 * (161 / 160) ≤ 99 / 25000) (h9 : ∀ B, 8999995 / 1000000 * bb B ≤ Smax B)
    (hcap : ∀ B, 167996 / 10000 * bb B ≤ cap B) (h0 : ∀ B, 0 ≤ ρ0 B) (h1 : ∀ B, ρ0 B ≤ 1 / 2 ^ 41)
    (hG : ∀ B, GateD rho (bb B) (Smax B) (cap B) (369 / 500) (989 / 1000) (ρ0 B) (A B)) :
    ConclB (srcG law rho U) rho A 512 s0q sigq epsq := by
  have hρ : 0 < rho := Real.sqrt_pos.2 (by norm_num)
  have hcb (B) : (989 / 1000 : ℝ) * (1 + ρ0 B) ≤ 1 := by
    have : ρ0 B ≤ 1 / 1000 := (h1 B).trans (by norm_num)
    nlinarith
  rw [s0q_eq, sigq_eq, epsq_eq]
  refine interB (Smax := Smax) (cap := cap) _ (by rw [rho_sq]; norm_num) (fun B => (hG B).g_nonneg) (fun B => (hG B).g_pos)
    (fun B j a => ((hG B).g_le j a).trans_lt (by norm_num)) (fun B => (hG B).nonneg) (fun B => (hG B).le_one)
    (fun B => (hG B).shut) (fun B => beL_nonneg (hG B) (h0 B) (hcb B)) (by norm_num)
    (by exact_mod_cast (by decide +kernel : (1 : ℚ) ≤ C2.Cl.s0q))
    (by exact_mod_cast (by decide +kernel : (1 : ℚ) ≤ C2.Cl.sigq))
    (by exact_mod_cast (by decide +kernel : (0 : ℚ) ≤ C2.Cl.epsq)) fun B => ?_
  have hS := StepP.stepMoulinTracked' hρ rho_sq (hb0 B) (by linarith [hb B]) (h9 B) (hcap B) (h0 B) ((h1 B).trans (by norm_num))
    (gate_one (hG B))
  have hC := C2.close2 (gb := 369 / 500) (cb := 989 / 1000) (ρ0 := ρ0 B) (c := StepP.cH) (by norm_num)
    (by norm_num [C2.Cl.gbq]) (by norm_num) (by norm_num [C2.Cl.cbq]) (h0 B) (by simpa [C2.Cl.r0q] using h1 B) stepB
  rw [← hH] at hC
  exact blockPot (a2 := 510) hρ rho_lt hU (h0 B) hJ (hcb B) (hG B) hS
    (normOK_src law hρ.le rho_lt ⟨hH, hU, dbh⟩ specRem) hC
end Moulin.Proof.Nonce
