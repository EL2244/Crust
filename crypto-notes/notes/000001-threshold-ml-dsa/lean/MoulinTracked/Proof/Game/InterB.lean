import MoulinTracked.Proof.Game.InterA
open Shared
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal
set_option linter.unusedSectionVars false
namespace MoulinTracked.Proof.Closing
open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad Moulin.Proof.Renyi.Ad.Inter Moulin.Proof.Outcomes Moulin.Proof.Outcomes.InterD Moulin.Proof.Outcomes.Blocks
variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V D : Type} [Countable V] [Fintype D] {Y : Layout ι J}
variable {β : Type} [Fintype β] [DecidableEq β] {A₀ : Type} [MeasurableSpace A₀]
variable {Ξ : Type} [Fintype Ξ]
variable {ρ : ℝ} {Smax cap : β → ℝ} {A : β → ActsD Y V D}

def ConclF (S : β → Src Ξ ι) (ρ : ℝ) (A : β → ActsD Y V D) (a : ℕ) (s0 : β → ℝ) (σ : ℝ) (eps : β → ℝ) : Prop :=
  ∀ (A₀ : Type) [MeasurableSpace A₀] (μ : Measure A₀) [IsProbabilityMeasure μ]
    (ch : ∀ t, HsD A₀ D ι t → Move β J V) (hch : ∀ t, Measurable (ch t)),
    LegalD ch → ∀ (T M : ℕ), (∀ h, (usedD ch T h).card ≤ M) →
      ∀ E : Set (HsD A₀ D ι T), MeasurableSet E →
      procF S ρ A μ ch hch T E ≤
        ENNReal.ofReal ((∏ B, s0 B) * σ ^ M) ^ (1 / (a : ℝ)) *
            procF S ρ (fun B => (A B).sim) μ ch hch T E ^ (((a : ℝ) - 1) / a) +
          ∑ B, ENNReal.ofReal (eps B)

theorem interF (S : β → Src Ξ ι) {a : ℕ} {s0 eps : β → ℝ} {σ : ℝ} (hρ : ρ ^ 2 < 1)
    (h0 : ∀ B j a d, 0 ≤ (A B).g j a d)
    (hpos : ∀ B j a, 0 < ∑ d, (A B).g j a d) (hlt : ∀ B j a, ∑ d, (A B).g j a d < 1)
    (hp0 : ∀ B j a d x, 0 ≤ (A B).p j a d x) (hp1 : ∀ B j a x, ∑ d, (A B).p j a d x ≤ 1)
    (hshut : ∀ B j a d x, (A B).g j a d = 0 → (A B).p j a d x = 0)
    (hbe : ∀ B j b x, 0 ≤ (A B).beL ρ (Smax B) (cap B) j b x) (ha : 2 ≤ a) (hσ : 1 ≤ σ)
    (hBP : ∀ B, BlockPotD (S B) ρ (Smax B) (cap B) (A B) a (s0 B) σ (eps B)) : ConclF S ρ A a s0 σ eps := by
  choose R' Ψ Λ hR'm hR'0 hR'le hRΨ hΨ hΨi hΛ hΛ0 hΛd hΛi using hBP
  intro A₀ _ μ _ ch hch hLeg T M hMT E hE
  classical
  have hg0' : ∀ B j b, 0 < ((A B).lab ρ (Smax B) (cap B)).g j b := fun B j b => hpos B j b.1
  have hg1' : ∀ B j b, ((A B).lab ρ (Smax B) (cap B)).g j b < 1 := fun B j b => hlt B j b.1
  have hL : SpecLik ι J (V × D) := specLik
  have hQpos : ∀ B s, 0 < Rp (S B) ρ ((A B).lab ρ (Smax B) (cap B)).sim s := fun B =>
    Rp_sim_pos hL (S B) hρ (hg0' B) (hg1' B)
  have hRp0 : ∀ B s, 0 ≤ RpL (S B) ρ (Smax B) (cap B) (A B) s := fun B =>
    RpL_nonneg hρ (h0 B) (hpos B) (hlt B) (hp0 B) (hbe B) (S B)
  have hRpm := fun B => RpL_meas (Smax := Smax B) (cap := cap B) (A := A B) hρ (hpos B) (hlt B) (S B)
  have hRp1 := fun B => RpL_init (Smax := Smax B) (cap := cap B) (A := A B) hρ (hpos B) (hlt B) (S B)
  have hΨ0 : ∀ B s, 0 ≤ Ψ B s := fun B s => (div_nonneg (pow_nonneg (hR'0 B s) _)
    (pow_nonneg (hQpos B s).le _)).trans (hRΨ B s)
  have hs00 : ∀ B, 0 ≤ s0 B := fun B => (hΨ0 B _).trans (hΨi B)
  have hσp : 0 < σ := by linarith
  let Ψh : β → St ι J (V × D) → ℝ := fun B s => Ψ B s / σ ^ nused s.1
  have hΨhm : ∀ B d, Measurable fun y => Ψh B (d, y) := fun B d =>
    ((hΨ B).meas d).div_const (σ ^ nused d)
  have hΨh0 : ∀ B s, 0 ≤ Ψh B s := fun B s => div_nonneg (hΨ0 B s) (by positivity)
  have hfac : ∀ B s, Ψ B s = σ ^ nused s.1 * Ψh B s := fun B s => by
    simp only [Ψh]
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
      set c := σ ^ (nused s.1 + 1)
      have hc0 : 0 < c := by positivity
      have ea : ∀ z, Ψh B (accU Y s j (a, d) z) = Ψ B (accU Y s j (a, d) z) / c := fun z => by
        simp only [Ψh, h1 z]; rfl
      have er : Ψh B (rejU s j (a, d)) = Ψ B (rejU s j (a, d)) / c := by
        simp only [Ψh, h2]; rfl
      have hint : Integrable (fun z => Ψh B (accU Y s j (a, d) z)) (γ ι) := by
        simp only [ea]; exact ((hΨ B).int s j (a, d) hfree).div_const _
      refine ⟨hint, ?_⟩
      have eE : Estep ((A B).lab ρ (Smax B) (cap B)) (Ψh B) s j (a, d) =
          Estep ((A B).lab ρ (Smax B) (cap B)) (Ψ B) s j (a, d) / c := by
        simp only [Estep, ea, er, integral_div]
        ring
      rw [eE, div_le_iff₀ hc0]
      have hle := (hΨ B).le s j (a, d) hfree
      have : Ψh B s * c = σ * Ψ B s := by
        simp only [Ψh, c, pow_succ]
        field_simp
      rw [this]; exact hle
    refine ⟨fun d => (one d).1, ?_⟩
    rw [one_mul]
    calc (A B).EstepD ρ (Smax B) (cap B) (Ψh B) (stL Y ch B t h) j a ≤ ∑ d, (A B).w j a d * Ψh B (stL Y ch B t h) :=
          sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (one d).2 (w_nonneg (h0 B) j a d)
      _ = Ψh B (stL Y ch B t h) := by rw [← sum_mul, sum_w (hpos B), one_mul]
  have hK : ∫⁻ h, ENNReal.ofReal (∏ B, Ψ B (stL Y ch B T h))
      ∂(Mldsa.Renyi.law μ (K0B A ρ Smax cap ch hch) T) ≤ ENNReal.ofReal ((∏ B, s0 B) * σ ^ M) := by
    have hsup := supProdB (ρ := ρ) (Smax := Smax) (cap := cap) h0 hpos hlt μ hch Ψh le_rfl
      hΨh0 hΨhm hstep T
    have hi : ∏ B : β, Ψh B (init ι J (V × D)) ≤ ∏ B, s0 B :=
      prod_le_prod₀ (fun B _ => hΨh0 B _) fun B _ => by
        have : nused (init ι J (V × D)).1 = 0 := by simp [nused, init]
        simp only [Ψh, this, pow_zero, div_one]
        exact hΨi B
    rw [ENNReal.ofReal_one, one_pow, one_mul] at hsup
    have pw : ∀ h : HsL A₀ D ι T, ENNReal.ofReal (∏ B, Ψ B (stL Y ch B T h)) ≤
        ENNReal.ofReal (σ ^ M) * ENNReal.ofReal (∏ B, Ψh B (stL Y ch B T h)) := fun h => by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [prod_congr rfl fun B _ => hfac B (stL Y ch B T h), prod_mul_distrib, prod_pow_eq_pow_sum]
      have hn2 : ∑ B, nused (stL Y ch B T h).1 ≤ M := (sum_nusedL_le ch T h).trans (hMT _)
      have hp := prod_nonneg fun B (_ : B ∈ univ) => hΨh0 B (stL Y ch B T h)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hσ hn2) hp
    calc ∫⁻ h, ENNReal.ofReal (∏ B, Ψ B (stL Y ch B T h)) ∂(Mldsa.Renyi.law μ (K0B A ρ Smax cap ch hch) T)
        ≤ ∫⁻ h, ENNReal.ofReal (σ ^ M) *
          ENNReal.ofReal (∏ B, Ψh B (stL Y ch B T h)) ∂(Mldsa.Renyi.law μ (K0B A ρ Smax cap ch hch) T) :=
          lintegral_mono pw
      _ = ENNReal.ofReal (σ ^ M) * ∫⁻ h, ENNReal.ofReal (∏ B, Ψh B (stL Y ch B T h))
            ∂(Mldsa.Renyi.law μ (K0B A ρ Smax cap ch hch) T) :=
          lintegral_const_mul _ (Finset.measurable_prod _ fun B _ =>
            meas_stateL Y ch hch B T (hΨhm B)).ennreal_ofReal
      _ ≤ ENNReal.ofReal (σ ^ M) * ENNReal.ofReal (∏ B, s0 B) :=
          mul_le_mul' le_rfl (hsup.trans (ENNReal.ofReal_le_ofReal hi))
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
  have hdiff : ∫⁻ h, ∑ B, ENNReal.ofReal ((RpL (S B) ρ (Smax B) (cap B) (A B) (stL Y ch B T h) -
      R' B (stL Y ch B T h)) * ∏ B' ∈ univ.erase B, RpL (S B') ρ (Smax B') (cap B') (A B') (stL Y ch B' T h))
        ∂(Mldsa.Renyi.law μ (K0B A ρ Smax cap ch hch) T) ≤ ∑ B, ENNReal.ofReal (eps B) := by
    refine (lintegral_finsetSum _ fun B _ => ?_).trans_le ?_
    · exact (((meas_stateL Y ch hch B T (hRpm B)).sub
        (meas_stateL Y ch hch B T (hR'm B))).mul (Finset.measurable_prod _ fun B' _ =>
          meas_stateL Y ch hch B' T (hRpm B'))).ennreal_ofReal
    refine Finset.sum_le_sum fun B _ => ?_
    let Φ : β → St ι J (V × D) → ℝ := fun B' =>
      if B' = B then Λ B' else RpL (S B') ρ (Smax B') (cap B') (A B')
    have hΦB : Φ B = Λ B := if_pos rfl
    have hΦo : ∀ B', B' ≠ B → Φ B' = RpL (S B') ρ (Smax B') (cap B') (A B') := fun B' hB => if_neg hB
    have hle : ∀ h : HsL A₀ D ι T, (RpL (S B) ρ (Smax B) (cap B) (A B) (stL Y ch B T h) - R' B (stL Y ch B T h)) *
        ∏ B' ∈ univ.erase B, RpL (S B') ρ (Smax B') (cap B') (A B') (stL Y ch B' T h) ≤
        ∏ B', Φ B' (stL Y ch B' T h) := fun h => by
      rw [← Finset.mul_prod_erase _ _ (mem_univ B), hΦB,
        prod_congr rfl fun B' hB' => congrFun (hΦo B' (ne_of_mem_erase hB')) (stL Y ch B' T h)]
      exact mul_le_mul_of_nonneg_right (hΛd B _) (prod_nonneg fun _ _ => hRp0 _ _)
    have hsup := supProdB (ρ := ρ) (Smax := Smax) (cap := cap) h0 hpos hlt μ hch Φ le_rfl
      (fun B' s => by simp only [Φ]; split; exacts [hΛ0 B' s, hRp0 B' s])
      (fun B' d => by simp only [Φ]; split; exacts [(hΛ B').meas d, hRpm B' d])
      (fun t h B' j a hc => by
        have hs := free_of_legalL (Y := Y) hLeg hc
        simp only [Φ]
        split
        · exact ⟨fun d => (hΛ B').int _ j (a, d) hs, (hΛ B').le _ j a hs⟩
        · obtain ⟨hi, he⟩ := RpL_step (Smax := Smax B') (cap := cap B') hρ (h0 B') (hpos B') (hlt B')
            (hshut B') (S B') _ j a hs
          exact ⟨hi, by rw [one_mul]; exact he.le⟩) T
    refine (lintegral_mono fun h => ENNReal.ofReal_le_ofReal (hle h)).trans (hsup.trans ?_)
    rw [ENNReal.ofReal_one, one_pow, one_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Finset.mul_prod_erase _ _ (mem_univ B), hΦB,
      prod_eq_one fun B' hB' => by rw [hΦo B' (ne_of_mem_erase hB'), hRp1], mul_one]
    exact hΛi B
  exact coreF hρ h0 hpos hlt hp0 hp1 hshut hbe ha S μ hch hLeg T hE R' Ψ hR'm (fun B => (hΨ B).meas) hR'0 hR'le
    (fun h B => hRΨ B _) (mul_nonneg (prod_nonneg fun B _ => hs00 B) (by positivity)) hK hdiff

end MoulinTracked.Proof.Closing
