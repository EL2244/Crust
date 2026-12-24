import Moulin.Proof.Rejection.InterA
open Shared
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal
set_option linter.unusedSectionVars false
namespace Moulin.Proof.Outcomes.Blocks
open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad Moulin.Proof.Renyi.Ad.Inter Moulin.Proof.Outcomes Moulin.Proof.Outcomes.InterD
variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V D : Type} [Countable V] [Fintype D] {Y : Layout ι J}
variable {β : Type} [Fintype β] [DecidableEq β] {A₀ : Type} [MeasurableSpace A₀]
variable {Ξ : Type} [Fintype Ξ]
variable {ρ : ℝ} {Smax cap : β → ℝ} {A : β → ActsD Y V D}
theorem cutB (hρ : ρ ^ 2 < 1) (h0 : ∀ B j a d, 0 ≤ (A B).g j a d) (hpos : ∀ B j a, 0 < ∑ d, (A B).g j a d)
    (hlt : ∀ B j a, ∑ d, (A B).g j a d < 1) (hp0 : ∀ B j a d x, 0 ≤ (A B).p j a d x)
    (hp1 : ∀ B j a x, ∑ d, (A B).p j a d x ≤ 1) (hshut : ∀ B j a d x, (A B).g j a d = 0 → (A B).p j a d x = 0)
    (hbe : ∀ B j b x, 0 ≤ (A B).beL ρ (Smax B) (cap B) j b x) (S : Src Ξ ι) (μ : Measure A₀)
    [IsProbabilityMeasure μ] {ch : ∀ t, HsD A₀ D ι t → Move β J V} (hch : ∀ t, Measurable (ch t))
    (hLeg : LegalD ch) {T M : ℕ} (hMT : ∀ h, (usedD ch T h).card ≤ M) (R1 Λ : β → St ι J (V × D) → ℝ)
    (hR1m : ∀ B dd, Measurable fun y => R1 B (dd, y))
    (hR1u : ∀ B s, nused s.1 = 0 → RpL S ρ (Smax B) (cap B) (A B) s - R1 B s ≤ 0)
    (hΛ : ∀ B, SupGD ρ (Smax B) (cap B) (A B) 1 (Λ B)) (hΛ0 : ∀ B s, 0 ≤ Λ B s)
    (hΛd : ∀ B s, RpL S ρ (Smax B) (cap B) (A B) s - R1 B s ≤ Λ B s) {eps : ℝ} (heps : 0 ≤ eps)
    (hΛi : ∀ B, Λ B (init ι J (V × D)) ≤ eps) :
    ∫⁻ h, ∑ B, ENNReal.ofReal ((RpL S ρ (Smax B) (cap B) (A B) (stL Y ch B T h) - R1 B (stL Y ch B T h)) *
        ∏ B' ∈ univ.erase B, RpL S ρ (Smax B') (cap B') (A B') (stL Y ch B' T h))
      ∂(Mldsa.Renyi.law μ (K0B A ρ Smax cap ch hch) T) ≤
      (min (Fintype.card β) M : ℕ) * ENNReal.ofReal eps := by
  classical
  have hKf : ∀ t, IsFiniteKernel (K0B A ρ Smax cap ch hch t) := fun t =>
    K0B_finite h0 hpos hlt ch hch t
  have := Mldsa.Renyi.finite_law μ (K0B A ρ Smax cap ch hch) T
  set Base := Mldsa.Renyi.law μ (K0B A ρ Smax cap ch hch) T with hBase
  set Rl : β → St ι J (V × D) → ℝ := fun B => RpL S ρ (Smax B) (cap B) (A B) with hRl
  have hRl0 : ∀ B s, 0 ≤ Rl B s := fun B => RpL_nonneg hρ (h0 B) (hpos B) (hlt B) (hp0 B) (hbe B) S
  have hRlm : ∀ B dd, Measurable fun y => Rl B (dd, y) := fun B => RpL_meas hρ (hpos B) (hlt B) S
  have hRl1 : ∀ B, Rl B (init ι J (V × D)) = 1 := fun B => RpL_init hρ (hpos B) (hlt B) S
  change ∫⁻ h, ∑ B, ENNReal.ofReal ((Rl B (stL Y ch B T h) - R1 B (stL Y ch B T h)) *
        ∏ B' ∈ univ.erase B, Rl B' (stL Y ch B' T h)) ∂Base ≤ _
  set P : HsL A₀ D ι T → ℝ := fun h => ∏ B, Rl B (stL Y ch B T h) with hPdef
  have hP0 : ∀ h, 0 ≤ P h := fun h => prod_nonneg fun B _ => hRl0 _ _
  have hPm : Measurable fun h => ENNReal.ofReal (P h) :=
    (Finset.measurable_prod _ fun B _ => meas_stateL Y ch hch B T (hRlm B)).ennreal_ofReal
  have hmass : ∫⁻ h, ENNReal.ofReal (P h) ∂Base = 1 :=
    massB hρ h0 hpos hlt hp0 hp1 hshut hbe S μ hch hLeg T
  have hΛm := fun B => (hΛ B).meas
  have each : ∀ B, ∫⁻ h, ENNReal.ofReal ((Rl B (stL Y ch B T h) - R1 B (stL Y ch B T h)) *
      ∏ B' ∈ univ.erase B, Rl B' (stL Y ch B' T h)) ∂Base ≤
      ENNReal.ofReal eps * ∫⁻ h, (if nused (stL Y ch B T h).1 = 0 then 0 else ENNReal.ofReal (P h))
        ∂Base := by
    intro B
    let ΦB : St ι J (V × D) → ℝ := fun s => if nused s.1 = 0 then eps else Λ B s
    let Φ : β → St ι J (V × D) → ℝ := fun B' => if B' = B then ΦB else Rl B'
    have hΦB0 : ∀ s, 0 ≤ ΦB s := fun s => by simp only [ΦB]; split; exacts [heps, hΛ0 B s]
    have hΦ0 : ∀ B' s, 0 ≤ Φ B' s := fun B' s => by simp only [Φ]; split; exacts [hΦB0 s, hRl0 B' s]
    have hΦBm : ∀ dd, Measurable fun y => ΦB (dd, y) := fun dd => by
      by_cases hd : nused dd = 0
      · simp only [ΦB, hd, if_true]; exact measurable_const
      · simpa [ΦB, hd] using hΛm B dd
    have hΦm : ∀ B' dd, Measurable fun y => Φ B' (dd, y) := fun B' dd => by
      simp only [Φ]; split; exacts [hΦBm dd, hRlm B' dd]
    have hsup := supProdB (ρ := ρ) (Smax := Smax) (cap := cap) h0 hpos hlt μ hch Φ le_rfl hΦ0 hΦm
      (fun t h B' j a hc => by
        have hs := free_of_legalL (Y := Y) hLeg hc
        by_cases hB : B' = B
        · subst hB
          simp only [Φ, if_true]
          have hna : ∀ d z, nused (accU Y (stL Y ch B' t h) j (a, d) z).1 ≠ 0 := fun d z => by
            rw [XL.nused_acc _ j hs]; omega
          have hnr : ∀ d, nused (rejU (stL Y ch B' t h) j (a, d)).1 ≠ 0 := fun d => by
            rw [XL.nused_rej _ j hs]; omega
          refine ⟨fun d => ((hΛ B').int _ j (a, d) hs).congr (Filter.Eventually.of_forall fun z => by
            simp only [ΦB, hna d z, if_false]), ?_⟩
          have e : (A B').EstepD ρ (Smax B') (cap B') ΦB (stL Y ch B' t h) j a =
              (A B').EstepD ρ (Smax B') (cap B') (Λ B') (stL Y ch B' t h) j a :=
            sum_congr rfl fun d _ => by
              rw [estep_congr (f := ΦB) (f' := Λ B') (fun z => by simp only [ΦB, hna d z, if_false])
                (by simp only [ΦB, hnr d, if_false])]
          rw [e, one_mul]
          have hle := (hΛ B').le _ j a hs
          rw [one_mul] at hle
          by_cases hu : nused (stL Y ch B' t h).1 = 0
          · have hinit := stL_init ch B' t h ((nused_eq_zero _).1 hu)
            simp only [ΦB, hu, if_true]
            exact hle.trans (by rw [hinit]; exact hΛi B')
          · simp only [ΦB, hu, if_false]; exact hle
        · simp only [Φ, hB, if_false]
          obtain ⟨hi, he⟩ := RpL_step (Smax := Smax B') (cap := cap B') hρ (h0 B') (hpos B') (hlt B') (hshut B') S _ j a hs
          exact ⟨hi, by rw [one_mul]; exact he.le⟩) T
    rw [ENNReal.ofReal_one, one_pow, one_mul] at hsup
    have hΦB : ∀ s, Φ B s = ΦB s := fun s => by simp [Φ]
    have hΦo : ∀ B', B' ≠ B → ∀ s, Φ B' s = Rl B' s := fun B' hB s => by simp only [Φ]; rw [if_neg hB]
    have hinit : ∏ B', Φ B' (init ι J (V × D)) = eps := by
      rw [← Finset.mul_prod_erase _ _ (mem_univ B), hΦB]
      have e1 : ΦB (init ι J (V × D)) = eps := if_pos (by simp [nused, init])
      have e2 : ∏ B' ∈ univ.erase B, Φ B' (init ι J (V × D)) = 1 :=
        prod_eq_one fun B' hB' => by rw [hΦo B' (ne_of_mem_erase hB'), hRl1]
      rw [e1, e2, mul_one]
    rw [hinit] at hsup
    set aF : HsL A₀ D ι T → ℝ≥0∞ := fun h => if nused (stL Y ch B T h).1 = 0 then 0 else
      ENNReal.ofReal (Λ B (stL Y ch B T h) * ∏ B' ∈ univ.erase B, Rl B' (stL Y ch B' T h)) with haF
    set uF : HsL A₀ D ι T → ℝ≥0∞ := fun h => if nused (stL Y ch B T h).1 = 0 then ENNReal.ofReal (P h)
      else 0 with huF
    set tF : HsL A₀ D ι T → ℝ≥0∞ := fun h => if nused (stL Y ch B T h).1 = 0 then 0
      else ENNReal.ofReal (P h) with htF
    have hEm : Measurable fun h => ENNReal.ofReal (∏ B' ∈ univ.erase B, Rl B' (stL Y ch B' T h)) :=
      (Finset.measurable_prod _ fun B' _ => meas_stateL Y ch hch B' T (hRlm B')).ennreal_ofReal
    have hPrest : ∀ h, nused (stL Y ch B T h).1 = 0 →
        ∏ B' ∈ univ.erase B, Rl B' (stL Y ch B' T h) = P h := fun h hu => by
      show ∏ B' ∈ univ.erase B, Rl B' (stL Y ch B' T h) = ∏ B, Rl B (stL Y ch B T h)
      rw [← Finset.mul_prod_erase _ _ (mem_univ B),
        stL_init ch B T h ((nused_eq_zero _).1 hu), hRl1, one_mul]
    have hsplit : ∀ h, ENNReal.ofReal (∏ B', Φ B' (stL Y ch B' T h)) =
        aF h + ENNReal.ofReal eps * uF h := fun h => by
      rw [← Finset.mul_prod_erase _ _ (mem_univ B), hΦB]
      have e : ∏ B' ∈ univ.erase B, Φ B' (stL Y ch B' T h) = ∏ B' ∈ univ.erase B, Rl B' (stL Y ch B' T h) :=
        prod_congr rfl fun B' hB' => hΦo B' (ne_of_mem_erase hB') _
      rw [e]
      by_cases hu : nused (stL Y ch B T h).1 = 0
      · have e2 : ΦB (stL Y ch B T h) = eps := if_pos hu
        simp only [haF, huF, hu, if_true, zero_add]
        rw [e2, hPrest h hu, ENNReal.ofReal_mul heps]
      · have e2 : ΦB (stL Y ch B T h) = Λ B (stL Y ch B T h) := if_neg hu
        simp only [haF, huF, hu, if_false, mul_zero, add_zero]
        rw [e2]
    have haFm : Measurable aF := by
      simp only [haF]
      refine Measurable.ite ?_ measurable_const ?_
      · exact (meas_stateL Y ch hch B T (f := fun s => nused s.1)
        (fun dd => by show Measurable fun _ : ι → ℝ => nused dd; exact measurable_const))
          (measurableSet_singleton 0)
      · exact ((meas_stateL Y ch hch B T (hΛm B)).mul
          (Finset.measurable_prod _ fun B' _ => meas_stateL Y ch hch B' T (hRlm B'))).ennreal_ofReal
    have hsetm : MeasurableSet {h : HsL A₀ D ι T | nused (stL Y ch B T h).1 = 0} :=
      (meas_stateL Y ch hch B T (f := fun s => nused s.1)
        (fun dd => by show Measurable fun _ : ι → ℝ => nused dd; exact measurable_const))
        (measurableSet_singleton 0)
    have huFm : Measurable uF := Measurable.ite hsetm hPm measurable_const
    have htFm : Measurable tF := Measurable.ite hsetm measurable_const hPm
    have h1 : ∫⁻ h, aF h ∂Base + ENNReal.ofReal eps * ∫⁻ h, uF h ∂Base ≤ ENNReal.ofReal eps := by
      rw [← lintegral_const_mul _ huFm, ← lintegral_add_left haFm]
      calc ∫⁻ h, aF h + ENNReal.ofReal eps * uF h ∂Base
          = ∫⁻ h, ENNReal.ofReal (∏ B', Φ B' (stL Y ch B' T h)) ∂Base :=
            lintegral_congr fun h => (hsplit h).symm
        _ ≤ _ := hsup
    have h2 : ∫⁻ h, uF h ∂Base + ∫⁻ h, tF h ∂Base = 1 := by
      rw [← lintegral_add_left huFm, ← hmass]
      refine lintegral_congr fun h => ?_
      simp only [huF, htF]
      split <;> simp
    have hu1 : ∫⁻ h, uF h ∂Base ≤ 1 := by rw [← h2]; exact le_self_add
    have h3 : ∫⁻ h, aF h ∂Base ≤ ENNReal.ofReal eps * ∫⁻ h, tF h ∂Base := by
      have hfin : ENNReal.ofReal eps * ∫⁻ h, uF h ∂Base ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hu1)
      refine (ENNReal.add_le_add_iff_left hfin).1 ?_
      rw [← mul_add, h2, mul_one, add_comm]
      exact h1
    refine le_trans (lintegral_mono fun h => ?_) h3
    simp only [haF]
    by_cases hu : nused (stL Y ch B T h).1 = 0
    · simp only [hu, if_true]
      exact (ENNReal.ofReal_eq_zero.2
        (mul_nonpos_of_nonpos_of_nonneg (hR1u _ _ hu) (prod_nonneg fun B' _ => hRl0 _ _))).le
    · simp only [hu, if_false]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hΛd _ _)
        (prod_nonneg fun B' _ => hRl0 _ _))
  have hterm : ∀ B, Measurable fun h => ENNReal.ofReal ((Rl B (stL Y ch B T h) - R1 B (stL Y ch B T h)) *
      ∏ B' ∈ univ.erase B, Rl B' (stL Y ch B' T h)) := fun B =>
    (((meas_stateL Y ch hch B T (hRlm B)).sub (meas_stateL Y ch hch B T (hR1m B))).mul
      (Finset.measurable_prod _ fun B' _ => meas_stateL Y ch hch B' T (hRlm B'))).ennreal_ofReal
  have hsetm : ∀ B, MeasurableSet {h : HsL A₀ D ι T | nused (stL Y ch B T h).1 = 0} := fun B =>
    (meas_stateL Y ch hch B T (f := fun s => nused s.1)
        (fun dd => by show Measurable fun _ : ι → ℝ => nused dd; exact measurable_const))
      (measurableSet_singleton 0)
  rw [lintegral_finsetSum _ fun B _ => hterm B]
  calc ∑ B, ∫⁻ h, ENNReal.ofReal ((Rl B (stL Y ch B T h) - R1 B (stL Y ch B T h)) *
        ∏ B' ∈ univ.erase B, Rl B' (stL Y ch B' T h)) ∂Base
      ≤ ∑ B, ENNReal.ofReal eps * ∫⁻ h, (if nused (stL Y ch B T h).1 = 0 then 0
          else ENNReal.ofReal (P h)) ∂Base := sum_le_sum fun B _ => each B
    _ = ENNReal.ofReal eps * ∫⁻ h, ∑ B, (if nused (stL Y ch B T h).1 = 0 then 0
          else ENNReal.ofReal (P h)) ∂Base := by
        rw [← mul_sum, lintegral_finsetSum _ fun B _ => Measurable.ite (hsetm B) measurable_const hPm]
    _ ≤ ENNReal.ofReal eps * ∫⁻ h, ((min (Fintype.card β) M : ℕ) : ℝ≥0∞) * ENNReal.ofReal (P h) ∂Base := by
        gcongr with h
        rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ zero_le
        have hn := ntouchL_le (Y := Y) ch T h (hMT (projH T h))
        have e : (univ.filter fun B => ¬ nused (stL Y ch B T h).1 = 0).card = ntouchL Y ch T h := rfl
        rw [e]
        exact_mod_cast hn
    _ = _ := by rw [lintegral_const_mul _ hPm, hmass, mul_one, mul_comm]

end Moulin.Proof.Outcomes.Blocks
