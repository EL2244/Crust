import Moulin.Proof.Renyi.AdStepNumDefs
import Moulin.Proof.Renyi.AdStepT
import Moulin.Proof.Renyi.AsmClipCap

open MeasureTheory ProbabilityTheory Matrix Finset Set
open scoped NNReal

set_option linter.unusedSectionVars false

namespace Moulin.Proof.Renyi.Ad.StepP

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {V : Type}
  {Y : Layout ι J} {A : Acts Y V} {ρ Smax gb cb bb κ Aρ : ℝ} {j : J} {b : V}

lemma tame_hs (T : ℝ) (w : ι → ℝ) : Tame (Clip.hs T w) :=
  Tame.mk (Clip.measurable_hs T w) 1 0 fun y => by
    have := Clip.hs_mem T w y
    rw [abs_of_nonneg this.1]; simpa using this.2

lemma int_hs (T : ℝ) (w : ι → ℝ) : ∫ y, Clip.hs T w y ∂(γ ι) = (γ ι).real {y | T < y ⬝ᵥ w} := by
  unfold Clip.hs
  rw [integral_indicator (Clip.meas_hs T w), setIntegral_const, smul_eq_mul, mul_one]

lemma half_tail {w : ι → ℝ} {T z0 : ℝ} (hT : 0 < T) (hz0 : 0 < z0) (hz : z0 ^ 2 * sq w ≤ T ^ 2) :
    (γ ι).real {y | T < y ⬝ᵥ w} ≤ Pt z0 := by
  have hP : 0 ≤ Pt z0 := by unfold Pt; positivity
  rcases (sq_nonneg' w).eq_or_lt with h0 | hv
  · have : {y : ι → ℝ | T < y ⬝ᵥ w} = ∅ := by
      ext y; simp [dot_of_sq_zero h0.symm y, not_lt.2 hT.le]
    rw [this]; simpa using hP
  have e1 : (γ ι).real {y | T < y ⬝ᵥ w} = (gaussianReal 0 (sq w).toNNReal).real (Ioi T) := by
    rw [← Clip.map_dot w, measureReal_def, measureReal_def,
      Measure.map_apply (Clip.cw_meas_dot w) measurableSet_Ioi]
    rfl
  rw [e1]
  refine (gtail hv hT).trans ?_
  set v := sq w
  have hs : 0 < √v := Real.sqrt_pos.2 hv
  have hss : √v ^ 2 = v := Real.sq_sqrt hv.le
  have e2 : √(2 * Real.pi * v) = √(2 * Real.pi) * √v := Real.sqrt_mul (by positivity) v
  have hpi : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hzs : z0 * √v ≤ T := by
    have h2 : (z0 * √v) ^ 2 ≤ T ^ 2 := by rw [mul_pow, hss]; exact hz
    by_contra hc; push_neg at hc
    nlinarith [mul_self_lt_mul_self hT.le hc]
  unfold Pt
  rw [e2]
  have a1 : (√(2 * Real.pi) * √v)⁻¹ * (v / T) = (√(2 * Real.pi))⁻¹ * (√v / T) := by
    rw [mul_inv, mul_assoc]; congr 1
    rw [inv_mul_eq_div, div_div, div_eq_div_iff (by positivity) hT.ne']
    nth_rewrite 1 [← hss]; ring
  have a2 : √v / T ≤ 1 / z0 := by
    rw [div_le_div_iff₀ hT hz0]; linarith
  have a3 : Real.exp (-T ^ 2 / (2 * v)) ≤ Real.exp (-z0 ^ 2 / 2) := by
    refine Real.exp_le_exp.2 ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  calc (√(2 * Real.pi) * √v)⁻¹ * Real.exp (-T ^ 2 / (2 * v)) * (v / T)
      = (√(2 * Real.pi))⁻¹ * (√v / T) * Real.exp (-T ^ 2 / (2 * v)) := by
        rw [mul_right_comm, a1]
    _ ≤ (√(2 * Real.pi))⁻¹ * (1 / z0) * Real.exp (-z0 ^ 2 / 2) := by
        gcongr

theorem Att.cap_test (h : Att A ρ Smax gb cb bb κ Aρ j b) {cap ccap z0 : ℝ} (hcap : ccap * bb ≤ cap)
    (hz0 : 0 < z0) (hzc : z0 ^ 2 * Aρ ≤ (ccap - bb / 2) ^ 2) (hzc2 : bb / 2 ≤ ccap) :
    ∃ Φ, Test Y j Φ (4 * Pt z0) (√(8 * Pt z0)) ∧
      ∀ x, (if cap < |A.S ρ j b x| then (1 : ℝ) else 0) ≤ Ad.sm ρ Φ x := by
  have hρ := h.ρ_pos
  have hbb := h.bb_pos
  set u := A.vt ρ j b with hu
  set s := ρ ^ 2 * sq u with hs
  have hs0 : 0 ≤ s := mul_nonneg (sq_nonneg _) (sq_nonneg' _)
  have hsb : s ≤ bb ^ 2 := h.s_le
  have hAρ : 0 < Aρ := by
    have := h.Aρ_eq
    by_contra hc; push_neg at hc; nlinarith [sq_nonneg ρ, mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg ρ)]
  have hcz : 0 < ccap - bb / 2 := by
    rcases hzc2.lt_or_eq with hl | he
    · linarith
    · rw [← he, sub_self] at hzc
      have : 0 < z0 ^ 2 * Aρ := by positivity
      nlinarith
  set Tp := cap + s / 2 with hTpd
  set Tm := cap - s / 2 with hTmd
  have hTm : bb * (ccap - bb / 2) ≤ Tm := by rw [hTmd]; nlinarith
  have hTm0 : 0 < Tm := lt_of_lt_of_le (by positivity) hTm
  have hTp0 : 0 < Tp := by rw [hTpd]; rw [hTmd] at hTm0; linarith
  have hzT : ∀ T : ℝ, bb * (ccap - bb / 2) ≤ T → ∀ w : ι → ℝ, sq w ≤ Aρ * bb ^ 2 →
      z0 ^ 2 * sq w ≤ T ^ 2 := fun T hT w hw => by
    have h1 : z0 ^ 2 * sq w ≤ z0 ^ 2 * (Aρ * bb ^ 2) := mul_le_mul_of_nonneg_left hw (sq_nonneg _)
    have h2 : z0 ^ 2 * (Aρ * bb ^ 2) ≤ (bb * (ccap - bb / 2)) ^ 2 := by
      rw [mul_pow, ← mul_assoc, mul_comm (z0 ^ 2 * Aρ)]
      exact mul_le_mul_of_nonneg_left hzc (sq_nonneg _)
    have h3 : (bb * (ccap - bb / 2)) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) hT 2
    linarith
  have hsqn : sq (-u) = sq u := by rw [show -u = (-1 : ℝ) • u by simp, Clip.sq_smul]; ring
  let Φ : (ι → ℝ) → ℝ := fun y => 2 * Clip.hs Tp (-u) y + 2 * Clip.hs Tm u y
  have tΦ : Tame Φ := ((tame_hs _ _).const_mul 2).add ((tame_hs _ _).const_mul 2)
  have P1 : (γ ι).real {y | Tp < y ⬝ᵥ (-u)} ≤ Pt z0 :=
    half_tail hTp0 hz0 (hzT Tp (by rw [hTpd]; rw [hTmd] at hTm; linarith) _ (by rw [hsqn]; exact h.u_le))
  have P2 : (γ ι).real {y | Tm < y ⬝ᵥ u} ≤ Pt z0 := half_tail hTm0 hz0 (hzT Tm hTm _ h.u_le)
  have hcap0 : 0 ≤ cap := le_trans (mul_nonneg (by linarith) hbb.le) hcap
  have disj : ∀ y, Clip.hs Tp (-u) y + Clip.hs Tm u y ≤ 1 := fun y => by
    by_cases h1 : Tp < y ⬝ᵥ (-u)
    · have h2 : ¬ Tm < y ⬝ᵥ u := by
        rw [dotProduct_neg] at h1; intro h2; rw [hTpd] at h1; rw [hTmd] at h2; linarith
      simp only [Clip.hs, Set.indicator, Set.mem_setOf_eq, h1, h2, if_true, if_false]; norm_num
    · have := (Clip.hs_mem Tm u y).2
      simp only [Clip.hs, Set.indicator, Set.mem_setOf_eq, h1, if_false] at this ⊢
      linarith
  refine ⟨Φ, ⟨tΦ, fun y => ?_, fun y y' hy => ?_, ?_, Real.sqrt_nonneg _, ?_⟩, fun x => ?_⟩
  · have := (Clip.hs_mem Tp (-u) y).1; have := (Clip.hs_mem Tm u y).1
    simp only [Φ]; positivity
  · have d1 := Clip.dep_hs (S := Y.I j) (w := -u) (fun i hi => by
      simp only [Pi.neg_apply, neg_eq_zero]; exact h.supp i hi) Tp y y' hy
    have d2 := Clip.dep_hs (S := Y.I j) (w := u) (fun i hi => h.supp i hi) Tm y y' hy
    simp only [Φ, d1, d2]
  · simp only [Φ]
    rw [integral_add ((tame_hs _ _).const_mul 2).integrable ((tame_hs _ _).const_mul 2).integrable,
      integral_const_mul, integral_const_mul, int_hs, int_hs]
    linarith
  · have pt : ∀ y, Φ y ^ 2 ≤ 4 * (Clip.hs Tp (-u) y + Clip.hs Tm u y) := fun y => by
      have a := Clip.hs_mem Tp (-u) y
      have c := Clip.hs_mem Tm u y
      have d := disj y
      simp only [Φ]
      nlinarith
    have i1 : Integrable (fun y => 4 * (Clip.hs Tp (-u) y + Clip.hs Tm u y)) (γ ι) :=
      (((tame_hs _ _).add (tame_hs _ _)).const_mul 4).integrable
    refine (integral_mono (tΦ.pow 2).integrable i1 pt).trans ?_
    rw [integral_const_mul, integral_add (tame_hs _ _).integrable (tame_hs _ _).integrable, int_hs,
      int_hs, Real.sq_sqrt (by unfold Pt; positivity)]
    linarith
  · have hsm : Ad.sm ρ Φ x = 2 * Ad.sm ρ (Clip.hs Tp (-u)) x + 2 * Ad.sm ρ (Clip.hs Tm u) x := by
      simp only [Φ]
      rw [sm_add ((tame_hs _ _).const_mul 2) ((tame_hs _ _).const_mul 2), sm_const_mul, sm_const_mul]
    rw [hsm]
    have n1 : 0 ≤ Ad.sm ρ (Clip.hs Tp (-u)) x := sm_nonneg (fun y => (Clip.hs_mem _ _ y).1) x
    have n2 : 0 ≤ Ad.sm ρ (Clip.hs Tm u) x := sm_nonneg (fun y => (Clip.hs_mem _ _ y).1) x
    have hS : A.S ρ j b x = -(x ⬝ᵥ u) - ρ ^ 2 * sq u / 2 := S_eq A hρ j b x
    split
    · rename_i hc
      rcases lt_abs.1 hc with hc | hc
      · have hx : Tp < x ⬝ᵥ (-u) := by
          show cap + s / 2 < x ⬝ᵥ (-u)
          rw [dotProduct_neg]; linarith [hc, hS, hs]
        have e : Clip.hs Tp (-u) x = 1 := by
          unfold Clip.hs; exact Set.indicator_of_mem (s := {y : ι → ℝ | Tp < y ⬝ᵥ (-u)}) hx _
        have := Clip.hs_le_sm (ρ := ρ) Tp (-u) x
        rw [e, ← sm_eq] at this
        linarith
      · have hx : Tm < x ⬝ᵥ u := by
          show cap - s / 2 < x ⬝ᵥ u
          linarith [hc, hS, hs]
        have e : Clip.hs Tm u x = 1 := by
          unfold Clip.hs; exact Set.indicator_of_mem (s := {y : ι → ℝ | Tm < y ⬝ᵥ u}) hx _
        have := Clip.hs_le_sm (ρ := ρ) Tm u x
        rw [e, ← sm_eq] at this
        linarith
    · linarith

theorem Att.clip_test (h : Att A ρ Smax gb cb bb κ Aρ j b) {ρ0 kc e2 Q1 Q2 : ℝ} (hρ0 : 0 ≤ ρ0)
    (hkc : bb ≤ kc) (he2 : 0 < e2)
    (hQ1 : ∫ y, psi1 Smax (A.vt ρ j b) y ∂(γ ι) ≤ Q1)
    (hQ2 : ∫ y, psi1 Smax (A.vt ρ j b) y ^ 2 ∂(γ ι) ≤ Q2) :
    ∃ Φ, Test Y j Φ (gb * Q1 + 2 * ρ0 * cb * Real.exp (-(kc * κ) + kc ^ 2 / 2))
      (√((1 + e2) * (gb ^ 2 * Q2) + (1 + 1 / e2) *
        (2 * ρ0 * cb * Real.exp (-(kc * κ) + kc ^ 2 / 2 + kc ^ 2 * Aρ / 2)) ^ 2)) ∧
      ∀ x, gb * Ad.sm ρ (psi1 Smax (A.vt ρ j b)) x +
        (if Smax < A.S ρ j b x then ρ0 * (aI ρ A j b x + A.g j b * Real.exp Smax) else 0) ≤
          Ad.sm ρ Φ x := by
  have hρ := h.ρ_pos
  have hbb := h.bb_pos
  have hg0 := h.g_pos
  set u := A.vt ρ j b with hu
  set s := ρ ^ 2 * sq u with hs
  have hs0 : 0 ≤ s := mul_nonneg (sq_nonneg _) (sq_nonneg' _)
  have hsb : s ≤ bb ^ 2 := h.s_le
  set K := kc / bb with hK
  have hK1 : 1 ≤ K := by rw [hK, le_div_iff₀ hbb]; linarith
  set c := A.g j b * Real.exp Smax with hc
  have hc0 : 0 < c := by positivity
  set Kc := 2 * ρ0 * c * Real.exp (-(K * Smax) + K * (K - 1) * s / 2) with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  let Φ : (ι → ℝ) → ℝ := fun y => gb * psi1 Smax u y + Kc * wl (K • u) y
  have hgb0 : 0 ≤ gb := hg0.le.trans h.g_le
  have tΦ : Tame Φ := ((tame_psi1 _ _).const_mul _).add ((tame_wl _).const_mul _)
  have hexp : -(K * Smax) + K * (K - 1) * s / 2 ≤ -(kc * κ) + kc ^ 2 / 2 := by
    have a1 : kc * κ ≤ K * Smax := by
      have := mul_le_mul_of_nonneg_left h.κ_le (by positivity : (0 : ℝ) ≤ K)
      have e : K * (κ * bb) = kc * κ := by rw [hK]; field_simp
      linarith
    have a2 : K * (K - 1) * s ≤ kc ^ 2 := by
      have b1 : K * (K - 1) * s ≤ K * (K - 1) * bb ^ 2 :=
        mul_le_mul_of_nonneg_left hsb (mul_nonneg (by linarith) (by linarith))
      have b2 : K * (K - 1) * bb ^ 2 ≤ K ^ 2 * bb ^ 2 := by nlinarith [sq_nonneg bb]
      have e : K ^ 2 * bb ^ 2 = kc ^ 2 := by rw [hK]; field_simp
      linarith
    linarith
  have hcb0 : 0 < cb := lt_of_lt_of_le hc0 h.c_le
  have hKcle : Kc ≤ 2 * ρ0 * cb * Real.exp (-(kc * κ) + kc ^ 2 / 2) := by
    rw [hKc]
    have := h.c_le
    gcongr
  refine ⟨Φ, ⟨tΦ, fun y => ?_, fun y y' hy => ?_, ?_, Real.sqrt_nonneg _, ?_⟩, fun x => ?_⟩
  · exact add_nonneg (mul_nonneg hgb0 (le_max_right _ _)) (mul_nonneg hKc0 (wl_pos_fn _ _).le)
  · simp only [Φ]
    rw [dep_psi1 h.supp Smax y y' hy, Upd.dep_wl (supp_smul h.supp K) y y' hy]
  · simp only [Φ]
    rw [integral_add ((tame_psi1 _ _).const_mul _).integrable ((tame_wl _).const_mul _).integrable,
      integral_const_mul, integral_const_mul, int_wl, mul_one]
    have := mul_le_mul_of_nonneg_left hQ1 hgb0
    linarith
  · have hQ20 : 0 ≤ Q2 := le_trans (integral_nonneg fun _ => sq_nonneg _) hQ2
    refine (l2_add_eps ((tame_psi1 _ _).const_mul gb) ((tame_wl _).const_mul Kc) he2).trans ?_
    rw [Real.sq_sqrt (add_nonneg (mul_nonneg (by linarith) (mul_nonneg (sq_nonneg _) hQ20))
      (mul_nonneg (by positivity) (sq_nonneg _)))]
    have i1 : ∫ y, (gb * psi1 Smax u y) ^ 2 ∂(γ ι) ≤ gb ^ 2 * Q2 := by
      simp_rw [mul_pow]; rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hQ2 (sq_nonneg _)
    have i2 : ∫ y, (Kc * wl (K • u) y) ^ 2 ∂(γ ι) ≤
        (2 * ρ0 * cb * Real.exp (-(kc * κ) + kc ^ 2 / 2 + kc ^ 2 * Aρ / 2)) ^ 2 := by
      simp_rw [mul_pow]; rw [integral_const_mul, int_wl_sq, Clip.sq_smul]
      have a1 : K ^ 2 * sq u ≤ kc ^ 2 * Aρ := by
        have := mul_le_mul_of_nonneg_left h.u_le (sq_nonneg K)
        have e : K ^ 2 * (Aρ * bb ^ 2) = kc ^ 2 * Aρ := by rw [hK]; field_simp
        linarith
      have a2 : Kc ^ 2 * Real.exp (K ^ 2 * sq u) ≤
          (2 * ρ0 * cb * Real.exp (-(kc * κ) + kc ^ 2 / 2)) ^ 2 * Real.exp (kc ^ 2 * Aρ) :=
        mul_le_mul (pow_le_pow_left₀ hKc0 hKcle 2) (Real.exp_le_exp.2 a1) (Real.exp_pos _).le
          (sq_nonneg _)
      have e : (2 * ρ0 * cb * Real.exp (-(kc * κ) + kc ^ 2 / 2 + kc ^ 2 * Aρ / 2)) ^ 2 =
          (2 * ρ0 * cb * Real.exp (-(kc * κ) + kc ^ 2 / 2)) ^ 2 * Real.exp (kc ^ 2 * Aρ) := by
        have e3 : Real.exp (-(kc * κ) + kc ^ 2 / 2 + kc ^ 2 * Aρ / 2) ^ 2 =
            Real.exp (-(kc * κ) + kc ^ 2 / 2) ^ 2 * Real.exp (kc ^ 2 * Aρ) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
        rw [mul_pow (2 * ρ0 * cb) (Real.exp (-(kc * κ) + kc ^ 2 / 2 + kc ^ 2 * Aρ / 2)), e3]; ring
      linarith
    have := mul_le_mul_of_nonneg_left i1 (by linarith : (0 : ℝ) ≤ 1 + e2)
    have := mul_le_mul_of_nonneg_left i2 (by positivity : (0 : ℝ) ≤ 1 + 1 / e2)
    linarith
  · have hsm : Ad.sm ρ Φ x = gb * Ad.sm ρ (psi1 Smax u) x + Kc * Ad.sm ρ (wl (K • u)) x := by
      simp only [Φ]
      rw [sm_add ((tame_psi1 _ _).const_mul _) ((tame_wl _).const_mul _), sm_const_mul, sm_const_mul]
    rw [hsm]
    refine add_le_add le_rfl ?_
    have hkS := exp_kS A hρ h.ρsq_lt j b K x
    have hw : 0 < Ad.sm ρ (wl (K • u)) x := by
      rw [sm_wl_k h.ρsq_lt]; exact Real.exp_pos _
    split
    · rename_i hS
      have a1 : aI ρ A j b x + A.g j b * Real.exp Smax ≤ 2 * (A.g j b * Real.exp (A.S ρ j b x)) := by
        unfold aI
        have := Real.exp_le_exp.2 hS.le
        nlinarith
      have a2 : Real.exp (A.S ρ j b x) ≤ Real.exp Smax * Real.exp (K * (A.S ρ j b x - Smax)) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
        nlinarith
      have a3 : Kc * Ad.sm ρ (wl (K • u)) x =
          2 * ρ0 * c * Real.exp (K * (A.S ρ j b x - Smax)) := by
        rw [hKc, mul_assoc]
        have e : Real.exp (-(K * Smax) + K * (K - 1) * s / 2) * Ad.sm ρ (wl (K • u)) x =
            Real.exp (-(K * Smax)) * Real.exp (K * A.S ρ j b x) := by
          rw [hkS]
          have e4 : Real.exp (-(K * Smax) + K * (K - 1) * s / 2) = Real.exp (-(K * Smax)) *
              Real.exp (K * (K - 1) * (ρ ^ 2 * sq (A.vt ρ j b)) / 2) := by
            rw [← Real.exp_add]
          first | (rw [e4]; done) | (rw [e4]; ring)
        rw [e, ← Real.exp_add]; congr 2; ring
      rw [a3]
      have := mul_le_mul_of_nonneg_left a2 hg0.le
      nlinarith [Real.exp_pos (K * (A.S ρ j b x - Smax))]
    · exact mul_nonneg hKc0 hw.le

end Moulin.Proof.Renyi.Ad.StepP
