import Graupel.Proof.GLawGLS2C
import Graupel.Proof.GLawGLStepV
import Graupel.Proof.GLawGLStepX
import Graupel.Proof.Rejection.AdStepC
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Lb
open Mldsa.LawG.Ad Mldsa.LawG.Lb.LStepP Mldsa.LawG.Ad.StepP

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {Y : Layout ι J}
variable {V Λ Ξ : Type} [Fintype Λ] [Fintype Ξ]

set_option maxHeartbeats 4000000 in
theorem dom_inst2 {S : Source Ξ ι} {A : Tests Y V Λ Ξ} {zt : J → V → Λ → (ι → ℝ) → ℝ}
    {ρ bb Smax gb cb ρ0 η ρ1 zs zh res : ℝ} (c : StepC) {η1' η1 m0 v0 : ℝ}
    {bbm κ ccap z0 τ0 s1 pm ps Γ w1 lw lp lv e θ ε t1 Kx t c3 c1 sb qb : ℝ} {N : ℕ}
    (hG : FairWithin S ρ bb Smax (ccap * bb) gb cb ρ0 η ρ1 zs zh res A zt)
    (h0 : 0 < ρ) (h1 : ρ < 1) (hbb : 0 < bb) (hbbm : bb ≤ bbm) (hκ0 : 0 ≤ κ) (hκ : κ * bb ≤ Smax)
    (hgb : 0 < gb) (hgb1 : gb < 1) (hcb0 : 0 < cb) (hcbz : cb + zs < 1) (hzs : 0 ≤ zs)
    (hρ0 : 0 < ρ0) (hη : 0 < η) (hρ1 : 0 < ρ1) (hzh : 0 < zh)
    (hη1a : ρ0 + η * (ccap * bbm + bbm ^ 2 / 2) ≤ η1') (hη1b : ρ1 ≤ η1') (hη1' : η1' ≤ η1)
    (hη1c : zh + η1' * cb ≤ η1 * (1 - cb - zs))
    (hΓ : ∀ j a l, A.g j a l * bb / (1 - A.g j a l) ≤ Γ) (he : 0 < e) (hβb : bbm ^ 2 / ρ ^ 2 < 1)
    (hw1 : (1 + e) * (1 + Γ ^ 2 / ρ ^ 2 / (1 - bbm ^ 2 / ρ ^ 2)) + (1 + 1 / e) * ((gb / (1 - gb)) ^ 2 * ps ^ 2) ≤ w1 ^ 2)
    (hτ : 0 < τ0) (hs1 : 0 < s1) (h2s : 2 * s1 ≤ τ0) (hs1b : bbm ^ 2 ≤ s1 ^ 2 * ρ ^ 2)
    (hτκ : τ0 ^ 2 ≤ κ ^ 2 * ρ ^ 2) (hpm : Epsi τ0 s1 ≤ pm) (hps : EpsiSq τ0 s1 ≤ ps ^ 2) (hps0 : 0 < ps)
    (hz0 : 0 < z0) (hzc : z0 ^ 2 ≤ (ccap - bbm / 2) ^ 2 * ρ ^ 2) (hzc2 : bbm / 2 ≤ ccap)
    (hβ : bbm ^ 2 / ρ ^ 2 ≤ c.β) (hgam : gb / (1 - gb) ≤ c.gam) (hlw : 0 < lw) (hlp : 0 < lp) (hlv : 0 < lv)
    (hω : 1 ≤ c.ω1 ∧ (1 + lw) * w1 ^ 2 + (1 + 1 / lw) * (zs / (1 - gb)) ^ 2 ≤ c.ω1 ^ 2)
    (hψ : 0 ≤ c.ψ1 ∧ (1 + lp) * gb ^ 2 * ps ^ 2 + (1 + 1 / lp) * zs ^ 2 ≤ c.ψ1 ^ 2 * (1 - gb) ^ 2)
    (hμ : (gb * pm + zs) / (1 - gb) ≤ c.μ1) (hm0 : gb * pm ≤ m0)
    (hv0 : ((1 + lv) * res ^ 2 + (1 + 1 / lv) * (gb * pm) ^ 2) / (1 - gb) ≤ v0)
    (hc1 : 0 ≤ c1)
    (hm1c : gb * pm + 2 * ρ1 * gb * Real.exp (-(c1 * κ) + (c1 ^ 2 + c1 * bbm) / 2) ≤ c.m1c)
    (hm2c : gb * ps + 2 * ρ1 * gb * Real.exp (-(c1 * κ) + (c1 ^ 2 + c1 * bbm) / 2 + (c1 + bbm) ^ 2 / (2 * ρ ^ 2)) ≤ c.m2c)
    (hθ : 0 < θ) (hε : 0 < ε) (hN : 1 ≤ N) (hKx : 1 ≤ Kx) (hc3 : 0 ≤ c3) (hr : gb * Real.exp t1 < 1) (ht : 0 < t)
    (hsb : bbm ^ 2 ≤ sb) (hqb : bbm ^ 2 ≤ qb * ρ ^ 2)
    (hm1r : RM1v gb cb zs ρ0 η ρ1 zh θ ε t1 Kx c3 κ bbm (ρ ^ 2) sb qb N ≤ c.m1r)
    (hm2r : RM2v gb cb zs ρ0 η ρ1 zh θ ε t1 Kx t c3 κ bbm (ρ ^ 2) sb qb N ≤ c.m2r)
    (hm1t : 4 * Pt z0 ≤ c.m1t) (hm2t : √(8 * Pt z0) ≤ c.m2t) :
    Dom S ρ (ccap * bb) gb η1 m0 v0 A (WT ρ Smax gb A zt) (eLT S ρ Smax (ccap * bb) ρ1 A)
      (eRT S ρ Smax (ccap * bb) ρ1 A zt) c := by
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hcb : cb < 1 := by linarith only [hcbz, hzs]
  have hSm : 0 ≤ Smax := le_trans (mul_nonneg hκ0 hbb.le) hκ
  have hAρ : (ρ ^ 2)⁻¹ * ρ ^ 2 = 1 := inv_mul_cancel₀ hρ2.ne'
  have hbb2 : bb ^ 2 ≤ bbm ^ 2 := pow_le_pow_left₀ hbb.le hbbm 2
  have att : ∀ j (a : V) (l : Λ), Att A.act ρ Smax gb cb bb κ (ρ ^ 2)⁻¹ j (a, l) := fun j a l =>
    ⟨h0, h1, hAρ, hG.g_pos j a l, hG.g_le j a l, hgb1, hG.c_le j a l, hcb, hG.v_le j a, hbb, hκ, hκ0⟩
  have hv : ∀ j a, ρ ^ 2 * normSq (vtL A ρ j a) ≤ bb ^ 2 := fun j a => vtL_sq h0 (hG.v_le j a)
  have hu : ∀ j a, normSq (vtL A ρ j a) ≤ s1 ^ 2 := fun j a => by
    have := hv j a
    have : ρ ^ 2 * normSq (vtL A ρ j a) ≤ ρ ^ 2 * s1 ^ 2 := by nlinarith
    exact le_of_mul_le_mul_left this hρ2
  have hSu : ∀ j a, τ0 ^ 2 * normSq (vtL A ρ j a) ≤ Smax ^ 2 := fun j a => by
    have k1 := hv j a
    have k2 : κ ^ 2 * bb ^ 2 ≤ Smax ^ 2 := by
      have := pow_le_pow_left₀ (mul_nonneg hκ0 hbb.le) hκ 2
      linarith [show (κ * bb) ^ 2 = κ ^ 2 * bb ^ 2 by ring]
    have k3 : τ0 ^ 2 * normSq (vtL A ρ j a) ≤ κ ^ 2 * (ρ ^ 2 * normSq (vtL A ρ j a)) := by
      have : 0 ≤ normSq (vtL A ρ j a) := by unfold normSq; positivity
      have := mul_le_mul_of_nonneg_right hτκ this
      linarith [show κ ^ 2 * ρ ^ 2 * normSq (vtL A ρ j a) = κ ^ 2 * (ρ ^ 2 * normSq (vtL A ρ j a)) by ring]
    have k4 := mul_le_mul_of_nonneg_left k1 (sq_nonneg κ)
    linarith
  have hpmj : ∀ j a, ∫ y, psi1 Smax (vtL A ρ j a) y ∂(gaussian ι) ≤ pm := fun j a =>
    (psi_mean_le hτ hs1 (by linarith) (hu j a) hSm (hSu j a)).trans hpm
  have hpsj : ∀ j a, ∫ y, psi1 Smax (vtL A ρ j a) y ^ 2 ∂(gaussian ι) ≤ ps ^ 2 := fun j a =>
    (psi_sq_le hτ hs1 h2s (hu j a) hSm (hSu j a)).trans hps
  have P1 : ρ0 + η * (ccap * bb + bb ^ 2 / 2) ≤ η1' := by
    have : η * (ccap * bb + bb ^ 2 / 2) ≤ η * (ccap * bbm + bbm ^ 2 / 2) := by
      have k : ccap * bb + bb ^ 2 / 2 ≤ ccap * bbm + bbm ^ 2 / 2 := by
        have hb0 : 0 < bbm := hbb.trans_le hbbm
        have : 0 ≤ ccap := le_trans (by positivity) hzc2
        nlinarith
      exact mul_le_mul_of_nonneg_left k hη.le
    linarith
  have P2 : ∀ j (b : V × Λ), ∫ y, W1 ρ Smax gb A.act j b y ^ 2 ∂(gaussian ι) ≤ w1 ^ 2 := by
    rintro j ⟨a, l⟩
    refine W1_bound (att j a l) he (β := bbm ^ 2 / ρ ^ 2) (Γ := Γ)
      (by rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hbb2 (inv_pos.2 hρ2).le) hβb (hΓ j a l) (hpsj j a) ?_
    have e1 : (ρ ^ 2)⁻¹ * Γ ^ 2 / (1 - bbm ^ 2 / ρ ^ 2) = Γ ^ 2 / ρ ^ 2 / (1 - bbm ^ 2 / ρ ^ 2) := by ring
    rw [e1]; exact hw1
  have P3 : bb ^ 2 / ρ ^ 2 ≤ c.β := (div_le_div_of_nonneg_right hbb2 hρ2.le).trans hβ
  have P4 : ∀ j a, ∃ Φ, Test Y j Φ c.m1c c.m2c ∧ ∀ x, gb * smooth ρ (psi1 Smax (vtL A ρ j a)) x +
      (if Smax < A.theta ρ j a x then 2 * ρ1 * gb * Real.exp (A.theta ρ j a x) else 0) ≤ smooth ρ Φ x := by
    intro j a
    obtain ⟨Φ, hΦ, hx⟩ := clip_test A h0 h1 j a (c1 := c1) (kap := κ) hgb hps0 hρ1 hc1 hbb hbbm hκ (hv j a)
      (hpmj j a) (hpsj j a)
    exact ⟨Φ, test_mono hΦ hm1c hm2c, hx⟩
  have P5 : ∀ j a, ∃ Φ, Test Y j Φ c.m1r c.m2r ∧ ∀ x, kapB2 ρ Smax cb zs gb ρ0 η ρ1 zh θ ε A j a x ≤ smooth ρ Φ x := by
    intro j a
    have hz' : zs < 1 - cb := by linarith only [hcbz]
    obtain ⟨Φ, hΦ, hx⟩ := rho_test_u2 A h0 h1 j a (Smax := Smax) (cb := cb) (zs := zs) (gb := gb) (ρ0 := ρ0)
      (η := η) (ρ1 := ρ1) (zh := zh) (θ := θ) (ε := ε) (t1 := t1) (Kx := Kx) (t := t) (c3 := c3) (kap := κ) (bb := bb)
      (bbm := bbm) (sb := sb) (qb := qb) (N := N) hN hgb hcb0 hcb hzs hz' hθ hε hKx hc3 hr hρ0 hη hρ1 hzh ht hbb
      hbbm hκ (hv j a) hsb hqb
    exact ⟨Φ, test_mono hΦ hm1r hm2r, hx⟩
  have P6 : ∀ j a, ∃ Φ, Test Y j Φ c.m1t c.m2t ∧ ∀ x, (if ccap * bb < |A.theta ρ j a x| then (1 : ℝ) else 0) ≤ smooth ρ Φ x := by
    intro j a
    have hne : Nonempty Λ := by
      by_contra hc
      rw [not_nonempty_iff] at hc
      have := hG.P0_sum j a
      simp at this
    obtain ⟨l⟩ := hne
    have h := att j a l
    have hzc' : z0 ^ 2 * (ρ ^ 2)⁻¹ ≤ (ccap - bb / 2) ^ 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hρ2]
      refine hzc.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 2) hρ2.le)
    obtain ⟨Φ, hΦ, hx⟩ := h.cap_test (cap := ccap * bb) (ccap := ccap) le_rfl hz0 hzc' (by linarith)
    exact ⟨Φ, test_mono hΦ hm1t hm2t, fun x => hx x⟩
  exact dom_of_gate2 (S := S) (A := A) (zt := zt) (ρ := ρ) (bb := bb) (Smax := Smax) (cap := ccap * bb)
    (gb := gb) (cb := cb) (ρ0 := ρ0) (η := η) (ρ1 := ρ1) (zs := zs) (zh := zh) (res := res) (η1' := η1')
    (η1 := η1) (θ := θ) (ε := ε) (w1 := w1) (pm := pm) (ps := ps) (lw := lw) (lp := lp) (lv := lv) (m0 := m0)
    (v0 := v0) (c := c) hG h0 h1 hgb.le hgb1 hcbz hρ0.le hη.le hρ1.le hzh.le hzs hθ hε P1 hη1b hη1' hη1c P2
    hpmj hpsj P3 hgam hlw hlp hω hψ hμ hm0 hlv hv0 P4 P5 P6

end Mldsa.LawG.Lb
