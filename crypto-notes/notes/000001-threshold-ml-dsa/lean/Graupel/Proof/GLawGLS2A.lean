import Graupel.Proof.GLawGLStepAlg
import Graupel.Proof.GLawGLStepF
import Graupel.Proof.GLawGLStepG
import Graupel.Proof.Rejection.LSpec
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Lb
open Mldsa.LawG.Ad

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V Λ : Type} [Fintype Λ] {Ξ : Type} [Fintype Ξ] {Y : Layout ι J}

noncomputable def kapB2 (ρ Smax cb zs gb ρ0 η ρ1 zh θ ε : ℝ) (A : Tests Y V Λ Ξ) (j : J) (a : V)
    (x : ι → ℝ) : ℝ :=
  ((1 + 1 / ε) * ρ0 ^ 2 + (1 + ε) * (η ^ 2 * A.theta' ρ j a x ^ 2) + (if Smax < A.theta ρ j a x then ρ1 ^ 2 else 0)) *
      (gb * Real.exp (A.theta ρ j a x) + (1 + 1 / θ) * min (gb * Real.exp (A.theta ρ j a x)) cb ^ 2 /
        (1 - min (gb * Real.exp (A.theta ρ j a x)) cb - zs)) +
    (1 + θ) * zh ^ 2 / (1 - cb - zs)

namespace LStepP

variable {S : Source Ξ ι} {ρ bb Smax cap gb cb ρ0 η ρ1 zs zh res : ℝ} {A : Tests Y V Λ Ξ}
  {zt : J → V → Λ → (ι → ℝ) → ℝ}

section
variable (K : H S ρ bb Smax cap gb cb ρ0 η ρ1 zs zh res A zt)
include K

lemma H.rho2 {θ ε : ℝ} (hθ : 0 < θ) (hε : 0 < ε) (j : J) (a : V) (ξ : Ξ) :
    ∑ l, A.P0 j a l * (eLT S ρ Smax cap ρ1 A j (a, l) ξ ^ 2 / aI ρ A.act j (a, l) (S.x ξ) +
      eRT S ρ Smax cap ρ1 A zt j (a, l) ξ ^ 2 / bW ρ A.act (WT ρ Smax gb A zt) j (a, l) (S.x ξ)) ≤
      kapB2 ρ Smax cb zs gb ρ0 η ρ1 zh θ ε A j a (S.x ξ) := by
  set M := min (gb * Real.exp (A.theta ρ j a (S.x ξ))) cb with hMd
  have hMc : M ≤ cb := min_le_right _ _
  have hcbz := K.cbz
  have hq : 0 < 1 - cb - zs := by linarith
  set Bm := gb * Real.exp (A.theta ρ j a (S.x ξ)) + (1 + 1 / θ) * M ^ 2 / (1 - M - zs) with hBm
  have hB0 : 0 ≤ Bm := by
    have : 0 < 1 - M - zs := by linarith
    have := K.gb0
    positivity
  have hz0 : 0 ≤ (1 + θ) * zh ^ 2 / (1 - cb - zs) := by positivity
  have hk : ∀ l, eLT S ρ Smax cap ρ1 A j (a, l) ξ ^ 2 / aI ρ A.act j (a, l) (S.x ξ) +
      eRT S ρ Smax cap ρ1 A zt j (a, l) ξ ^ 2 / bW ρ A.act (WT ρ Smax gb A zt) j (a, l) (S.x ξ) ≤
      kapB2 ρ Smax cb zs gb ρ0 η ρ1 zh θ ε A j a (S.x ξ) := fun l => by
    have ha := mul_pos (K.gate.g_pos j a l) (Real.exp_pos (A.theta ρ j a (S.x ξ)))
    have hbw : 0 < bW ρ A.act (WT ρ Smax gb A zt) j (a, l) (S.x ξ) := lt_of_lt_of_le hq (K.bWq j a l (S.x ξ))
    have hbwe := K.bWe j (a, l) (S.x ξ)
    have hzsx := (abs_le.1 (K.zs' j a l (S.x ξ))).1
    have hψ := K.ψ0 j (a, l) (S.x ξ)
    have hgl := K.gate.g_le j a l
    have hcl := K.gate.c_le j a l
    have hS2 : 0 ≤ A.theta' ρ j a (S.x ξ) ^ 2 := sq_nonneg _
    unfold kapB2
    by_cases hc : |A.theta ρ j a (S.x ξ)| ≤ cap
    · have hζ := K.label' j a l ξ hc
      by_cases hw : A.theta ρ j a (S.x ξ) ≤ Smax
      · have w := K.win' j a l ξ hc hw
        have hm : A.g j a l * Real.exp (A.theta ρ j a (S.x ξ)) ≤ M := le_min
          (mul_le_mul_of_nonneg_right hgl (Real.exp_pos _).le)
          ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hw) (K.gate.g_pos j a l).le).trans hcl)
        have key := kap_case (a := aI ρ A.act j (a, l) (S.x ξ)) (b := bW ρ A.act (WT ρ Smax gb A zt) j (a, l) (S.x ξ))
          (e := eLT S ρ Smax cap ρ1 A j (a, l) ξ) (e' := eRT S ρ Smax cap ρ1 A zt j (a, l) ξ)
          (z := (A.pa j a l ξ + A.pr j a l ξ) / A.P0 j a l - 1 - smooth ρ (zt j a l) (S.x ξ))
          (r := ρ0 + η * |A.theta' ρ j a (S.x ξ)|) (M := M) (m := A.g j a l * Real.exp (A.theta ρ j a (S.x ξ)))
          (zs := zs) (zh := zh) (cb := cb) (gbx := gb * Real.exp (A.theta ρ j a (S.x ξ))) (θ := θ)
          ha hbw (by simp only [eLT, if_pos hc, if_pos hw, aI_eq]; exact w)
          (by have := K.ρ0n; have := K.ηn; positivity)
          (by
            simp only [eRT, if_pos hc, if_pos hw, aI_eq]
            have e3 : A.pr j a l ξ / A.P0 j a l - (1 - A.g j a l * Real.exp (A.theta ρ j a (S.x ξ)) +
                smooth ρ (zt j a l) (S.x ξ)) - ((A.pa j a l ξ + A.pr j a l ξ) / A.P0 j a l - 1 - smooth ρ (zt j a l) (S.x ξ)) =
                -(A.pa j a l ξ / A.P0 j a l - A.g j a l * Real.exp (A.theta ρ j a (S.x ξ))) := by ring
            rw [e3, abs_neg]; exact w)
          hζ ha.le hm hMc hcbz (by rw [hbwe, aI_eq]; nlinarith [mul_nonneg K.gb0 hψ]) K.zsn
          (by rw [aI_eq]; exact mul_le_mul_of_nonneg_right hgl (Real.exp_pos _).le) hθ
        have hr2 : (ρ0 + η * |A.theta' ρ j a (S.x ξ)|) ^ 2 ≤
            (1 + 1 / ε) * ρ0 ^ 2 + (1 + ε) * (η ^ 2 * A.theta' ρ j a (S.x ξ) ^ 2) +
              (if Smax < A.theta ρ j a (S.x ξ) then ρ1 ^ 2 else 0) := by
          have : (0:ℝ) ≤ (if Smax < A.theta ρ j a (S.x ξ) then ρ1 ^ 2 else 0) := by split <;> positivity
          have e4 : (η * |A.theta' ρ j a (S.x ξ)|) ^ 2 = η ^ 2 * A.theta' ρ j a (S.x ξ) ^ 2 := by rw [mul_pow, sq_abs]
          set u := η * |A.theta' ρ j a (S.x ξ)|
          have k1 : 2 * (ρ0 * u) ≤ ρ0 ^ 2 / ε + ε * u ^ 2 := by
            have : 0 ≤ (ρ0 - ε * u) ^ 2 / ε := by positivity
            have e5 : (ρ0 - ε * u) ^ 2 / ε = ρ0 ^ 2 / ε - 2 * (ρ0 * u) + ε * u ^ 2 := by field_simp; ring
            linarith
          have e6 : (1 + 1 / ε) * ρ0 ^ 2 = ρ0 ^ 2 + ρ0 ^ 2 / ε := by ring
          rw [← e4]
          nlinarith
        have := mul_le_mul_of_nonneg_right hr2 hB0
        rw [hBm] at this
        linarith
      · have hw' := not_le.1 hw
        have hE : Real.exp Smax ≤ Real.exp (A.theta ρ j a (S.x ξ)) := Real.exp_le_exp.2 hw'.le
        have hm : A.g j a l * Real.exp Smax ≤ M :=
          le_min (mul_le_mul hgl hE (Real.exp_pos _).le K.gb0) hcl
        have hm0 := (mul_pos (K.gate.g_pos j a l) (Real.exp_pos Smax)).le
        have j1 := (le_max_left _ _).trans (K.jen j (a, l) (S.x ξ))
        simp only [act_S] at j1
        have key := kap_case (a := aI ρ A.act j (a, l) (S.x ξ)) (b := bW ρ A.act (WT ρ Smax gb A zt) j (a, l) (S.x ξ))
          (e := eLT S ρ Smax cap ρ1 A j (a, l) ξ) (e' := eRT S ρ Smax cap ρ1 A zt j (a, l) ξ)
          (z := (A.pa j a l ξ + A.pr j a l ξ) / A.P0 j a l - 1 - smooth ρ (zt j a l) (S.x ξ))
          (r := ρ1) (M := M) (m := A.g j a l * Real.exp Smax)
          (zs := zs) (zh := zh) (cb := cb) (gbx := gb * Real.exp (A.theta ρ j a (S.x ξ))) (θ := θ)
          ha hbw (by
            rw [eLT, if_pos hc, if_neg hw]
            rw [abs_of_nonneg (mul_nonneg K.ρ1n (by rw [aI_eq]; exact ha.le))])
          K.ρ1n
          (by
            rw [eRT, if_pos hc, if_neg hw]
            have e3 : ρ1 * (A.g j a l * Real.exp Smax) + (A.pa j a l ξ + A.pr j a l ξ) / A.P0 j a l - 1 -
                smooth ρ (zt j a l) (S.x ξ) - ((A.pa j a l ξ + A.pr j a l ξ) / A.P0 j a l - 1 - smooth ρ (zt j a l) (S.x ξ)) =
                ρ1 * (A.g j a l * Real.exp Smax) := by ring
            rw [e3, abs_of_nonneg (mul_nonneg K.ρ1n hm0)])
          hζ hm0 hm hMc hcbz
          (by
            rw [hbwe, aI_eq]
            have k3 := mul_le_mul_of_nonneg_left j1 K.gb0
            have k4 : 0 ≤ (gb - A.g j a l) * (Real.exp (A.theta ρ j a (S.x ξ)) - Real.exp Smax) :=
              mul_nonneg (by linarith) (by linarith)
            nlinarith)
          K.zsn (by rw [aI_eq]; exact mul_le_mul_of_nonneg_right hgl (Real.exp_pos _).le) hθ
        have hr2 : ρ1 ^ 2 ≤
            (1 + 1 / ε) * ρ0 ^ 2 + (1 + ε) * (η ^ 2 * A.theta' ρ j a (S.x ξ) ^ 2) +
              (if Smax < A.theta ρ j a (S.x ξ) then ρ1 ^ 2 else 0) := by
          rw [if_pos hw']
          have : 0 ≤ (1 + 1 / ε) * ρ0 ^ 2 := by positivity
          have : 0 ≤ (1 + ε) * (η ^ 2 * A.theta' ρ j a (S.x ξ) ^ 2) := by positivity
          linarith
        have := mul_le_mul_of_nonneg_right hr2 hB0
        rw [hBm] at this
        linarith
    · rw [eLT, eRT, if_neg hc, if_neg hc]
      have : 0 ≤ (1 + 1 / ε) * ρ0 ^ 2 + (1 + ε) * (η ^ 2 * A.theta' ρ j a (S.x ξ) ^ 2) +
          (if Smax < A.theta ρ j a (S.x ξ) then ρ1 ^ 2 else 0) := by
        have : (0:ℝ) ≤ (if Smax < A.theta ρ j a (S.x ξ) then ρ1 ^ 2 else 0) := by split <;> positivity
        positivity
      have := mul_nonneg this hB0
      rw [hBm] at this
      simp only [zero_pow two_ne_zero, zero_div, add_zero]
      linarith
  calc ∑ l, A.P0 j a l * (eLT S ρ Smax cap ρ1 A j (a, l) ξ ^ 2 / aI ρ A.act j (a, l) (S.x ξ) +
      eRT S ρ Smax cap ρ1 A zt j (a, l) ξ ^ 2 / bW ρ A.act (WT ρ Smax gb A zt) j (a, l) (S.x ξ)) ≤
      ∑ l, A.P0 j a l * kapB2 ρ Smax cb zs gb ρ0 η ρ1 zh θ ε A j a (S.x ξ) :=
        sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hk l) (K.gate.P0_pos j a l).le
    _ = _ := by rw [← sum_mul, K.gate.P0_sum, one_mul]

end

end LStepP

open Mldsa.LawG.Lb.LStepP

theorem dom_of_gate2 {S : Source Ξ ι} {ρ bb Smax cap gb cb ρ0 η ρ1 zs zh res η1' η1 θ ε w1 pm ps lw lp lv m0 v0 : ℝ}
    {A : Tests Y V Λ Ξ} {zt : J → V → Λ → (ι → ℝ) → ℝ} {c : StepC}
    (hG : FairWithin S ρ bb Smax cap gb cb ρ0 η ρ1 zs zh res A zt) (h0 : 0 < ρ) (h1 : ρ < 1)
    (hgb0 : 0 ≤ gb) (hgb : gb < 1) (hcbz : cb + zs < 1) (hρ0 : 0 ≤ ρ0) (hη : 0 ≤ η) (hρ1 : 0 ≤ ρ1)
    (hzh : 0 ≤ zh) (hzs : 0 ≤ zs) (hθ : 0 < θ) (hε : 0 < ε)
    (hη1a : ρ0 + η * (cap + bb ^ 2 / 2) ≤ η1') (hη1b : ρ1 ≤ η1') (hη1' : η1' ≤ η1)
    (hη1c : zh + η1' * cb ≤ η1 * (1 - cb - zs))
    (hw1 : ∀ j b, ∫ y, W1 ρ Smax gb A.act j b y ^ 2 ∂(gaussian ι) ≤ w1 ^ 2)
    (hpm : ∀ j a, ∫ y, psi1 Smax (vtL A ρ j a) y ∂(gaussian ι) ≤ pm)
    (hps : ∀ j a, ∫ y, psi1 Smax (vtL A ρ j a) y ^ 2 ∂(gaussian ι) ≤ ps ^ 2)
    (hβ : bb ^ 2 / ρ ^ 2 ≤ c.β) (hgam : gb / (1 - gb) ≤ c.gam) (hlw : 0 < lw) (hlp : 0 < lp)
    (hω : 1 ≤ c.ω1 ∧ (1 + lw) * w1 ^ 2 + (1 + 1 / lw) * (zs / (1 - gb)) ^ 2 ≤ c.ω1 ^ 2)
    (hψ : 0 ≤ c.ψ1 ∧ (1 + lp) * gb ^ 2 * ps ^ 2 + (1 + 1 / lp) * zs ^ 2 ≤ c.ψ1 ^ 2 * (1 - gb) ^ 2)
    (hμ : (gb * pm + zs) / (1 - gb) ≤ c.μ1) (hm0 : gb * pm ≤ m0)
    (hlv : 0 < lv) (hv0 : ((1 + lv) * res ^ 2 + (1 + 1 / lv) * (gb * pm) ^ 2) / (1 - gb) ≤ v0)
    (hclip : ∀ j a, ∃ Φ, Test Y j Φ c.m1c c.m2c ∧ ∀ x,
      gb * smooth ρ (psi1 Smax (vtL A ρ j a)) x +
        (if Smax < A.theta ρ j a x then 2 * ρ1 * gb * Real.exp (A.theta ρ j a x) else 0) ≤ smooth ρ Φ x)
    (hrho : ∀ j a, ∃ Φ, Test Y j Φ c.m1r c.m2r ∧ ∀ x,
      kapB2 ρ Smax cb zs gb ρ0 η ρ1 zh θ ε A j a x ≤ smooth ρ Φ x)
    (hcap : ∀ j a, ∃ Φ, Test Y j Φ c.m1t c.m2t ∧
      ∀ x, (if cap < |A.theta ρ j a x| then (1 : ℝ) else 0) ≤ smooth ρ Φ x) :
    Dom S ρ cap gb η1 m0 v0 A (WT ρ Smax gb A zt) (eLT S ρ Smax cap ρ1 A) (eRT S ρ Smax cap ρ1 A zt) c := by
  have K : H S ρ bb Smax cap gb cb ρ0 η ρ1 zs zh res A zt :=
    ⟨hG, h0, h1, hgb0, hgb, hcbz, hρ0, hη, hρ1, hzh, hzs⟩
  refine ⟨hG.P0_pos, hG.P0_sum, hG.pa_nonneg, hG.pr_nonneg, hG.total,
    ⟨h0, h1, fun j b => hG.g_pos j b.1 b.2, fun j b => K.g1 j b.1 b.2, K.tameW, K.depW⟩, hG.g_le,
    K.vt_le hβ, K.gam_le hgam, hω.1, K.Wl2 hlw hw1 hω.2, hψ.1, K.ψl2 hlp hps hψ.2, K.Wmean hpm hμ,
    K.mean1 hpm hm0, K.mean2 hpm hlv hv0, fun j b ξ => lt_of_lt_of_le (by linarith) (K.bWq j b.1 b.2 (S.x ξ)),
    K.dom_a, K.dom_r, K.rel_a hη1a hη1b hη1', K.rel_r hη1a hη1b hη1' hη1c, K.mass_ge, K.ee_nonneg,
    fun j a => ?_, fun j a => ?_, hcap⟩
  · obtain ⟨Φ, hΦ, hΦx⟩ := hclip j a
    exact ⟨Φ, hΦ, fun ξ => (K.clip j a ξ).trans (hΦx (S.x ξ))⟩
  · obtain ⟨Φ, hΦ, hΦx⟩ := hrho j a
    exact ⟨Φ, hΦ, fun ξ => (K.rho2 hθ hε j a ξ).trans (hΦx (S.x ξ))⟩

end Mldsa.LawG.Lb
