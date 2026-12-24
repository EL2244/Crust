import Graupel.Proof.GLawGLStepH
import Graupel.Proof.Rejection.AdTameUpd
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Lb.LStepP
open Mldsa.LawG.Ad

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V Λ : Type} [Fintype Λ] {Ξ : Type} [Fintype Ξ] {Y : Layout ι J}
variable {S : Source Ξ ι} {ρ bb Smax cap gb cb ρ0 η ρ1 zs zh res : ℝ} {A : Tests Y V Λ Ξ}
  {zt : J → V → Λ → (ι → ℝ) → ℝ}

section
variable (K : H S ρ bb Smax cap gb cb ρ0 η ρ1 zs zh res A zt)
include K

lemma H.tameW (j : J) (b : V × Λ) : Tame (WT ρ Smax gb A zt j b) :=
  (tame_W1 ρ Smax gb A.act j b).add ((K.ztT j b.1 b.2).div_const _)

lemma H.depW (j : J) (b : V × Λ) : Reads (Y.I j) (WT ρ Smax gb A zt j b) := by
  intro y y' hy
  simp only [WT]
  rw [Upd.dep_W1 ρ Smax gb A.act j b y y' hy, K.gate.zt_dep j b.1 b.2 y y' hy]

lemma H.vt_le {β : ℝ} (hβ : bb ^ 2 / ρ ^ 2 ≤ β) (j : J) (b : V × Λ) : normSq (A.act.vt ρ j b) ≤ β := by
  have hv := K.gate.v_le j b.1
  have h0 := K.h0
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have e : normSq (A.act.vt ρ j b) = normSq (A.v j b.1) / (ρ ^ 2) ^ 2 := by
    simp only [Acts.vt, normSq, Pi.smul_apply, smul_eq_mul]
    rw [sum_div]; refine sum_congr rfl fun i _ => ?_
    show ((ρ ^ 2)⁻¹ * A.v j b.1 i) ^ 2 = A.v j b.1 i ^ 2 / (ρ ^ 2) ^ 2
    field_simp
  rw [e]
  refine le_trans ?_ hβ
  rw [div_le_div_iff₀ (by positivity) hρ2]
  nlinarith

lemma H.gam_le {gam : ℝ} (hgam : gb / (1 - gb) ≤ gam) (j : J) (a : V) (l : Λ) :
    A.g j a l / (1 - A.g j a l) ≤ gam := by
  have h1' : 0 < 1 - A.g j a l := by linarith [K.g1 j a l]
  have h2' : 0 < 1 - gb := by linarith [K.gb1]
  refine le_trans ?_ hgam
  rw [div_le_div_iff₀ h1' h2']
  nlinarith [K.gate.g_le j a l, K.gb0]

lemma H.Wl2 {w1 ω1 lw : ℝ} (hlw : 0 < lw)
    (hw1 : ∀ j b, ∫ y, W1 ρ Smax gb A.act j b y ^ 2 ∂(gaussian ι) ≤ w1 ^ 2)
    (hω : (1 + lw) * w1 ^ 2 + (1 + 1 / lw) * (zs / (1 - gb)) ^ 2 ≤ ω1 ^ 2) (j : J) (b : V × Λ) :
    ∫ y, WT ρ Smax gb A zt j b y ^ 2 ∂(gaussian ι) ≤ ω1 ^ 2 := by
  have hg' : 0 < 1 - A.g j b.1 b.2 := by linarith [K.g1 j b.1 b.2]
  have hgb' : 0 < 1 - gb := by linarith [K.gb1]
  have iW : Integrable (fun y => W1 ρ Smax gb A.act j b y ^ 2) (gaussian ι) :=
    ((tame_W1 ρ Smax gb A.act j b).pow 2).integrable
  have iT : Integrable (fun y => WT ρ Smax gb A zt j b y ^ 2) (gaussian ι) := ((K.tameW j b).pow 2).integrable
  have pt : ∀ y, WT ρ Smax gb A zt j b y ^ 2 ≤
      (1 + lw) * W1 ρ Smax gb A.act j b y ^ 2 + (1 + 1 / lw) * (zs / (1 - gb)) ^ 2 := fun y => by
    simp only [WT]
    set u := W1 ρ Smax gb A.act j b y
    set z := zt j b.1 b.2 y / (1 - A.g j b.1 b.2)
    have hz : z ^ 2 ≤ (zs / (1 - gb)) ^ 2 := by
      rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rw [abs_div, abs_of_pos hg', div_le_div_iff₀ hg' hgb']
      nlinarith [K.gate.zt_le j b.1 b.2 y, abs_nonneg (zt j b.1 b.2 y), K.gate.g_le j b.1 b.2]
    have k1 : 2 * (u * z) ≤ lw * u ^ 2 + z ^ 2 / lw := by
      have : 0 ≤ (lw * u - z) ^ 2 / lw := by positivity
      have e5 : (lw * u - z) ^ 2 / lw = lw * u ^ 2 - 2 * (u * z) + z ^ 2 / lw := by field_simp; ring
      linarith
    have e6 : (1 + 1 / lw) * z ^ 2 = z ^ 2 + z ^ 2 / lw := by ring
    nlinarith [mul_le_mul_of_nonneg_left hz (by positivity : (0:ℝ) ≤ 1 + 1 / lw)]
  calc ∫ y, WT ρ Smax gb A zt j b y ^ 2 ∂(gaussian ι) ≤
      ∫ y, ((1 + lw) * W1 ρ Smax gb A.act j b y ^ 2 + (1 + 1 / lw) * (zs / (1 - gb)) ^ 2) ∂(gaussian ι) :=
        integral_mono iT ((iW.const_mul _).add (integrable_const _)) pt
    _ = (1 + lw) * ∫ y, W1 ρ Smax gb A.act j b y ^ 2 ∂(gaussian ι) + (1 + 1 / lw) * (zs / (1 - gb)) ^ 2 := by
        rw [integral_add (iW.const_mul _) (integrable_const _), integral_const_mul]; simp
    _ ≤ _ := by nlinarith [hw1 j b]

lemma H.ψl2 {ps ψ1 lp : ℝ} (hlp : 0 < lp)
    (hps : ∀ j a, ∫ y, psi1 Smax (vtL A ρ j a) y ^ 2 ∂(gaussian ι) ≤ ps ^ 2)
    (hψ : (1 + lp) * gb ^ 2 * ps ^ 2 + (1 + 1 / lp) * zs ^ 2 ≤ ψ1 ^ 2 * (1 - gb) ^ 2) (j : J)
    (b : V × Λ) : ∫ y, (WT ρ Smax gb A zt j b y - W0 ρ A.act j b y) ^ 2 ∂(gaussian ι) ≤ ψ1 ^ 2 := by
  have hg' : 0 < 1 - A.g j b.1 b.2 := by linarith [K.g1 j b.1 b.2]
  have hgb' : 0 < 1 - gb := by linarith [K.gb1]
  have iψ : Integrable (fun y => psi1 Smax (A.act.vt ρ j b) y ^ 2) (gaussian ι) :=
    ((tame_psi1 Smax _).pow 2).integrable
  have e : ∀ y, WT ρ Smax gb A zt j b y - W0 ρ A.act j b y =
      (gb * psi1 Smax (A.act.vt ρ j b) y + zt j b.1 b.2 y) / (1 - A.g j b.1 b.2) := fun y => by
    simp only [WT, W1, ut1, W0, act_g]; field_simp; ring
  have iD : Integrable (fun y => (WT ρ Smax gb A zt j b y - W0 ρ A.act j b y) ^ 2) (gaussian ι) := by
    simp_rw [e]
    exact (((((tame_psi1 Smax _).const_mul gb).add (K.ztT j b.1 b.2)).div_const _).pow 2).integrable
  have pt : ∀ y, (WT ρ Smax gb A zt j b y - W0 ρ A.act j b y) ^ 2 ≤
      ((1 + lp) * gb ^ 2 * psi1 Smax (A.act.vt ρ j b) y ^ 2 + (1 + 1 / lp) * zs ^ 2) / (1 - gb) ^ 2 :=
    fun y => by
    rw [e, div_pow]
    set u := gb * psi1 Smax (A.act.vt ρ j b) y
    set z := zt j b.1 b.2 y
    have hz : z ^ 2 ≤ zs ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (K.gate.zt_le j b.1 b.2 y) 2
    have k : (u + z) ^ 2 ≤ (1 + lp) * u ^ 2 + (1 + 1 / lp) * zs ^ 2 := by
      have k1 : 2 * (u * z) ≤ lp * u ^ 2 + z ^ 2 / lp := by
        have : 0 ≤ (lp * u - z) ^ 2 / lp := by positivity
        have e5 : (lp * u - z) ^ 2 / lp = lp * u ^ 2 - 2 * (u * z) + z ^ 2 / lp := by field_simp; ring
        linarith
      have e6 : (1 + 1 / lp) * z ^ 2 = z ^ 2 + z ^ 2 / lp := by ring
      nlinarith [mul_le_mul_of_nonneg_left hz (by positivity : (0:ℝ) ≤ 1 + 1 / lp)]
    have e7 : (1 + lp) * u ^ 2 = (1 + lp) * gb ^ 2 * psi1 Smax (A.act.vt ρ j b) y ^ 2 := by ring
    rw [e7] at k
    have hgg : (1 - gb) ^ 2 ≤ (1 - A.g j b.1 b.2) ^ 2 :=
      pow_le_pow_left₀ hgb'.le (by linarith [K.gate.g_le j b.1 b.2]) 2
    exact div_le_div₀ (by positivity) k (by positivity) hgg
  have i2 : ∫ y, ((1 + lp) * gb ^ 2 * psi1 Smax (A.act.vt ρ j b) y ^ 2 + (1 + 1 / lp) * zs ^ 2) /
      (1 - gb) ^ 2 ∂(gaussian ι) = ((1 + lp) * gb ^ 2 * ∫ y, psi1 Smax (A.act.vt ρ j b) y ^ 2 ∂(gaussian ι) +
        (1 + 1 / lp) * zs ^ 2) / (1 - gb) ^ 2 := by
    rw [integral_div, integral_add (iψ.const_mul _) (integrable_const _), integral_const_mul]; simp
  have iR : Integrable (fun y => ((1 + lp) * gb ^ 2 * psi1 Smax (A.act.vt ρ j b) y ^ 2 +
      (1 + 1 / lp) * zs ^ 2) / (1 - gb) ^ 2) (gaussian ι) := ((iψ.const_mul _).add (integrable_const _)).div_const _
  refine (integral_mono iD iR pt).trans ?_
  rw [i2, div_le_iff₀ (by positivity)]
  have h5 := hps j b.1
  simp only [act_vt] at h5 ⊢
  have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : (0:ℝ) ≤ (1 + lp) * gb ^ 2)
  linarith

lemma H.pm0 (j : J) (a : V) : 0 ≤ ∫ y, psi1 Smax (vtL A ρ j a) y ∂(gaussian ι) :=
  integral_nonneg fun y => le_max_right _ _

lemma H.Wmean {pm μ1 : ℝ} (hpm : ∀ j a, ∫ y, psi1 Smax (vtL A ρ j a) y ∂(gaussian ι) ≤ pm)
    (hμ : (gb * pm + zs) / (1 - gb) ≤ μ1) (j : J) (b : V × Λ) :
    |∫ y, WT ρ Smax gb A zt j b y ∂(gaussian ι) - 1| ≤ μ1 := by
  rw [show b = (b.1, b.2) from rfl, K.Wint]
  have hg' : 0 < 1 - A.g j b.1 b.2 := by linarith [K.g1 j b.1 b.2]
  have hgb' : 0 < 1 - gb := by linarith [K.gb1]
  rw [add_sub_cancel_left, abs_div, abs_of_pos hg']
  refine le_trans ?_ hμ
  rw [div_le_div_iff₀ hg' hgb']
  have k1 : |gb * ∫ y, psi1 Smax (vtL A ρ j b.1) y ∂(gaussian ι) + ∫ y, zt j b.1 b.2 y ∂(gaussian ι)| ≤
      gb * pm + zs := by
    refine (abs_add_le _ _).trans (add_le_add ?_ (K.zint j b.1 b.2))
    rw [abs_of_nonneg (mul_nonneg K.gb0 (K.pm0 j b.1))]
    exact mul_le_mul_of_nonneg_left (hpm j b.1) K.gb0
  have k2 : 0 ≤ gb * pm + zs := le_trans (abs_nonneg _) k1
  nlinarith [K.gate.g_le j b.1 b.2, abs_nonneg (gb * ∫ y, psi1 Smax (vtL A ρ j b.1) y ∂(gaussian ι) +
    ∫ y, zt j b.1 b.2 y ∂(gaussian ι))]

lemma H.mean1 {pm m0 : ℝ} (hpm : ∀ j a, ∫ y, psi1 Smax (vtL A ρ j a) y ∂(gaussian ι) ≤ pm)
    (hm0 : gb * pm ≤ m0) (j : J) (a : V) :
    |∑ l, A.P0 j a l * ((1 - A.g j a l) * (∫ y, WT ρ Smax gb A zt j (a, l) y ∂(gaussian ι) - 1))| ≤ m0 := by
  have e : ∀ l, A.P0 j a l * ((1 - A.g j a l) * (∫ y, WT ρ Smax gb A zt j (a, l) y ∂(gaussian ι) - 1)) =
      A.P0 j a l * (gb * ∫ y, psi1 Smax (vtL A ρ j a) y ∂(gaussian ι)) +
        A.P0 j a l * ∫ y, zt j a l y ∂(gaussian ι) := fun l => by
    have hg' : (1 : ℝ) - A.g j a l ≠ 0 := by linarith [K.g1 j a l]
    rw [K.Wint]; field_simp; ring
  rw [sum_congr rfl fun l _ => e l, sum_add_distrib, K.zisum, add_zero, ← sum_mul, K.gate.P0_sum,
    one_mul, abs_of_nonneg (mul_nonneg K.gb0 (K.pm0 j a))]
  exact (mul_le_mul_of_nonneg_left (hpm j a) K.gb0).trans hm0

lemma H.mean2 {pm v0 lv : ℝ} (hpm : ∀ j a, ∫ y, psi1 Smax (vtL A ρ j a) y ∂(gaussian ι) ≤ pm) (hlv : 0 < lv)
    (hv0 : ((1 + lv) * res ^ 2 + (1 + 1 / lv) * (gb * pm) ^ 2) / (1 - gb) ≤ v0) (j : J) (a : V) :
    ∑ l, A.P0 j a l * ((1 - A.g j a l) * (∫ y, WT ρ Smax gb A zt j (a, l) y ∂(gaussian ι) - 1) ^ 2) ≤ v0 := by
  have hgb' : 0 < 1 - gb := by linarith [K.gb1]
  set p := gb * ∫ y, psi1 Smax (vtL A ρ j a) y ∂(gaussian ι)
  have hp0 : 0 ≤ p := mul_nonneg K.gb0 (K.pm0 j a)
  have hp1 : p ≤ gb * pm := mul_le_mul_of_nonneg_left (hpm j a) K.gb0
  have e : ∀ l, A.P0 j a l * ((1 - A.g j a l) * (∫ y, WT ρ Smax gb A zt j (a, l) y ∂(gaussian ι) - 1) ^ 2) ≤
      A.P0 j a l * ((1 + 1 / lv) * p ^ 2 + (1 + lv) * (∫ y, zt j a l y ∂(gaussian ι)) ^ 2) / (1 - gb) := fun l => by
    have hg' : 0 < 1 - A.g j a l := by linarith [K.g1 j a l]
    rw [K.Wint, add_sub_cancel_left, div_pow]
    have e2 : (1 - A.g j a l) * ((p + ∫ y, zt j a l y ∂(gaussian ι)) ^ 2 / (1 - A.g j a l) ^ 2) =
        (p + ∫ y, zt j a l y ∂(gaussian ι)) ^ 2 / (1 - A.g j a l) := by field_simp
    rw [e2, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (K.gate.P0_pos j a l).le
    have k : (p + ∫ y, zt j a l y ∂(gaussian ι)) ^ 2 ≤
        (1 + 1 / lv) * p ^ 2 + (1 + lv) * (∫ y, zt j a l y ∂(gaussian ι)) ^ 2 := by
      set z := ∫ y, zt j a l y ∂(gaussian ι)
      have k1 : 2 * (p * z) ≤ p ^ 2 / lv + lv * z ^ 2 := by
        have : 0 ≤ (p - lv * z) ^ 2 / lv := by positivity
        have e5 : (p - lv * z) ^ 2 / lv = p ^ 2 / lv - 2 * (p * z) + lv * z ^ 2 := by field_simp; ring
        linarith
      have e6 : (1 + 1 / lv) * p ^ 2 = p ^ 2 + p ^ 2 / lv := by ring
      nlinarith
    exact div_le_div₀ (by positivity) k hgb' (by linarith [K.gate.g_le j a l])
  refine (sum_le_sum fun l _ => e l).trans ?_
  rw [← sum_div]
  refine le_trans ?_ hv0
  refine div_le_div_of_nonneg_right ?_ hgb'.le
  have e3 : ∑ l, A.P0 j a l * ((1 + 1 / lv) * p ^ 2 + (1 + lv) * (∫ y, zt j a l y ∂(gaussian ι)) ^ 2) =
      (1 + 1 / lv) * p ^ 2 * ∑ l, A.P0 j a l + (1 + lv) * ∑ l, A.P0 j a l * (∫ y, zt j a l y ∂(gaussian ι)) ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun l _ => by ring
  rw [e3, K.gate.P0_sum]
  have h5 := K.gate.zt_res j a
  have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : (0:ℝ) ≤ 1 + lv)
  have h7 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp0 hp1 2) (by positivity : (0:ℝ) ≤ 1 + 1 / lv)
  linarith

end

end Mldsa.LawG.Lb.LStepP
