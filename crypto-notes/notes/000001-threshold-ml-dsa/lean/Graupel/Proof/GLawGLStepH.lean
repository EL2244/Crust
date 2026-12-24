import Graupel.Proof.GLawGLStepBase
import Graupel.Proof.Rejection.AdIdeal
import Graupel.Proof.Rejection.LDefs
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Lb
open Mldsa.LawG.Ad

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V Λ : Type} [Fintype Λ] {Ξ : Type} [Fintype Ξ] {Y : Layout ι J}

noncomputable def eLT (S : Source Ξ ι) (ρ Smax cap ρ1 : ℝ) (A : Tests Y V Λ Ξ) (j : J) (b : V × Λ)
    (ξ : Ξ) : ℝ :=
  if |A.theta ρ j b.1 (S.x ξ)| ≤ cap then
    (if A.theta ρ j b.1 (S.x ξ) ≤ Smax then A.pa j b.1 b.2 ξ / A.P0 j b.1 b.2 - aI ρ A.act j b (S.x ξ)
      else ρ1 * aI ρ A.act j b (S.x ξ))
  else 0

noncomputable def eRT (S : Source Ξ ι) (ρ Smax cap ρ1 : ℝ) (A : Tests Y V Λ Ξ)
    (zt : J → V → Λ → (ι → ℝ) → ℝ) (j : J) (b : V × Λ) (ξ : Ξ) : ℝ :=
  if |A.theta ρ j b.1 (S.x ξ)| ≤ cap then
    (if A.theta ρ j b.1 (S.x ξ) ≤ Smax then
      A.pr j b.1 b.2 ξ / A.P0 j b.1 b.2 - (1 - aI ρ A.act j b (S.x ξ) + smooth ρ (zt j b.1 b.2) (S.x ξ))
    else ρ1 * (A.g j b.1 b.2 * Real.exp Smax) + (A.pa j b.1 b.2 ξ + A.pr j b.1 b.2 ξ) / A.P0 j b.1 b.2 -
      1 - smooth ρ (zt j b.1 b.2) (S.x ξ))
  else 0

noncomputable def vtL (A : Tests Y V Λ Ξ) (ρ : ℝ) (j : J) (a : V) : ι → ℝ := (ρ ^ 2)⁻¹ • A.v j a

namespace LStepP

lemma act_g (A : Tests Y V Λ Ξ) (j : J) (b : V × Λ) : A.act.g j b = A.g j b.1 b.2 := rfl
lemma act_S (A : Tests Y V Λ Ξ) (ρ : ℝ) (j : J) (b : V × Λ) (x : ι → ℝ) :
    A.act.S ρ j b x = A.theta ρ j b.1 x := rfl
lemma act_vt (A : Tests Y V Λ Ξ) (ρ : ℝ) (j : J) (b : V × Λ) : A.act.vt ρ j b = vtL A ρ j b.1 := rfl
lemma aI_eq (A : Tests Y V Λ Ξ) (ρ : ℝ) (j : J) (b : V × Λ) (x : ι → ℝ) :
    aI ρ A.act j b x = A.g j b.1 b.2 * Real.exp (A.theta ρ j b.1 x) := rfl

lemma S'_eq (A : Tests Y V Λ Ξ) (ρ : ℝ) (j : J) (a : V) (x : ι → ℝ) :
    A.theta' ρ j a x = A.theta ρ j a x + normSq (A.v j a) / (2 * ρ ^ 2) := by
  unfold Tests.theta' Tests.theta logRatio; ring

structure H (S : Source Ξ ι) (ρ bb Smax cap gb cb ρ0 η ρ1 zs zh res : ℝ) (A : Tests Y V Λ Ξ)
    (zt : J → V → Λ → (ι → ℝ) → ℝ) : Prop where
  gate : FairWithin S ρ bb Smax cap gb cb ρ0 η ρ1 zs zh res A zt
  h0 : 0 < ρ
  h1 : ρ < 1
  gb0 : 0 ≤ gb
  gb1 : gb < 1
  cbz : cb + zs < 1
  ρ0n : 0 ≤ ρ0
  ηn : 0 ≤ η
  ρ1n : 0 ≤ ρ1
  zhn : 0 ≤ zh
  zsn : 0 ≤ zs

variable {S : Source Ξ ι} {ρ bb Smax cap gb cb ρ0 η ρ1 zs zh res : ℝ} {A : Tests Y V Λ Ξ}
  {zt : J → V → Λ → (ι → ℝ) → ℝ}

section
variable (K : H S ρ bb Smax cap gb cb ρ0 η ρ1 zs zh res A zt)
include K

lemma H.g1 (j : J) (a : V) (l : Λ) : A.g j a l < 1 := (K.gate.g_le j a l).trans_lt K.gb1

lemma H.ztT (j : J) (a : V) (l : Λ) : Tame (zt j a l) := tame_bdd (K.gate.zt_meas j a l) (K.gate.zt_le j a l)

lemma H.zs' (j : J) (a : V) (l : Λ) (x : ι → ℝ) : |smooth ρ (zt j a l) x| ≤ zs :=
  sm_abs_le (K.gate.zt_le j a l) ρ x

lemma H.ψ0 (j : J) (b : V × Λ) (x : ι → ℝ) : 0 ≤ smooth ρ (psi1 Smax (A.act.vt ρ j b)) x :=
  sm_nonneg (fun _ => le_max_right _ _) ρ x

lemma H.jen (j : J) (b : V × Λ) (x : ι → ℝ) :
    max (Real.exp (A.act.S ρ j b x) - Real.exp Smax) 0 ≤ smooth ρ (psi1 Smax (A.act.vt ρ j b)) x :=
  (Ad.specIdealA (Ξ := Ξ) Y S ρ Smax gb A.act K.h0 K.h1 (fun j b => K.gate.g_pos j b.1 b.2)
    (fun j b => K.g1 j b.1 b.2)).2.2.2.2.2 j b x

lemma H.bWe (j : J) (b : V × Λ) (x : ι → ℝ) :
    bW ρ A.act (WT ρ Smax gb A zt) j b x = 1 - aI ρ A.act j b x +
      gb * smooth ρ (psi1 Smax (A.act.vt ρ j b)) x + smooth ρ (zt j b.1 b.2) x := by
  have hg' : (1 : ℝ) - A.g j b.1 b.2 ≠ 0 := by linarith [K.g1 j b.1 b.2]
  have e : (fun y => (1 - A.act.g j b) * WT ρ Smax gb A zt j b y) =
      fun y => (1 - A.g j b.1 b.2 * wl (A.act.vt ρ j b) y + gb * psi1 Smax (A.act.vt ρ j b) y) +
        zt j b.1 b.2 y := by
    funext y; simp only [WT, W1, ut1, act_g]; field_simp
  unfold Lb.bW; rw [e]
  have t1 : Tame fun y => 1 - A.g j b.1 b.2 * wl (A.act.vt ρ j b) y :=
    (Tame.const 1).sub ((tame_wl _).const_mul _)
  have t2 : Tame fun y => gb * psi1 Smax (A.act.vt ρ j b) y := (tame_psi1 Smax _).const_mul gb
  rw [sm_add (t1.add t2) (K.ztT j b.1 b.2), sm_add t1 t2,
    sm_sub (Tame.const 1) ((tame_wl _).const_mul _), sm_const, sm_const_mul, sm_const_mul,
    IdealP.sm_wl K.h0 K.h1 A.act j b x]
  rfl

lemma H.bWl (j : J) (a : V) (l : Λ) (x : ι → ℝ) :
    1 - min (gb * Real.exp (A.theta ρ j a x)) cb - zs ≤ bW ρ A.act (WT ρ Smax gb A zt) j (a, l) x := by
  rw [K.bWe]
  have z1 := (abs_le.1 (K.zs' j a l x)).1
  have j1 := K.jen j (a, l) x
  have hψ := K.ψ0 j (a, l) x
  simp only [act_S, aI_eq] at j1 ⊢
  have hg := K.gate.g_pos j a l
  have hgl := K.gate.g_le j a l
  have hcl := K.gate.c_le j a l
  rcases le_or_gt (A.theta ρ j a x) Smax with h | h
  · have e1 : Real.exp (A.theta ρ j a x) ≤ Real.exp Smax := Real.exp_le_exp.2 h
    have k1 : A.g j a l * Real.exp (A.theta ρ j a x) ≤ min (gb * Real.exp (A.theta ρ j a x)) cb :=
      le_min (mul_le_mul_of_nonneg_right hgl (Real.exp_pos _).le)
        ((mul_le_mul_of_nonneg_left e1 hg.le).trans hcl)
    nlinarith [mul_nonneg K.gb0 hψ]
  · have e1 : Real.exp Smax ≤ Real.exp (A.theta ρ j a x) := Real.exp_le_exp.2 h.le
    have k1 : A.g j a l * Real.exp Smax ≤ min (gb * Real.exp (A.theta ρ j a x)) cb :=
      le_min (mul_le_mul hgl e1 (Real.exp_pos _).le K.gb0) hcl
    have k2 : Real.exp (A.theta ρ j a x) - Real.exp Smax ≤ smooth ρ (psi1 Smax (A.act.vt ρ j (a, l))) x :=
      (le_max_left _ _).trans j1
    have k3 := mul_le_mul_of_nonneg_left k2 K.gb0
    have k4 : 0 ≤ (gb - A.g j a l) * (Real.exp (A.theta ρ j a x) - Real.exp Smax) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith

lemma H.bWq (j : J) (a : V) (l : Λ) (x : ι → ℝ) :
    1 - cb - zs ≤ bW ρ A.act (WT ρ Smax gb A zt) j (a, l) x :=
  le_trans (by linarith [min_le_right (gb * Real.exp (A.theta ρ j a x)) cb]) (K.bWl j a l x)

lemma H.zsum (j : J) (a : V) (x : ι → ℝ) : ∑ l, A.P0 j a l * smooth ρ (zt j a l) x = 0 := by
  have : (fun y => ∑ l, A.P0 j a l * zt j a l y) = fun _ => (0 : ℝ) := funext (K.gate.zt_sum j a)
  rw [← sm_const ρ 0 x, ← this, sm_sum _ (fun l _ => (K.ztT j a l).const_mul _) ρ x]
  exact sum_congr rfl fun l _ => (sm_const_mul _ _ ρ x).symm

lemma H.mass (j : J) (a : V) (x : ι → ℝ) :
    ∑ l, A.P0 j a l * (aI ρ A.act j (a, l) x + bW ρ A.act (WT ρ Smax gb A zt) j (a, l) x) =
      1 + gb * smooth ρ (psi1 Smax (vtL A ρ j a)) x := by
  have e : ∀ l, A.P0 j a l * (aI ρ A.act j (a, l) x + bW ρ A.act (WT ρ Smax gb A zt) j (a, l) x) =
      A.P0 j a l * (1 + gb * smooth ρ (psi1 Smax (vtL A ρ j a)) x) + A.P0 j a l * smooth ρ (zt j a l) x :=
    fun l => by rw [K.bWe]; simp only [act_vt]; ring
  rw [sum_congr rfl fun l _ => e l, sum_add_distrib, K.zsum, ← sum_mul, K.gate.P0_sum, one_mul,
    add_zero]

lemma wl_int (u : ι → ℝ) : ∫ y, wl u y ∂(gaussian ι) = 1 := by
  have := _root_.Mldsa.LawG.integral_wl_shift u 0 1
  simp only [zero_add, one_smul, zero_dotProduct, neg_zero, one_pow, one_mul, zero_sub] at this
  rw [this]
  have : -(normSq u / 2) + normSq u / 2 = 0 := by ring
  rw [this, Real.exp_zero]

lemma H.Wint (j : J) (a : V) (l : Λ) : ∫ y, WT ρ Smax gb A zt j (a, l) y ∂(gaussian ι) =
    1 + (gb * ∫ y, psi1 Smax (vtL A ρ j a) y ∂(gaussian ι) + ∫ y, zt j a l y ∂(gaussian ι)) / (1 - A.g j a l) := by
  have hg' : (1 : ℝ) - A.g j a l ≠ 0 := by linarith [K.g1 j a l]
  have t1 := (tame_wl (A.act.vt ρ j (a, l))).integrable
  have t2 := (tame_psi1 Smax (A.act.vt ρ j (a, l))).integrable
  have t3 := (K.ztT j a l).integrable
  have e : (fun y => WT ρ Smax gb A zt j (a, l) y) = fun y =>
      ((1 - A.g j a l * wl (A.act.vt ρ j (a, l)) y) + gb * psi1 Smax (A.act.vt ρ j (a, l)) y +
        zt j a l y) / (1 - A.g j a l) := by
    funext y; simp only [WT, W1, ut1, act_g]; ring
  have i1 : Integrable (fun y => 1 - A.g j a l * wl (A.act.vt ρ j (a, l)) y) (gaussian ι) :=
    (integrable_const _).sub (t1.const_mul _)
  have i2 : Integrable (fun y => gb * psi1 Smax (A.act.vt ρ j (a, l)) y) (gaussian ι) := t2.const_mul _
  have i3 : Integrable (fun y => A.g j a l * wl (A.act.vt ρ j (a, l)) y) (gaussian ι) := t1.const_mul _
  have i12 : Integrable (fun y => 1 - A.g j a l * wl (A.act.vt ρ j (a, l)) y +
      gb * psi1 Smax (A.act.vt ρ j (a, l)) y) (gaussian ι) := i1.add i2
  rw [e, integral_div, integral_add i12 t3, integral_add i1 i2, integral_sub (integrable_const _) i3,
    integral_const_mul, integral_const_mul, wl_int K (A.act.vt ρ j (a, l))]
  simp only [act_vt, integral_const, probReal_univ, smul_eq_mul, one_mul]
  field_simp
  ring

lemma H.zint (j : J) (a : V) (l : Λ) : |∫ y, zt j a l y ∂(gaussian ι)| ≤ zs :=
  abs_integral_le (K.gate.zt_le j a l)

lemma H.zisum (j : J) (a : V) : ∑ l, A.P0 j a l * ∫ y, zt j a l y ∂(gaussian ι) = 0 := by
  simp_rw [← integral_const_mul]
  rw [← integral_finset_sum _ fun l _ => ((K.ztT j a l).integrable).const_mul _]
  simp [K.gate.zt_sum j a]

lemma H.S'_le (j : J) (a : V) (x : ι → ℝ) (hc : |A.theta ρ j a x| ≤ cap) :
    |A.theta' ρ j a x| ≤ cap + bb ^ 2 / 2 := by
  rw [S'_eq]
  have hv := K.gate.v_le j a
  have h0 := K.h0
  have k1 : normSq (A.v j a) / (2 * ρ ^ 2) ≤ bb ^ 2 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have k2 : 0 ≤ normSq (A.v j a) / (2 * ρ ^ 2) := by unfold normSq; positivity
  rw [abs_le] at hc ⊢; constructor <;> linarith

lemma H.label' (j : J) (a : V) (l : Λ) (ξ : Ξ) (hc : |A.theta ρ j a (S.x ξ)| ≤ cap) :
    |(A.pa j a l ξ + A.pr j a l ξ) / A.P0 j a l - 1 - smooth ρ (zt j a l) (S.x ξ)| ≤ zh := by
  have hP := K.gate.P0_pos j a l
  have e1 : (A.pa j a l ξ + A.pr j a l ξ) / A.P0 j a l - 1 - smooth ρ (zt j a l) (S.x ξ) =
      (A.pa j a l ξ + A.pr j a l ξ - A.P0 j a l * (1 + smooth ρ (zt j a l) (S.x ξ))) / A.P0 j a l := by
    field_simp; ring
  rw [e1, abs_div, abs_of_pos hP, div_le_iff₀ hP]
  have := K.gate.label j a l ξ hc
  linarith

lemma H.win' (j : J) (a : V) (l : Λ) (ξ : Ξ) (hc : |A.theta ρ j a (S.x ξ)| ≤ cap)
    (hw : A.theta ρ j a (S.x ξ) ≤ Smax) :
    |A.pa j a l ξ / A.P0 j a l - A.g j a l * Real.exp (A.theta ρ j a (S.x ξ))| ≤
      (ρ0 + η * |A.theta' ρ j a (S.x ξ)|) * (A.g j a l * Real.exp (A.theta ρ j a (S.x ξ))) := by
  have hP := K.gate.P0_pos j a l
  have e1 : A.pa j a l ξ / A.P0 j a l - A.g j a l * Real.exp (A.theta ρ j a (S.x ξ)) =
      (A.pa j a l ξ - A.P0 j a l * (A.g j a l * Real.exp (A.theta ρ j a (S.x ξ)))) / A.P0 j a l := by
    field_simp
  rw [e1, abs_div, abs_of_pos hP, div_le_iff₀ hP]
  have := K.gate.window j a l ξ hc hw
  linarith

end

end LStepP

end Mldsa.LawG.Lb
