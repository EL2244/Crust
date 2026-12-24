import Graupel.Proof.GLawGLStepH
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

lemma H.dom_a (j : J) (a : V) (l : Λ) (ξ : Ξ) (hc : |A.theta ρ j a (S.x ξ)| ≤ cap) :
    A.pa j a l ξ ≤ A.P0 j a l * (aI ρ A.act j (a, l) (S.x ξ) + eLT S ρ Smax cap ρ1 A j (a, l) ξ) := by
  have hP := K.gate.P0_pos j a l
  simp only [eLT, if_pos hc]
  split
  · rw [aI_eq]; field_simp; linarith
  · rename_i h
    have := K.gate.above_le j a l ξ hc (not_le.1 h)
    rw [aI_eq]; nlinarith

lemma H.dom_r (j : J) (a : V) (l : Λ) (ξ : Ξ) (hc : |A.theta ρ j a (S.x ξ)| ≤ cap) :
    A.pr j a l ξ ≤ A.P0 j a l *
      (bW ρ A.act (WT ρ Smax gb A zt) j (a, l) (S.x ξ) + eRT S ρ Smax cap ρ1 A zt j (a, l) ξ) := by
  have hP := K.gate.P0_pos j a l
  simp only [eRT, if_pos hc]
  rw [K.bWe]
  split
  · have := K.ψ0 j (a, l) (S.x ξ)
    have e : 1 - aI ρ A.act j (a, l) (S.x ξ) + gb * smooth ρ (psi1 Smax (A.act.vt ρ j (a, l))) (S.x ξ) +
        smooth ρ (zt j (a, l).1 (a, l).2) (S.x ξ) + (A.pr j (a, l).1 (a, l).2 ξ / A.P0 j (a, l).1 (a, l).2 -
              (1 - aI ρ A.act j (a, l) (S.x ξ) + smooth ρ (zt j (a, l).1 (a, l).2) (S.x ξ))) =
        A.pr j a l ξ / A.P0 j a l + gb * smooth ρ (psi1 Smax (A.act.vt ρ j (a, l))) (S.x ξ) := by ring
    rw [e, mul_add, mul_div_cancel₀ _ hP.ne']
    nlinarith [mul_nonneg (mul_nonneg hP.le K.gb0) this]
  · rename_i h
    have h2 := K.gate.above_ge j a l ξ hc (not_le.1 h)
    have j1 := (le_max_left _ _).trans (K.jen j (a, l) (S.x ξ))
    simp only [act_S] at j1
    have j2 := mul_le_mul_of_nonneg_left j1 K.gb0
    have e : 1 - aI ρ A.act j (a, l) (S.x ξ) + gb * smooth ρ (psi1 Smax (A.act.vt ρ j (a, l))) (S.x ξ) +
        smooth ρ (zt j (a, l).1 (a, l).2) (S.x ξ) + (ρ1 * (A.g j (a, l).1 (a, l).2 * Real.exp Smax) +
              (A.pa j (a, l).1 (a, l).2 ξ + A.pr j (a, l).1 (a, l).2 ξ) / A.P0 j (a, l).1 (a, l).2 - 1 -
              smooth ρ (zt j (a, l).1 (a, l).2) (S.x ξ)) =
        (A.pa j a l ξ + A.pr j a l ξ) / A.P0 j a l - A.g j a l * Real.exp (A.theta ρ j a (S.x ξ)) +
          gb * smooth ρ (psi1 Smax (A.act.vt ρ j (a, l))) (S.x ξ) + ρ1 * (A.g j a l * Real.exp Smax) := by
      rw [aI_eq]; ring
    rw [e, mul_add, mul_add, mul_sub, mul_div_cancel₀ _ hP.ne']
    nlinarith [mul_le_mul_of_nonneg_left j2 hP.le]

lemma H.rel_a {η1' η1 : ℝ} (hη1a : ρ0 + η * (cap + bb ^ 2 / 2) ≤ η1') (hη1b : ρ1 ≤ η1')
    (hη1' : η1' ≤ η1) (j : J) (b : V × Λ) (ξ : Ξ) :
    |eLT S ρ Smax cap ρ1 A j b ξ| ≤ η1 * aI ρ A.act j b (S.x ξ) := by
  have hη10 : 0 ≤ η1 := (K.ρ1n.trans hη1b).trans hη1'
  suffices hs : |eLT S ρ Smax cap ρ1 A j b ξ| ≤ η1' * aI ρ A.act j b (S.x ξ) from
    hs.trans (mul_le_mul_of_nonneg_right hη1' (by rw [aI_eq]; exact (mul_pos (K.gate.g_pos j b.1 b.2) (Real.exp_pos _)).le))
  have hη10 : 0 ≤ η1' := K.ρ1n.trans hη1b
  have ha := (mul_pos (K.gate.g_pos j b.1 b.2) (Real.exp_pos (A.theta ρ j b.1 (S.x ξ)))).le
  simp only [eLT]
  split
  · rename_i hc
    split
    · rename_i hw
      have w := K.win' j b.1 b.2 ξ hc hw
      have hS' := K.S'_le j b.1 (S.x ξ) hc
      have k : ρ0 + η * |A.theta' ρ j b.1 (S.x ξ)| ≤ η1' :=
        le_trans (by nlinarith [mul_le_mul_of_nonneg_left hS' K.ηn]) hη1a
      rw [aI_eq]
      exact w.trans (mul_le_mul_of_nonneg_right k ha)
    · rw [abs_of_nonneg (mul_nonneg K.ρ1n (by rw [aI_eq]; exact ha))]
      exact mul_le_mul_of_nonneg_right hη1b (by rw [aI_eq]; exact ha)
  · simp only [abs_zero]; exact mul_nonneg hη10 (by rw [aI_eq]; exact ha)

lemma H.rel_r {η1' η1 : ℝ} (hη1a : ρ0 + η * (cap + bb ^ 2 / 2) ≤ η1') (hη1b : ρ1 ≤ η1')
    (hη1' : η1' ≤ η1) (hη1c : zh + η1' * cb ≤ η1 * (1 - cb - zs)) (j : J) (b : V × Λ) (ξ : Ξ) :
    |eRT S ρ Smax cap ρ1 A zt j b ξ| ≤ η1 * bW ρ A.act (WT ρ Smax gb A zt) j b (S.x ξ) := by
  have hη10' : 0 ≤ η1' := K.ρ1n.trans hη1b
  have hη10 : 0 ≤ η1 := hη10'.trans hη1'
  have hb := K.bWq j b.1 b.2 (S.x ξ)
  have key : zh + η1' * cb ≤ η1 * bW ρ A.act (WT ρ Smax gb A zt) j b (S.x ξ) :=
    hη1c.trans (mul_le_mul_of_nonneg_left hb hη10)
  simp only [eRT]
  split
  · rename_i hc
    have hz := K.label' j b.1 b.2 ξ hc
    split
    · rename_i hw
      have w := K.win' j b.1 b.2 ξ hc hw
      have hS' := K.S'_le j b.1 (S.x ξ) hc
      have k : ρ0 + η * |A.theta' ρ j b.1 (S.x ξ)| ≤ η1' :=
        le_trans (by nlinarith [mul_le_mul_of_nonneg_left hS' K.ηn]) hη1a
      have ha : A.g j b.1 b.2 * Real.exp (A.theta ρ j b.1 (S.x ξ)) ≤ cb :=
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hw) (K.gate.g_pos j b.1 b.2).le).trans
          (K.gate.c_le j b.1 b.2)
      have ha0 := (mul_pos (K.gate.g_pos j b.1 b.2) (Real.exp_pos (A.theta ρ j b.1 (S.x ξ)))).le
      have e2 : |A.pa j b.1 b.2 ξ / A.P0 j b.1 b.2 - A.g j b.1 b.2 * Real.exp (A.theta ρ j b.1 (S.x ξ))| ≤
          η1' * cb := w.trans (mul_le_mul k ha ha0 hη10')
      have e3 : A.pr j b.1 b.2 ξ / A.P0 j b.1 b.2 -
          (1 - aI ρ A.act j b (S.x ξ) + smooth ρ (zt j b.1 b.2) (S.x ξ)) =
          ((A.pa j b.1 b.2 ξ + A.pr j b.1 b.2 ξ) / A.P0 j b.1 b.2 - 1 - smooth ρ (zt j b.1 b.2) (S.x ξ)) -
            (A.pa j b.1 b.2 ξ / A.P0 j b.1 b.2 - A.g j b.1 b.2 * Real.exp (A.theta ρ j b.1 (S.x ξ))) := by
        rw [aI_eq]; ring
      rw [e3]
      exact (abs_sub _ _).trans (by linarith)
    · have hc0 : 0 ≤ A.g j b.1 b.2 * Real.exp Smax :=
        (mul_pos (K.gate.g_pos j b.1 b.2) (Real.exp_pos _)).le
      have k1 : ρ1 * (A.g j b.1 b.2 * Real.exp Smax) ≤ η1' * cb :=
        mul_le_mul hη1b (K.gate.c_le j b.1 b.2) hc0 hη10'
      have e3 : ρ1 * (A.g j b.1 b.2 * Real.exp Smax) +
          (A.pa j b.1 b.2 ξ + A.pr j b.1 b.2 ξ) / A.P0 j b.1 b.2 - 1 - smooth ρ (zt j b.1 b.2) (S.x ξ) =
          ρ1 * (A.g j b.1 b.2 * Real.exp Smax) +
            ((A.pa j b.1 b.2 ξ + A.pr j b.1 b.2 ξ) / A.P0 j b.1 b.2 - 1 - smooth ρ (zt j b.1 b.2) (S.x ξ)) := by
        ring
      rw [e3]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (mul_nonneg K.ρ1n hc0)]
      linarith
  · simp only [abs_zero]; exact mul_nonneg hη10 (by linarith [K.cbz])

lemma H.mass_ge (j : J) (a : V) (ξ : Ξ) :
    1 ≤ ∑ l, A.P0 j a l * (aI ρ A.act j (a, l) (S.x ξ) +
      bW ρ A.act (WT ρ Smax gb A zt) j (a, l) (S.x ξ)) := by
  rw [K.mass]
  have : 0 ≤ smooth ρ (psi1 Smax (vtL A ρ j a)) (S.x ξ) := sm_nonneg (fun _ => le_max_right _ _) ρ _
  nlinarith [mul_nonneg K.gb0 this]

lemma H.ee (j : J) (a : V) (ξ : Ξ) :
    ∑ l, A.P0 j a l * (eLT S ρ Smax cap ρ1 A j (a, l) ξ + eRT S ρ Smax cap ρ1 A zt j (a, l) ξ) =
      if |A.theta ρ j a (S.x ξ)| ≤ cap ∧ Smax < A.theta ρ j a (S.x ξ) then
        ρ1 * ∑ l, A.P0 j a l * (A.g j a l * (Real.exp (A.theta ρ j a (S.x ξ)) + Real.exp Smax)) else 0 := by
  by_cases hc : |A.theta ρ j a (S.x ξ)| ≤ cap
  · by_cases hw : A.theta ρ j a (S.x ξ) ≤ Smax
    · rw [if_neg (fun h => absurd h.2 (not_lt.2 hw))]
      have e : ∀ l, A.P0 j a l * (eLT S ρ Smax cap ρ1 A j (a, l) ξ + eRT S ρ Smax cap ρ1 A zt j (a, l) ξ) =
          (A.pa j a l ξ + A.pr j a l ξ) - A.P0 j a l - A.P0 j a l * smooth ρ (zt j a l) (S.x ξ) := fun l => by
        have hP := K.gate.P0_pos j a l
        simp only [eLT, eRT, if_pos hc, if_pos hw]
        field_simp; ring
      rw [sum_congr rfl fun l _ => e l, sum_sub_distrib, sum_sub_distrib, K.gate.total, K.gate.P0_sum,
        K.zsum]
      ring
    · rw [if_pos ⟨hc, not_le.1 hw⟩, mul_sum]
      have e : ∀ l, A.P0 j a l * (eLT S ρ Smax cap ρ1 A j (a, l) ξ + eRT S ρ Smax cap ρ1 A zt j (a, l) ξ) =
          ρ1 * (A.P0 j a l * (A.g j a l * (Real.exp (A.theta ρ j a (S.x ξ)) + Real.exp Smax))) +
            ((A.pa j a l ξ + A.pr j a l ξ) - A.P0 j a l - A.P0 j a l * smooth ρ (zt j a l) (S.x ξ)) :=
        fun l => by
        have hP := K.gate.P0_pos j a l
        simp only [eLT, eRT, if_pos hc, if_neg hw, aI_eq]
        field_simp; ring
      rw [sum_congr rfl fun l _ => e l, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, K.gate.total,
        K.gate.P0_sum, K.zsum]
      ring
  · rw [if_neg (fun h => hc h.1)]
    refine sum_eq_zero fun l _ => ?_
    simp [eLT, eRT, if_neg hc]

lemma H.ee_nonneg (j : J) (a : V) (ξ : Ξ) :
    0 ≤ ∑ l, A.P0 j a l * (eLT S ρ Smax cap ρ1 A j (a, l) ξ + eRT S ρ Smax cap ρ1 A zt j (a, l) ξ) := by
  rw [K.ee]
  split
  · refine mul_nonneg K.ρ1n (sum_nonneg fun l _ => ?_)
    have := K.gate.P0_pos j a l
    have := K.gate.g_pos j a l
    positivity
  · exact le_rfl

lemma H.clip (j : J) (a : V) (ξ : Ξ) :
    ∑ l, A.P0 j a l * (aI ρ A.act j (a, l) (S.x ξ) + eLT S ρ Smax cap ρ1 A j (a, l) ξ +
      (bW ρ A.act (WT ρ Smax gb A zt) j (a, l) (S.x ξ) + eRT S ρ Smax cap ρ1 A zt j (a, l) ξ)) - 1 ≤
      gb * smooth ρ (psi1 Smax (vtL A ρ j a)) (S.x ξ) +
        (if Smax < A.theta ρ j a (S.x ξ) then 2 * ρ1 * gb * Real.exp (A.theta ρ j a (S.x ξ)) else 0) := by
  have e : ∀ l, A.P0 j a l * (aI ρ A.act j (a, l) (S.x ξ) + eLT S ρ Smax cap ρ1 A j (a, l) ξ +
      (bW ρ A.act (WT ρ Smax gb A zt) j (a, l) (S.x ξ) + eRT S ρ Smax cap ρ1 A zt j (a, l) ξ)) =
      A.P0 j a l * (aI ρ A.act j (a, l) (S.x ξ) + bW ρ A.act (WT ρ Smax gb A zt) j (a, l) (S.x ξ)) +
        A.P0 j a l * (eLT S ρ Smax cap ρ1 A j (a, l) ξ + eRT S ρ Smax cap ρ1 A zt j (a, l) ξ) :=
    fun l => by ring
  rw [sum_congr rfl fun l _ => e l, sum_add_distrib, K.mass, K.ee]
  split
  · rename_i h
    rw [if_pos h.2]
    have k : ∑ l, A.P0 j a l * (A.g j a l * (Real.exp (A.theta ρ j a (S.x ξ)) + Real.exp Smax)) ≤
        gb * (2 * Real.exp (A.theta ρ j a (S.x ξ))) := by
      have h2 : Real.exp Smax ≤ Real.exp (A.theta ρ j a (S.x ξ)) := Real.exp_le_exp.2 h.2.le
      calc ∑ l, A.P0 j a l * (A.g j a l * (Real.exp (A.theta ρ j a (S.x ξ)) + Real.exp Smax)) ≤
          ∑ l, A.P0 j a l * (gb * (2 * Real.exp (A.theta ρ j a (S.x ξ)))) :=
            sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
              (mul_le_mul (K.gate.g_le j a l) (by linarith) (by positivity) K.gb0)
              (K.gate.P0_pos j a l).le
        _ = _ := by rw [← sum_mul, K.gate.P0_sum, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left k K.ρ1n]
  · split
    · have : 0 ≤ 2 * ρ1 * gb * Real.exp (A.theta ρ j a (S.x ξ)) := by
        have := K.ρ1n; have := K.gb0; positivity
      linarith
    · linarith

end

end Mldsa.LawG.Lb.LStepP
