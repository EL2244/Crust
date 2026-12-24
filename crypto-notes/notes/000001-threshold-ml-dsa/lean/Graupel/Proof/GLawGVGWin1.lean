import Graupel.Proof.GLawGVGSpec
import Graupel.Proof.GLawGVGWinBase
open Graupel.Rejection Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Mldsa.LawG.VG
open Graupel.Rejection.Abstract (Layout)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V : Type} {Ξ : Type} [Fintype Ξ] {Y : Layout ι J}

namespace VgwinP

lemma accSum_nonneg (P : TestPlan) {q : ℤ → ℝ} (hq : ∀ a, 0 ≤ q a) {w : Fin (2 ^ P.maskBits) → ℝ}
    (hw : ∀ lam, 0 ≤ w lam) (l : ℕ) (s : ℤ) : 0 ≤ TestPlan.acceptedSum P q w l s :=
  sum_nonneg fun lam _ => by split <;> [exact mul_nonneg (hw lam) (hq _); exact le_rfl]

lemma rejSum_nonneg (P : TestPlan) {q : ℤ → ℝ} (hq : ∀ a, 0 ≤ q a) {w : Fin (2 ^ P.maskBits) → ℝ}
    (hw : ∀ lam, 0 ≤ w lam) (l : ℕ) (s : ℤ) : 0 ≤ rejSum P q w l s :=
  sum_nonneg fun lam _ => by split <;> [exact le_rfl; exact mul_nonneg (hw lam) (hq _)]

lemma accSum_rel (P : TestPlan) {q : ℤ → ℝ} (hq : ∀ a, 0 ≤ q a) {w w' : Fin (2 ^ P.maskBits) → ℝ} {c : ℝ}
    (hw : ∀ lam, |w lam - w' lam| ≤ c * w' lam) (l : ℕ) (s : ℤ) :
    |TestPlan.acceptedSum P q w l s - TestPlan.acceptedSum P q w' l s| ≤ c * TestPlan.acceptedSum P q w' l s := by
  unfold TestPlan.acceptedSum
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun lam _ => ?_)
  split
  · rw [← sub_mul, abs_mul, abs_of_nonneg (hq _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw lam) (hq _)
  · simp

lemma mask_rel {P : TestPlan} {q : ℤ → ℝ} {K : ℕ} {Z : Band K} {dS : Fin K → ℂ} {U : Use Y V Ξ P}
    {S : Source Ξ ι} {ρ nat eps bb Smax cap : ℝ} {C : ℕ → ℝ}
    (hN : GateNumV P q Z dS U S ρ nat eps bb Smax cap C) (j : J) (a : V) (ξ : Ξ) :
    ∀ lam, |U.Pm j a ξ lam - TestPlan.uniformWeight P lam| ≤ C 0 * TestPlan.uniformWeight P lam := fun lam => by
  have := hN.mask j a ξ lam
  simp only [TestPlan.uniformWeight]
  rw [mul_one_div]
  exact this

lemma Pm_nonneg {P : TestPlan} {q : ℤ → ℝ} {K : ℕ} {Z : Band K} {dS : Fin K → ℂ} {U : Use Y V Ξ P}
    {S : Source Ξ ι} {ρ nat eps bb Smax cap : ℝ} {C : ℕ → ℝ}
    (hN : GateNumV P q Z dS U S ρ nat eps bb Smax cap C) (hC : C 0 < 1) (j : J) (a : V) (ξ : Ξ) :
    ∀ lam, 0 ≤ U.Pm j a ξ lam := fun lam => by
  have h := abs_le.1 (hN.mask j a ξ lam)
  have hp : (0 : ℝ) < 2 ^ P.maskBits := by positivity
  have : C 0 / 2 ^ P.maskBits ≤ 1 / 2 ^ P.maskBits := div_le_div_of_nonneg_right hC.le hp.le
  linarith [h.1]

lemma refSum_le_K0 (P : TestPlan) (hP : P.OK) {nat : ℝ} (hnat : 0 < nat) (l : ℕ) (hl : l < P.modulus) :
    refSum P (1 / nat) l 0 P.low ≤ K0 P nat := by
  classical
  set T := (univ.filter fun lam => P.accepts l lam = true ∧ (P.low : ℤ) ≤ P.arg l lam - 0)
  have hinj : Set.InjOn (fun lam => P.arg l lam) T := by
    intro x hx y hy hxy
    by_contra hne
    have hx' := (Finset.mem_filter.1 hx).2.1
    have hy' := (Finset.mem_filter.1 hy).2.1
    have := hP.gap l hl x y hx' hy' hne
    simp only at hxy
    rw [hxy, sub_self, abs_zero] at this
    have := hP.sg_pos
    omega
  have e : refSum P (1 / nat) l 0 P.low =
      1 / 2 ^ P.maskBits * ∑ b ∈ T.image (fun lam => P.arg l lam), Real.exp (-(1 / nat * b)) := by
    unfold refSum
    rw [← sum_filter, sum_image hinj, mul_sum]
    refine sum_congr rfl fun lam _ => ?_
    push_cast; ring_nf
  rw [e]
  have hg := gap_sum (u := 1 / nat) (lo := P.low) (sg := P.gap) (by positivity)
    (by exact_mod_cast hP.sg_pos) (T.image fun lam => P.arg l lam)
    (fun b hb => by
      obtain ⟨lam, hlam, rfl⟩ := Finset.mem_image.1 hb
      have := (Finset.mem_filter.1 hlam).2.2
      simp only [sub_zero] at this
      exact_mod_cast this)
    (fun b hb c hc hbc => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hc
      have hxy : x ≠ y := fun h => hbc (by rw [h])
      have := hP.gap l hl x y (Finset.mem_filter.1 hx).2.1 (Finset.mem_filter.1 hy).2.1 hxy
      have h2 : ((P.gap : ℤ) : ℝ) ≤ ((|P.arg l x - P.arg l y| : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at h2
      exact h2)
  unfold K0
  have e2 : Real.exp (-(1 / nat * (P.low : ℝ))) / (1 - Real.exp (-(1 / nat * (P.gap : ℝ)))) =
      Real.exp (-((P.low : ℝ) / nat)) / (1 - Real.exp (-((P.gap : ℝ) / nat))) := by
    rw [one_div_mul_eq_div, one_div_mul_eq_div]
  rw [e2] at hg
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hg (by positivity)

lemma refSum_pos (P : TestPlan) (hP : P.OK) (nat : ℝ) (l : ℕ) (hl : l < P.modulus) :
    0 < refSum P (1 / nat) l 0 P.low := by
  obtain ⟨lam, hlam⟩ := hP.ne l hl
  have hr := (hP.range l hl lam hlam).1
  unfold refSum
  refine lt_of_lt_of_le ?_ (single_le_sum (f := fun lam => if P.accepts l lam = true ∧ (P.low : ℤ) ≤ P.arg l lam - 0
    then 1 / 2 ^ P.maskBits * Real.exp (-(1 / nat * ((P.arg l lam : ℝ) - ((0 : ℤ) : ℝ)))) else 0)
    (fun lam _ => by split <;> [positivity; exact le_rfl]) (mem_univ lam))
  simp only [sub_zero, hlam, hr, and_self, if_true]
  positivity

end VgwinP

open Mldsa.LawG.VG.VgwinP

section
variable {P : TestPlan} {q : ℤ → ℝ} {K : ℕ} {Z : Band K} {dS : Fin K → ℂ} {U : Use Y V Ξ P}
  {S : Source Ξ ι} {ρ nat eps bb Smax cap gb cb ρ0 η ρ1 zs zh res : ℝ} {C : ℕ → ℝ}

theorem vg_v_le (hN : GateNumV P q Z dS U S ρ nat eps bb Smax cap C) :
    ∀ j a, normSq ((U.acts P q S).v j a) ≤ bb ^ 2 * ρ ^ 2 := hN.v_le

lemma P0_lo (hN : GateNumV P q Z dS U S ρ nat eps bb Smax cap C) (hA : Arith P ρ nat bb Smax cap gb cb ρ0 η ρ1 zs zh res C)
    (l : Fin P.modulus) : (1 - C 14) / P.modulus ≤ U.P0 l := by
  rw [hN.P0_eq, bandDensity]
  have ht : (0 : ℝ) < P.modulus := by exact_mod_cast hN.plan.t_pos
  have := (abs_le.1 (hN.zstar l)).1
  exact div_le_div_of_nonneg_right (by linarith) ht.le

theorem vg_P0_pos (hN : GateNumV P q Z dS U S ρ nat eps bb Smax cap C)
    (hA : Arith P ρ nat bb Smax cap gb cb ρ0 η ρ1 zs zh res C) :
    ∀ j a l, 0 < (U.acts P q S).P0 j a l := fun j a l => by
  have ht : (0 : ℝ) < P.modulus := by exact_mod_cast hN.plan.t_pos
  have h14 := hA.small.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact lt_of_lt_of_le (div_pos (by linarith) ht) (P0_lo hN hA l)

theorem vg_P0_sum (hN : GateNumV P q Z dS U S ρ nat eps bb Smax cap C) :
    ∀ j a, ∑ l, (U.acts P q S).P0 j a l = 1 := fun j a => by
  have ht : (P.modulus : ℝ) ≠ 0 := by have := hN.plan.t_pos; positivity
  simp only [Use.acts, hN.P0_eq, bandDensity, ← sum_div, sum_add_distrib, hN.zstar_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, add_zero]
  exact div_self ht

lemma G0_pos (hN : GateNumV P q Z dS U S ρ nat eps bb Smax cap C)
    (hA : Arith P ρ nat bb Smax cap gb cb ρ0 η ρ1 zs zh res C) (l : ℕ) (hl : l < P.modulus) :
    0 < TestPlan.acceptedMass P q l := by
  obtain ⟨-, ⟨-, -, -, -, -, -, h7, h8a, h8b, -⟩⟩ := And.intro hA.pos hA.small
  exact lt_of_lt_of_le (mul_pos (mul_pos h7 (by linarith)) (refSum_pos P hN.plan nat l hl)) (hN.w0_lo l hl)

theorem vg_g_pos (hN : GateNumV P q Z dS U S ρ nat eps bb Smax cap C)
    (hA : Arith P ρ nat bb Smax cap gb cb ρ0 η ρ1 zs zh res C) :
    ∀ j a l, 0 < (U.acts P q S).g j a l := fun j a l => by
  simp only [Use.acts]
  exact div_pos (mul_pos (Real.exp_pos _) (G0_pos hN hA l l.isLt)) (vg_P0_pos hN hA j a l)

theorem vg_g_le (hN : GateNumV P q Z dS U S ρ nat eps bb Smax cap C)
    (hA : Arith P ρ nat bb Smax cap gb cb ρ0 η ρ1 zs zh res C) :
    ∀ j a l, (U.acts P q S).g j a l ≤ gb := fun j a l => by
  obtain ⟨-, -, hnat, -⟩ := hA.pos
  obtain ⟨-, -, -, hC2, -, -, hC7, -, -, hC9, -, -, -, -, hC14, hC14'⟩ := hA.small
  have ht : (0 : ℝ) < P.modulus := by exact_mod_cast hN.plan.t_pos
  have hP0 := P0_lo hN hA l
  have hP0pos := vg_P0_pos hN hA j a l
  simp only [Use.acts] at hP0pos ⊢
  have hG := hN.w0_hi l l.isLt
  have hE := refSum_le_K0 P hN.plan hnat l l.isLt
  have hK0 : 0 ≤ K0 P nat := by
    unfold K0
    have : Real.exp (-((P.gap : ℝ) / nat)) < 1 := by
      rw [Real.exp_lt_one_iff]; have := hN.plan.sg_pos; have : (0 : ℝ) < P.gap := by exact_mod_cast this
      have := div_pos this hnat; linarith
    exact div_nonneg (by positivity) (by linarith)
  have hr : Real.exp (-U.r j a) ≤ Real.exp (C 2) :=
    Real.exp_le_exp.2 (by linarith [(abs_le.1 (hN.r_le j a)).1])
  have hG0 : 0 ≤ TestPlan.acceptedMass P q l := (G0_pos hN hA l l.isLt).le
  have h1 : Real.exp (-U.r j a) * TestPlan.acceptedMass P q l ≤ Real.exp (C 2) * (C 7 * (1 + C 9) * K0 P nat) :=
    mul_le_mul hr (hG.trans (mul_le_mul_of_nonneg_left hE (by positivity))) hG0 (Real.exp_pos _).le
  rw [div_le_iff₀ hP0pos]
  have h2 : gb * ((1 - C 14) / P.modulus) ≤ gb * U.P0 l := by
    have hgb : 0 ≤ gb := by
      have := hA.gb_g
      have : 0 ≤ Real.exp (C 2) * C 7 * (1 + C 9) * K0 P nat * P.modulus := by positivity
      have h14 : 0 < 1 - C 14 := by linarith
      nlinarith
    exact mul_le_mul_of_nonneg_left hP0 hgb
  have h3 : Real.exp (C 2) * (C 7 * (1 + C 9) * K0 P nat) ≤ gb * ((1 - C 14) / P.modulus) := by
    rw [mul_div_assoc', le_div_iff₀ ht]
    have := hA.gb_g
    linarith [show Real.exp (C 2) * (C 7 * (1 + C 9) * K0 P nat) * P.modulus =
      Real.exp (C 2) * C 7 * (1 + C 9) * K0 P nat * P.modulus by ring]
  linarith

theorem vg_c_le (hN : GateNumV P q Z dS U S ρ nat eps bb Smax cap C)
    (hA : Arith P ρ nat bb Smax cap gb cb ρ0 η ρ1 zs zh res C) :
    ∀ j a l, (U.acts P q S).g j a l * Real.exp Smax ≤ cb := fun j a l =>
  (mul_le_mul_of_nonneg_right (vg_g_le hN hA j a l) (Real.exp_pos _).le).trans hA.cb

theorem vg_pa_nonneg (hN : GateNumV P q Z dS U S ρ nat eps bb Smax cap C)
    (hA : Arith P ρ nat bb Smax cap gb cb ρ0 η ρ1 zs zh res C) :
    ∀ j a l ξ, 0 ≤ (U.acts P q S).pa j a l ξ := fun j a l ξ =>
  accSum_nonneg P hN.q_nonneg (Pm_nonneg hN hA.small.2.1 j a ξ) _ _

theorem vg_pr_nonneg (hN : GateNumV P q Z dS U S ρ nat eps bb Smax cap C)
    (hA : Arith P ρ nat bb Smax cap gb cb ρ0 η ρ1 zs zh res C) :
    ∀ j a l ξ, 0 ≤ (U.acts P q S).pr j a l ξ := fun j a l ξ =>
  rejSum_nonneg P hN.q_nonneg (Pm_nonneg hN hA.small.2.1 j a ξ) _ _

theorem vg_total (hN : GateNumV P q Z dS U S ρ nat eps bb Smax cap C) :
    ∀ j a ξ, ∑ l, ((U.acts P q S).pa j a l ξ + (U.acts P q S).pr j a l ξ) = 1 := fun j a ξ => by
  simp only [Use.acts]
  set s := U.Sint j a (S.x ξ)
  have e : ∀ l : Fin P.modulus, TestPlan.acceptedSum P q (U.Pm j a ξ) l s + rejSum P q (U.Pm j a ξ) l s =
      ∑ lam, U.Pm j a ξ lam * q ((l : ℤ) + (-(P.maskOf lam : ℤ) - P.offset - s)) := fun l => by
    unfold TestPlan.acceptedSum rejSum
    rw [← sum_add_distrib]
    refine sum_congr rfl fun lam _ => ?_
    have hq : q (P.arg l lam - s) = q ((l : ℤ) + (-(P.maskOf lam : ℤ) - P.offset - s)) := by
      unfold TestPlan.arg
      rw [per_emod hN.q_per]; ring_nf
    split <;> simp [hq]
  simp only [e]
  rw [sum_comm]
  simp only [← mul_sum]
  have hs : ∀ lam, ∑ l : Fin P.modulus, q ((l : ℤ) + (-(P.maskOf lam : ℤ) - P.offset - s)) = 1 := fun lam => by
    rw [sum_fin_shift hN.q_per]; exact hN.q_sum
  simp only [hs, mul_one]
  exact hN.mask_sum j a ξ

end

end Mldsa.LawG.VG
