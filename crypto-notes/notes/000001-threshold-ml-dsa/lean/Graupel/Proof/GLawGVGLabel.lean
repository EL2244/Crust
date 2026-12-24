import Graupel.Proof.GLawGVGLabel2
import Graupel.Proof.GLawGVGWinBase
open Graupel.Rejection Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset Complex

namespace Mldsa.LawG.VG
open Graupel.Rejection.Abstract (Layout)
open Mldsa.LawG.VG.VglabelP

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V : Type} {Ξ : Type} [Fintype Ξ] {Y : Layout ι J}

namespace VglabelP

lemma cont_eval {K : ℕ} (t : ℕ) (Z : Band K) (dmp : Fin K → ℂ) :
    Continuous fun y : ℝ => Z.eval t dmp y := by
  unfold Band.eval
  fun_prop

lemma cont_Lstat (ρ nat eps r : ℝ) (v : ι → ℝ) : Continuous (Lstat ρ nat eps r v) := by
  unfold Lstat logRatio dotProduct Abstract.normSq
  fun_prop

lemma integrable_eval_comp {K : ℕ} (t : ℕ) (Z : Band K) (dmp : Fin K → ℂ) (g : (ι → ℝ) → ℝ)
    (hg : Continuous g) : Integrable (fun y => Z.eval t dmp (g y)) (gaussian ι) :=
  Integrable.mono' (integrable_const (∑ k, ‖Z.coeff k‖ * ‖dmp k‖))
    ((cont_eval t Z dmp).comp hg).aestronglyMeasurable
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact abs_eval_le t Z dmp (g y))

end VglabelP

section
variable {P : TestPlan} {q : ℤ → ℝ} {K : ℕ} {Z : Band K} {dS : Fin K → ℂ} {U : Use Y V Ξ P}
  {S : Source Ξ ι} {ρ nat eps bb Smax cap gb cb ρ0 η ρ1 zs zh res : ℝ} {C : ℕ → ℝ}

omit [DecidableEq J] in
lemma sm_ztOf (hρ : 0 < ρ) (hρ1 : ρ < 1) (j : J) (a : V) (l : Fin P.modulus) (x : ι → ℝ)
    (hz : 1 + Z.eval P.modulus dS l ≠ 0) :
    smooth ρ (ztOf P Z dS ρ nat eps U.v U.r j a l) x =
          (Z.eval P.modulus (fun _ => 1) ((l : ℝ) - Lstat ρ nat eps (U.r j a) (U.v j a) x) - Z.eval P.modulus dS l) /
            (1 + Z.eval P.modulus dS l) := by
  have h := sm_eval_dec P.modulus Z nat eps (U.r j a) (U.v j a) (l : ℝ) x (ρ := ρ) (by nlinarith)
  unfold smooth at h ⊢
  unfold ztOf
  rw [integral_div, integral_sub _ (integrable_const _), integral_const, h]
  · simp
  · exact integrable_eval_comp _ _ _ _ (continuous_const.sub ((cont_Lstat _ _ _ _ _).comp
      (by fun_prop)))

omit [DecidableEq J] in
lemma integral_ztOf (hρ : 0 < ρ) (j : J) (a : V) (l : Fin P.modulus) :
    ∫ y, ztOf P Z dS ρ nat eps U.v U.r j a l y ∂(gaussian ι) =
      (Z.eval P.modulus (fun k => cexp (-(I * (2 * Real.pi * Z.freq k / P.modulus *
          (Lstat ρ nat eps (U.r j a) (U.v j a) 0 : ℂ)))) *
        (Real.exp (-((2 * Real.pi * Z.freq k / P.modulus) ^ 2 *
          (nat ^ 2 * (1 + eps) ^ 2 * Abstract.normSq (U.v j a) / ρ ^ 2) / 2)) : ℂ)) l - Z.eval P.modulus dS l) /
        (1 + Z.eval P.modulus dS l) := by
  unfold ztOf
  rw [integral_div, integral_sub _ (integrable_const _), integral_const,
    integral_eval_dec P.modulus Z nat eps (U.r j a) (U.v j a) (l : ℝ) hρ.ne']
  · simp
  · exact integrable_eval_comp _ _ _ _ (continuous_const.sub (cont_Lstat _ _ _ _ _))

lemma sum_c_le (hN : GateNumV P q Z dS U S ρ nat eps bb Smax cap C)
    (hA : Arith P ρ nat bb Smax cap gb cb ρ0 η ρ1 zs zh res C) : ∑ k, ‖Z.coeff k‖ ≤ C 15 := by
  obtain ⟨h0, h1, -, -, -, -⟩ := hA.pos
  have hC14 := hA.small.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hC14' := hA.small.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hb : (0 : ℝ) ≤ (1 - ρ ^ 2) * nat ^ 2 * (1 + C 1) ^ 2 * bb ^ 2 / ρ ^ 2 := by
    have : 0 ≤ 1 - ρ ^ 2 := by nlinarith
    positivity
  have h := hN.zsup 0 le_rfl hb
  simp only [mul_zero, zero_div, Real.exp_zero, mul_one] at h
  rw [div_le_iff₀ (by linarith)] at h
  have hs : 0 ≤ ∑ k, ‖Z.coeff k‖ := sum_nonneg fun k _ => norm_nonneg _
  nlinarith

theorem zt_le_of (hN : GateNumV P q Z dS U S ρ nat eps bb Smax cap C)
    (hA : Arith P ρ nat bb Smax cap gb cb ρ0 η ρ1 zs zh res C) :
    ∀ j a l y, |ztOf P Z dS ρ nat eps U.v U.r j a l y| ≤ zs := by
  intro j a l y
  obtain ⟨h0, h1, hnat, -, -, -⟩ := hA.pos
  have hC1 := hA.small.2.2.1
  have hC14 := hA.small.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hC14' := hA.small.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hz := hN.zstar l
  have hd : 0 < 1 + Z.eval P.modulus dS l := by linarith [(abs_le.1 hz).1]
  set s2 := (1 - ρ ^ 2) * nat ^ 2 * (1 + eps) ^ 2 * Abstract.normSq (U.v j a) / ρ ^ 4 with hs2
  have hsq : 0 ≤ Abstract.normSq (U.v j a) := by unfold Abstract.normSq; positivity
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have h1ρ : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  have s2_0 : 0 ≤ s2 := by rw [hs2]; positivity
  have s2_le : s2 ≤ (1 - ρ ^ 2) * nat ^ 2 * (1 + C 1) ^ 2 * bb ^ 2 / ρ ^ 2 := by
    rw [hs2]
    have he : (1 + eps) ^ 2 ≤ (1 + C 1) ^ 2 := by
      have := hN.eps_le
      rw [← sq_abs (1 + eps)]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans (by rw [abs_one]; linarith)) 2
    have hv : Abstract.normSq (U.v j a) / ρ ^ 4 ≤ bb ^ 2 / ρ ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) hρ2]
      have := hN.v_le j a
      nlinarith
    calc (1 - ρ ^ 2) * nat ^ 2 * (1 + eps) ^ 2 * Abstract.normSq (U.v j a) / ρ ^ 4
        = (1 - ρ ^ 2) * nat ^ 2 * (1 + eps) ^ 2 * (Abstract.normSq (U.v j a) / ρ ^ 4) := by ring
      _ ≤ (1 - ρ ^ 2) * nat ^ 2 * (1 + C 1) ^ 2 * (bb ^ 2 / ρ ^ 2) := by gcongr
      _ = _ := by ring
  have hzs := hN.zsup s2 s2_0 s2_le
  have hE := abs_eval_le P.modulus Z (fun k => dec P.modulus (Z.freq k) s2)
    ((l : ℝ) - Lstat ρ nat eps (U.r j a) (U.v j a) y)
  have hdn : ∀ k, ‖dec P.modulus (Z.freq k) s2‖ = Real.exp ((2 * Real.pi * Z.freq k / P.modulus) ^ 2 * s2 / 2) := by
    intro k; unfold dec; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  simp only [hdn] at hE
  unfold ztOf
  rw [← hs2, abs_div, abs_of_pos hd]
  refine le_trans ?_ (hzs.trans hA.zs)
  rw [div_le_div_iff₀ hd (by linarith)]
  have hnum : |Z.eval P.modulus (fun k => dec P.modulus (Z.freq k) s2) ((l : ℝ) - Lstat ρ nat eps (U.r j a) (U.v j a) y) -
      Z.eval P.modulus dS l| ≤ ∑ k, ‖Z.coeff k‖ * Real.exp ((2 * Real.pi * Z.freq k / P.modulus) ^ 2 * s2 / 2) + C 14 :=
    (abs_sub _ _).trans (add_le_add hE hz)
  have hpos : 0 ≤ ∑ k, ‖Z.coeff k‖ * Real.exp ((2 * Real.pi * Z.freq k / P.modulus) ^ 2 * s2 / 2) + C 14 :=
    le_trans (abs_nonneg _) hnum
  have h1 : 1 - C 14 ≤ 1 + Z.eval P.modulus dS l := by linarith [(abs_le.1 hz).1]
  nlinarith [mul_le_mul_of_nonneg_left h1 hpos, mul_le_mul_of_nonneg_right hnum (by linarith : (0 : ℝ) ≤ 1 - C 14)]

theorem zt_sum_of (hN : GateNumV P q Z dS U S ρ nat eps bb Smax cap C)
    (hA : Arith P ρ nat bb Smax cap gb cb ρ0 η ρ1 zs zh res C) :
    ∀ j a y, ∑ l, (U.acts P q S).P0 j a l * ztOf P Z dS ρ nat eps U.v U.r j a l y = 0 := by
  intro j a y
  have ht := hN.plan.t_pos
  have hC14' := hA.small.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsum : ∀ l : Fin P.modulus, (U.acts P q S).P0 j a l * ztOf P Z dS ρ nat eps U.v U.r j a l y =
      (Z.eval P.modulus (fun k => dec P.modulus (Z.freq k) ((1 - ρ ^ 2) * nat ^ 2 * (1 + eps) ^ 2 * Abstract.normSq (U.v j a) / ρ ^ 4))
        (((l : ℕ) : ℝ) - Lstat ρ nat eps (U.r j a) (U.v j a) y) - Z.eval P.modulus dS l) / P.modulus := by
    intro l
    have hz := hN.zstar l
    have hd : 1 + Z.eval P.modulus dS l ≠ 0 := by linarith [(abs_le.1 hz).1]
    simp only [Use.acts, hN.P0_eq, bandDensity, ztOf]
    have ht' : (P.modulus : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
    field_simp
  simp only [hsum, ← sum_div, sum_sub_distrib]
  rw [sum_eval_shift P.modulus ht Z _ hN.f_ne, hN.zstar_sum, sub_self, zero_div]

theorem zt_res_of (hN : GateNumV P q Z dS U S ρ nat eps bb Smax cap C)
    (hA : Arith P ρ nat bb Smax cap gb cb ρ0 η ρ1 zs zh res C) :
    ∀ j a, ∑ l, (U.acts P q S).P0 j a l * (∫ y, ztOf P Z dS ρ nat eps U.v U.r j a l y ∂(gaussian ι)) ^ 2 ≤
      res ^ 2 := by
  intro j a
  obtain ⟨h0, h1, hnat, -, -, -⟩ := hA.pos
  have hC1 := hA.small.2.2.1
  have hC2 := hA.small.2.2.2.1
  have hsq : 0 ≤ Abstract.normSq (U.v j a) := by unfold Abstract.normSq; positivity
  have hρ2 : 0 < ρ ^ 2 := by positivity
  set mu := Lstat ρ nat eps (U.r j a) (U.v j a) 0 with hmu
  set b2 := nat ^ 2 * (1 + eps) ^ 2 * Abstract.normSq (U.v j a) / ρ ^ 2 with hb2
  have b2_0 : 0 ≤ b2 := by rw [hb2]; positivity
  have hv : Abstract.normSq (U.v j a) / ρ ^ 2 ≤ bb ^ 2 := by
    rw [div_le_iff₀ hρ2]; exact hN.v_le j a
  have he : (1 + eps) ^ 2 ≤ (1 + C 1) ^ 2 := by
    have := hN.eps_le
    rw [← sq_abs (1 + eps)]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans (by rw [abs_one]; linarith)) 2
  have b2_le : b2 ≤ nat ^ 2 * (1 + C 1) ^ 2 * bb ^ 2 := by
    rw [hb2, show nat ^ 2 * (1 + eps) ^ 2 * Abstract.normSq (U.v j a) / ρ ^ 2 =
      nat ^ 2 * (1 + eps) ^ 2 * (Abstract.normSq (U.v j a) / ρ ^ 2) by ring]
    have : 0 ≤ Abstract.normSq (U.v j a) / ρ ^ 2 := by positivity
    gcongr
  have mu_le : |mu| ≤ nat * ((1 + C 1) * bb ^ 2 / 2 + C 2) := by
    rw [hmu, Lstat_zero, abs_mul, abs_of_pos hnat]
    refine mul_le_mul_of_nonneg_left ?_ hnat.le
    have hr := hN.r_le j a
    have h2 : Abstract.normSq (U.v j a) / (2 * ρ ^ 2) ≤ (1 + C 1) * bb ^ 2 / 2 := by
      rw [show Abstract.normSq (U.v j a) / (2 * ρ ^ 2) = (Abstract.normSq (U.v j a) / ρ ^ 2) / 2 by ring]
      have : bb ^ 2 ≤ (1 + C 1) * bb ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (by linarith)
      linarith
    have h3 : 0 ≤ Abstract.normSq (U.v j a) / (2 * ρ ^ 2) := by positivity
    rw [abs_le] at hr ⊢
    constructor <;> linarith
  have hr := hN.zres mu b2 b2_0 b2_le mu_le
  refine le_trans (le_of_eq ?_) (hr.trans (pow_le_pow_left₀ hA.res.1 hA.res.2 2))
  refine sum_congr rfl fun l _ => ?_
  simp only [Use.acts, hN.P0_eq]
  rw [integral_ztOf h0]

theorem label_of (hN : GateNumV P q Z dS U S ρ nat eps bb Smax cap C)
    (hA : Arith P ρ nat bb Smax cap gb cb ρ0 η ρ1 zs zh res C) :
    ∀ j a l ξ, |(U.acts P q S).theta ρ j a (S.x ξ)| ≤ cap →
      |(U.acts P q S).pa j a l ξ + (U.acts P q S).pr j a l ξ -
        (U.acts P q S).P0 j a l * (1 + smooth ρ (ztOf P Z dS ρ nat eps U.v U.r j a l) (S.x ξ))| ≤
        zh * (U.acts P q S).P0 j a l := by
  intro j a l ξ _
  obtain ⟨h0, h1, hnat, -, -, -⟩ := hA.pos
  have hC0 := hA.small.1
  have hC13 := hA.small.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hC14 := hA.small.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hC14' := hA.small.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have ht := hN.plan.t_pos
  have htr : (0 : ℝ) < P.modulus := by exact_mod_cast ht
  have hz := hN.zstar l
  have hd : 0 < 1 + Z.eval P.modulus dS l := by linarith [(abs_le.1 hz).1]
  set s := U.Sint j a (S.x ξ) with hs
  set y : ℤ := ((l : ℕ) : ℤ) - s with hy
  set ψ := ∑ lam, 1 / 2 ^ P.maskBits * q (y - P.maskOf lam - P.offset) with hψ
  have hq0 := hN.q_nonneg
  have hψ0 : 0 ≤ ψ := sum_nonneg fun lam _ => mul_nonneg (by positivity) (hq0 _)
  have hpapr : (U.acts P q S).pa j a l ξ + (U.acts P q S).pr j a l ξ =
      ∑ lam, U.Pm j a ξ lam * q (y - P.maskOf lam - P.offset) := by
    simp only [Use.acts, TestPlan.acceptedSum, rejSum, ← sum_add_distrib]
    refine sum_congr rfl fun lam _ => ?_
    have e : q (P.arg (l : ℕ) lam - s) = q (y - P.maskOf lam - P.offset) := by
      unfold TestPlan.arg
      rw [VgwinP.per_emod hN.q_per]
      congr 1
      rw [hy]; ring
    split <;> · rw [show U.Sint j a (S.x ξ) = s from rfl, e]; ring
  have hmask : |∑ lam, U.Pm j a ξ lam * q (y - P.maskOf lam - P.offset) - ψ| ≤ C 0 * ψ := by
    rw [hψ, ← sum_sub_distrib, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun lam _ => ?_)
    rw [← sub_mul, abs_mul, abs_of_nonneg (hq0 _)]
    have := hN.mask j a ξ lam
    rw [show C 0 * (1 / 2 ^ P.maskBits * q (y - P.maskOf lam - P.offset)) = (C 0 / 2 ^ P.maskBits) * q (y - P.maskOf lam - P.offset) by ring]
    exact mul_le_mul_of_nonneg_right this (hq0 _)
  have hzl := hN.zlow y
  set E1 := Z.eval P.modulus (fun _ => 1) (y : ℝ) with hE1
  have hE1b : |E1| ≤ C 15 := by
    have := abs_eval_le P.modulus Z (fun _ => 1) (y : ℝ)
    simp only [norm_one, mul_one] at this
    exact this.trans (sum_c_le hN hA)
  have hstat := hN.stat j a ξ
  have hsm := sm_ztOf (U := U) (nat := nat) (eps := eps) (Z := Z) (dS := dS) h0 h1 j a l (S.x ξ) hd.ne'
  have harg : ((l : ℕ) : ℝ) - Lstat ρ nat eps (U.r j a) (U.v j a) (S.x ξ) = (y : ℝ) := by
    rw [← hstat, hy]; push_cast; ring
  have hP0 : (U.acts P q S).P0 j a l = (1 + Z.eval P.modulus dS l) / P.modulus := by
    simp only [Use.acts, hN.P0_eq, bandDensity]
  have hmain : (U.acts P q S).P0 j a l * (1 + smooth ρ (ztOf P Z dS ρ nat eps U.v U.r j a l) (S.x ξ)) =
      (1 + E1) / P.modulus := by
    rw [hP0, hsm]
    rw [harg, ← hE1]
    field_simp
    ring
  rw [hpapr, hmain, hP0]
  have hψt : |ψ - (1 + E1) / P.modulus| ≤ C 13 / P.modulus := by
    rw [show ψ - (1 + E1) / P.modulus = (P.modulus * ψ - 1 - E1) / P.modulus by field_simp; ring, abs_div, abs_of_pos htr]
    exact div_le_div_of_nonneg_right hzl htr.le
  have hψle : ψ ≤ (1 + C 15 + C 13) / P.modulus := by
    rw [le_div_iff₀ htr]
    have := (abs_le.1 hzl).2
    have := (abs_le.1 hE1b).2
    nlinarith
  have hzh : (C 13 + C 0 * (1 + C 15 + C 13)) ≤ zh * (1 - C 14) := by
    have := hA.zh
    rwa [div_le_iff₀ (by linarith)] at this
  have hfin : |∑ lam, U.Pm j a ξ lam * q (y - P.maskOf lam - P.offset) - (1 + E1) / P.modulus| ≤
      (C 13 + C 0 * (1 + C 15 + C 13)) / P.modulus := by
    have t1 := (abs_sub_le _ ψ _).trans (add_le_add hmask hψt)
    have t2 : C 0 * ψ ≤ C 0 * ((1 + C 15 + C 13) / P.modulus) := mul_le_mul_of_nonneg_left hψle hC0
    calc _ ≤ C 0 * ψ + C 13 / P.modulus := t1
      _ ≤ C 0 * ((1 + C 15 + C 13) / P.modulus) + C 13 / P.modulus := by linarith
      _ = _ := by ring
  refine hfin.trans ?_
  rw [div_le_iff₀ htr, show zh * ((1 + Z.eval P.modulus dS l) / P.modulus) * P.modulus = zh * (1 + Z.eval P.modulus dS l) by
    field_simp]
  have hzh0 : 0 ≤ zh := by
    have : 0 ≤ C 13 + C 0 * (1 + C 15 + C 13) := by
      have := (abs_nonneg _).trans hE1b
      positivity
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left (show 1 - C 14 ≤ 1 + Z.eval P.modulus dS l by linarith [(abs_le.1 hz).1]) hzh0]

end

end Mldsa.LawG.VG
