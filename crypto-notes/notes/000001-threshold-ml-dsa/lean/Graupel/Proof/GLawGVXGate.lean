import Graupel.Proof.GLawGVGGate
open Graupel.Rejection Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset Complex

namespace Mldsa.LawG.VG
open Graupel.Rejection.Abstract (Layout)
open Mldsa.LawG.VG.VglabelP

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V : Type} {Ξ : Type} [Fintype Ξ] {Y : Layout ι J}

structure GateNumV2 (P : TestPlan) (q : ℤ → ℝ) {K : ℕ} (Z : Band K) (dS : Fin K → ℂ) (U : Use Y V Ξ P)
    (S : Source Ξ ι) (ρ nat eps bb Smax cap : ℝ) (C : ℕ → ℝ) (D : ℝ) : Prop where
  plan : P.OK
  q_nonneg : ∀ a, 0 ≤ q a
  q_per : ∀ a, q (a + P.modulus) = q a
  q_sum : ∑ a : Fin P.modulus, q a = 1
  mask_sum : ∀ j a ξ, ∑ lam, U.Pm j a ξ lam = 1
  mask : ∀ j a ξ lam, |U.Pm j a ξ lam - 1 / 2 ^ P.maskBits| ≤ C 0 / 2 ^ P.maskBits
  stat : ∀ j a ξ, (U.Sint j a (S.x ξ) : ℝ) = Lstat ρ nat eps (U.r j a) (U.v j a) (S.x ξ)
  eps_le : |eps| ≤ C 1
  r_le : ∀ j a, |U.r j a| ≤ C 2
  v_le : ∀ j a, Abstract.normSq (U.v j a) ≤ bb ^ 2 * ρ ^ 2
  winA : ∀ l < P.modulus, ∀ s : ℤ, -C 5 ≤ s / nat → s / nat ≤ C 6 →
    |TestPlan.acceptedSum P q (TestPlan.uniformWeight P) l s - Real.exp (s / nat) * TestPlan.acceptedMass P q l| ≤
      (C 3 + C 4 * |s / nat|) * (Real.exp (s / nat) * TestPlan.acceptedMass P q l)
  w0_lo : ∀ l < P.modulus, C 7 * (1 - C 8) * refSum P (1 / nat) l 0 P.low ≤ TestPlan.acceptedMass P q l
  w0_hi : ∀ l < P.modulus, TestPlan.acceptedMass P q l ≤ C 7 * (1 + C 9) * refSum P (1 / nat) l 0 P.low
  w1 : ∀ l < P.modulus, ∀ s : ℤ, 0 ≤ s → s ≤ C 11 →
    C 7 * (1 - C 10) * refSum P (1 / nat) l s P.floor ≤ keptSum P q (TestPlan.uniformWeight P) l s P.floor
  wup : ∀ l < P.modulus, ∀ s : ℤ, 0 ≤ s → s ≤ C 11 →
    TestPlan.acceptedSum P q (TestPlan.uniformWeight P) l s ≤ C 7 * (1 + C 12) * Real.exp (s / nat) * refSum P (1 / nat) l 0 P.low
  zlow : ∀ y : ℤ, |P.modulus * (∑ lam, 1 / 2 ^ P.maskBits * q (y - P.maskOf lam - P.offset)) - 1 - Z.eval P.modulus (fun _ => 1) y|
    ≤ C 13
  zstar : ∀ l : Fin P.modulus, |Z.eval P.modulus dS l| ≤ C 14
  zstar_sum : ∑ l : Fin P.modulus, Z.eval P.modulus dS l = 0
  f_ne : ∀ k, ¬ (P.modulus : ℤ) ∣ Z.freq k
  zdec : ∀ (s2 : ℝ), 0 ≤ s2 → s2 ≤ (1 - ρ ^ 2) * nat ^ 2 * (1 + C 1) ^ 2 * bb ^ 2 / ρ ^ 2 →
    ∀ y : ℝ, |Z.eval P.modulus (fun k => dec P.modulus (Z.freq k) s2) y| ≤ D
  zres : ∀ (b2 r : ℝ), 0 ≤ b2 → b2 ≤ bb ^ 2 → |r| ≤ C 2 →
    (∑ l : Fin P.modulus, bandDensity P Z dS l * ((Z.eval P.modulus
      (fun k => Complex.exp (-(Complex.I * (2 * Real.pi * Z.freq k / P.modulus * ((nat * (-(b2 / 2) - r) : ℝ) : ℂ)))) *
        Real.exp (-((2 * Real.pi * Z.freq k / P.modulus) ^ 2 * (nat ^ 2 * (1 + eps) ^ 2 * b2) / 2))) l - Z.eval P.modulus dS l) /
      (1 + Z.eval P.modulus dS l)) ^ 2) ≤ C 16 ^ 2
  P0_eq : ∀ l, U.P0 l = bandDensity P Z dS l

section
variable {P : TestPlan} {q : ℤ → ℝ} {K : ℕ} {Z : Band K} {dS : Fin K → ℂ} {U : Use Y V Ξ P}
  {S : Source Ξ ι} {ρ nat eps bb Smax cap gb cb ρ0 η ρ1 zs zh res D : ℝ} {C : ℕ → ℝ}

def with15 (C : ℕ → ℝ) (B B' : ℝ) : ℕ → ℝ := fun k => if k = 15 then B else if k = 16 then B' else C k

noncomputable def Bsum (P : TestPlan) {K : ℕ} (Z : Band K) (ρ nat bb : ℝ) (C : ℕ → ℝ) : ℝ :=
  (∑ k, ‖Z.coeff k‖ * Real.exp ((2 * Real.pi * Z.freq k / P.modulus) ^ 2 *
    ((1 - ρ ^ 2) * nat ^ 2 * (1 + C 1) ^ 2 * bb ^ 2 / ρ ^ 2) / 2) + C 14) / (1 - C 14)

omit [DecidableEq ι] [Fintype J] [DecidableEq J] in
lemma GateNumV2.old (hN : GateNumV2 P q Z dS U S ρ nat eps bb Smax cap C D) (h0 : 0 ≤ C 14) (h14 : C 14 < 1) :
    GateNumV P q Z dS U S ρ nat eps bb Smax cap (with15 C (Bsum P Z ρ nat bb C) ((∑ k, ‖Z.coeff k‖ + C 14) / (1 - C 14))) where
  plan := hN.plan
  q_nonneg := hN.q_nonneg
  q_per := hN.q_per
  q_sum := hN.q_sum
  mask_sum := hN.mask_sum
  mask := hN.mask
  stat := hN.stat
  eps_le := hN.eps_le
  r_le := hN.r_le
  v_le := hN.v_le
  winA := hN.winA
  w0_lo := hN.w0_lo
  w0_hi := hN.w0_hi
  w1 := hN.w1
  wup := hN.wup
  zlow := hN.zlow
  zstar := hN.zstar
  zstar_sum := hN.zstar_sum
  f_ne := hN.f_ne
  zres := fun mu b2 hb _ _ => by
    show _ ≤ ((∑ k, ‖Z.coeff k‖ + C 14) / (1 - C 14)) ^ 2
    have htr : (0 : ℝ) < P.modulus := by exact_mod_cast hN.plan.t_pos
    have hs : ∑ l : Fin P.modulus, bandDensity P Z dS l = 1 := by
      simp only [bandDensity, ← sum_div, sum_add_distrib, hN.zstar_sum, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, add_zero]
      exact div_self htr.ne'
    refine le_trans (sum_le_sum (g := fun l => bandDensity P Z dS l * ((∑ k, ‖Z.coeff k‖ + C 14) / (1 - C 14)) ^ 2)
      fun l _ => ?_) (by rw [← sum_mul, hs, one_mul])
    have hz := hN.zstar l
    have hd : 1 - C 14 ≤ 1 + Z.eval P.modulus dS l := by linarith [(abs_le.1 hz).1]
    have hd0 : 0 < 1 - C 14 := by linarith
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by linarith) htr.le)
    rw [← sq_abs, abs_div, abs_of_pos (by linarith : 0 < 1 + Z.eval P.modulus dS l)]
    refine pow_le_pow_left₀ (by have : 0 < 1 + Z.eval P.modulus dS l := by linarith
                                positivity) ?_ 2
    refine div_le_div₀ (by positivity) ((abs_sub _ _).trans (add_le_add ?_ hz)) hd0 hd
    refine (abs_eval_le _ _ _ _).trans (sum_le_sum fun k _ => mul_le_of_le_one_right (norm_nonneg _) ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Complex.norm_exp]
    have e : (-(I * (2 * Real.pi * Z.freq k / P.modulus * mu))).re = 0 := by
      have : (-(I * (2 * Real.pi * Z.freq k / P.modulus * mu)) : ℂ) = ((-(2 * Real.pi * Z.freq k / P.modulus * mu) : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [this, Complex.re_ofReal_mul]; simp
    rw [e, Real.exp_zero, one_mul]
    exact Real.exp_le_one_iff.2 (by have := mul_nonneg (sq_nonneg (2 * Real.pi * Z.freq k / P.modulus)) hb
                                    linarith)
  P0_eq := hN.P0_eq
  zsup := fun s2 _ h2 => by
    show (∑ k, ‖Z.coeff k‖ * Real.exp ((2 * Real.pi * Z.freq k / P.modulus) ^ 2 * s2 / 2) + C 14) / (1 - C 14) ≤
      Bsum P Z ρ nat bb C
    have h2' : s2 ≤ (1 - ρ ^ 2) * nat ^ 2 * (1 + C 1) ^ 2 * bb ^ 2 / ρ ^ 2 := h2
    unfold Bsum
    have : 0 ≤ 1 - C 14 := by linarith
    gcongr

lemma Arith.old (hA : Arith P ρ nat bb Smax cap gb cb ρ0 η ρ1 zs zh res C) (B B' : ℝ) (hB : 0 ≤ B') :
    Arith P ρ nat bb Smax cap gb cb ρ0 η ρ1 B ((C 13 + C 0 * (1 + B + C 13)) / (1 - C 14)) B' (with15 C B B') where
  pos := hA.pos
  small := hA.small
  x1 := hA.x1
  x2 := hA.x2
  smL := hA.smL
  s_lo := hA.s_lo
  s_cap := hA.s_cap
  ρ0 := hA.ρ0
  η := hA.η
  ρ1_up := hA.ρ1_up
  ρ1_lo := hA.ρ1_lo
  gb_K := hA.gb_K
  gb_g := hA.gb_g
  cb := hA.cb
  res := ⟨hB, le_rfl⟩
  zs := le_rfl
  zh := le_rfl

theorem zt_le_of2 (hN : GateNumV2 P q Z dS U S ρ nat eps bb Smax cap C D) (hD : (D + C 14) / (1 - C 14) ≤ C 15)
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
  have hE := hN.zdec s2 s2_0 s2_le ((l : ℝ) - Lstat ρ nat eps (U.r j a) (U.v j a) y)
  unfold ztOf
  rw [← hs2, abs_div, abs_of_pos hd]
  refine le_trans ?_ (hD.trans hA.zs)
  rw [div_le_div_iff₀ hd (by linarith)]
  have hnum : |Z.eval P.modulus (fun k => dec P.modulus (Z.freq k) s2) ((l : ℝ) - Lstat ρ nat eps (U.r j a) (U.v j a) y) -
      Z.eval P.modulus dS l| ≤ D + C 14 :=
    (abs_sub _ _).trans (add_le_add hE hz)
  have hpos : 0 ≤ D + C 14 := le_trans (abs_nonneg _) hnum
  have h1 : 1 - C 14 ≤ 1 + Z.eval P.modulus dS l := by linarith [(abs_le.1 hz).1]
  nlinarith [mul_le_mul_of_nonneg_left h1 hpos, mul_le_mul_of_nonneg_right hnum (by linarith : (0 : ℝ) ≤ 1 - C 14)]

theorem zt_res_of2 (hN : GateNumV2 P q Z dS U S ρ nat eps bb Smax cap C D)
    (hA : Arith P ρ nat bb Smax cap gb cb ρ0 η ρ1 zs zh res C) :
    ∀ j a, ∑ l, (U.acts P q S).P0 j a l * (∫ y, ztOf P Z dS ρ nat eps U.v U.r j a l y ∂(gaussian ι)) ^ 2 ≤
      res ^ 2 := by
  intro j a
  obtain ⟨h0, h1, hnat, -, -, -⟩ := hA.pos
  have hsq : 0 ≤ Abstract.normSq (U.v j a) := by unfold Abstract.normSq; positivity
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hv : Abstract.normSq (U.v j a) / ρ ^ 2 ≤ bb ^ 2 := by
    rw [div_le_iff₀ hρ2]; exact hN.v_le j a
  have hr := hN.zres (Abstract.normSq (U.v j a) / ρ ^ 2) (U.r j a) (by positivity) hv (hN.r_le j a)
  refine le_trans (le_of_eq ?_) (hr.trans (pow_le_pow_left₀ hA.res.1 hA.res.2 2))
  refine sum_congr rfl fun l _ => ?_
  simp only [Use.acts, hN.P0_eq]
  rw [integral_ztOf h0, Lstat_zero,
    show nat * (-(Abstract.normSq (U.v j a) / (2 * ρ ^ 2)) - U.r j a) = nat * (-(Abstract.normSq (U.v j a) / ρ ^ 2 / 2) - U.r j a) by ring,
    show nat ^ 2 * (1 + eps) ^ 2 * Abstract.normSq (U.v j a) / ρ ^ 2 = nat ^ 2 * (1 + eps) ^ 2 * (Abstract.normSq (U.v j a) / ρ ^ 2) by ring]

theorem label_of2 (hN : GateNumV2 P q Z dS U S ρ nat eps bb Smax cap C D) (hD : (D + C 14) / (1 - C 14) ≤ C 15)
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
    have hb : (0 : ℝ) ≤ (1 - ρ ^ 2) * nat ^ 2 * (1 + C 1) ^ 2 * bb ^ 2 / ρ ^ 2 := by
      have : 0 ≤ 1 - ρ ^ 2 := by nlinarith
      positivity
    have h := hN.zdec 0 le_rfl hb (y : ℝ)
    have e : (fun k => dec P.modulus (Z.freq k) 0) = fun _ => (1 : ℂ) := by funext k; simp [dec]
    rw [e] at h
    have hD0 : 0 ≤ D := (abs_nonneg _).trans h
    rw [div_le_iff₀ (by linarith)] at hD
    have h15 : 0 ≤ C 15 := by
      by_contra hc
      push Not at hc
      nlinarith
    exact h.trans (by nlinarith)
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

theorem gateOfNum2 (hN : GateNumV2 P q Z dS U S ρ nat eps bb Smax cap C D)
    (hD : (D + C 14) / (1 - C 14) ≤ C 15) (hA : Arith P ρ nat bb Smax cap gb cb ρ0 η ρ1 zs zh res C) :
    FairWithin S ρ bb Smax cap gb cb ρ0 η ρ1 zs zh res (U.acts P q S)
      (fun j a l => ztOf P Z dS ρ nat eps U.v U.r j a l) :=
  have h0 := hA.small.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h1 := hA.small.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  { gateOfNum Y P q K Z dS U S ρ nat eps bb Smax cap gb cb ρ0 η ρ1 _ _ _ _ (hN.old h0 h1)
      (hA.old _ _ (div_nonneg (by positivity) (by linarith))) with
    zt_le := zt_le_of2 hN hD hA
    zt_res := zt_res_of2 hN hA
    label := label_of2 hN hD hA }

end

end Mldsa.LawG.VG
