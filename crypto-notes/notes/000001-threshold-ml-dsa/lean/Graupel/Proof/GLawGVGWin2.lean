import Graupel.Proof.GLawGVGWin1
open Graupel.Rejection Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Mldsa.LawG.VG
open Graupel.Rejection.Abstract (Layout)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V : Type} {Ξ : Type} [Fintype Ξ] {Y : Layout ι J}

namespace VgwinP

lemma win_alg {pa A0 B T X Ya C0 : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B) (hX : 0 ≤ X) (hY : 0 ≤ Ya)
    (hC : 0 ≤ C0) (h1 : |pa - A0| ≤ C0 * A0) (h2 : |A0 - B| ≤ Ya * B) (h3 : B ≤ T * (1 + X))
    (h4 : |B - T| ≤ T * X) : |pa - T| ≤ ((1 + C0) * (1 + Ya) * (1 + X) - 1) * T := by
  have a1 : A0 ≤ (1 + Ya) * B := by linarith [(abs_le.1 h2).2]
  have a2 : A0 ≤ (1 + Ya) * (1 + X) * T := by nlinarith
  have b1 : Ya * B ≤ Ya * (1 + X) * T := by nlinarith
  have e : ((1 + C0) * (1 + Ya) * (1 + X) - 1) * T =
      C0 * ((1 + Ya) * (1 + X) * T) + Ya * (1 + X) * T + T * X := by ring
  rw [e]
  have := mul_le_mul_of_nonneg_left a2 hC
  calc |pa - T| ≤ |pa - A0| + |A0 - B| + |B - T| := by
        have := abs_sub_le pa A0 T; have := abs_sub_le A0 B T; linarith
    _ ≤ _ := by linarith

lemma abs_exp_sub_one {y : ℝ} : |Real.exp y - 1| ≤ |y| * Real.exp |y| := by
  have h1 : Real.exp y ≤ Real.exp |y| := Real.exp_le_exp.2 (le_abs_self y)
  have h2 : Real.exp (-|y|) ≤ Real.exp y := Real.exp_le_exp.2 (neg_abs_le y)
  have h3 : 1 - |y| ≤ Real.exp (-|y|) := by linarith [Real.add_one_le_exp (-|y|)]
  have h4 : Real.exp |y| * Real.exp (-|y|) = 1 := by rw [← Real.exp_add]; simp
  have h5 : 0 ≤ |y| := abs_nonneg y
  have h6 := Real.exp_pos |y|
  have h7 : 1 ≤ Real.exp |y| := Real.one_le_exp h5
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h7 h5]
  · nlinarith [mul_le_mul_of_nonneg_right h3 h6.le]

end VgwinP

open Mldsa.LawG.VG.VgwinP

section
variable {P : TestPlan} {q : ℤ → ℝ} {K : ℕ} {Z : Band K} {dS : Fin K → ℂ} {U : Use Y V Ξ P}
  {S : Source Ξ ι} {ρ nat eps bb Smax cap gb cb ρ0 η ρ1 zs zh res : ℝ} {C : ℕ → ℝ}

lemma stat_facts (hN : GateNumV P q Z dS U S ρ nat eps bb Smax cap C)
    (hA : Arith P ρ nat bb Smax cap gb cb ρ0 η ρ1 zs zh res C) (j : J) (a : V) (ξ : Ξ)
    (hS : |logRatio (ρ ^ 2) (U.v j a) (S.x ξ)| ≤ cap) :
    let Sv := logRatio (ρ ^ 2) (U.v j a) (S.x ξ)
    let S' := -(S.x ξ ⬝ᵥ U.v j a) / ρ ^ 2
    ((U.Sint j a (S.x ξ) : ℝ) / nat = Sv + eps * S' - U.r j a) ∧ |S'| ≤ cap + bb ^ 2 / 2 ∧
      |Sv| ≤ |S'| + bb ^ 2 / 2 ∧ |eps * S'| ≤ C 1 * |S'| ∧
      C 1 * |S'| ≤ C 1 * (cap + bb ^ 2 / 2) ∧ |U.r j a| ≤ C 2 := by
  intro Sv S'
  obtain ⟨hρ, hρ1, hnat, hbb, -, -⟩ := hA.pos
  obtain ⟨-, -, hC1, hC2, -⟩ := hA.small
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hst := hN.stat j a ξ
  have hv : 0 ≤ normSq (U.v j a) / (2 * ρ ^ 2) :=
    div_nonneg (by unfold normSq; exact sum_nonneg fun a _ => sq_nonneg _) (by positivity)
  have hv2 : normSq (U.v j a) / (2 * ρ ^ 2) ≤ bb ^ 2 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := hN.v_le j a; nlinarith
  have hSS : Sv = S' - normSq (U.v j a) / (2 * ρ ^ 2) := by
    simp only [Sv, S', logRatio]
    try ring
  refine ⟨?_, ?_, ?_, ?_, ?_, hN.r_le j a⟩
  · rw [hst, Lstat, mul_div_cancel_left₀ _ hnat.ne']
  · rw [abs_le] at hS ⊢; constructor <;> linarith
  · rw [hSS, abs_le]; constructor <;> [linarith [neg_abs_le S']; linarith [le_abs_self S']]
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_right hN.eps_le (abs_nonneg _)
  · refine mul_le_mul_of_nonneg_left ?_ hC1
    rw [abs_le] at hS ⊢; constructor <;> linarith

lemma T_eq (hN : GateNumV P q Z dS U S ρ nat eps bb Smax cap C)
    (hA : Arith P ρ nat bb Smax cap gb cb ρ0 η ρ1 zs zh res C) (j : J) (a : V) (l : Fin P.modulus) (Sv : ℝ) :
    (U.acts P q S).P0 j a l * ((U.acts P q S).g j a l * Real.exp Sv) =
      Real.exp (-U.r j a) * TestPlan.acceptedMass P q l * Real.exp Sv := by
  have h := vg_P0_pos hN hA j a l
  simp only [Use.acts] at h ⊢
  field_simp

end

namespace VgwinP

lemma window_real {pa A0 G0 Sv S' r epsS sr C0 C1 C2 C3 C4 ρ0 η bb cap : ℝ}
    (hsr : sr = Sv + epsS - r) (hX : |epsS| ≤ C1 * |S'|) (hS'c : |S'| ≤ cap + bb ^ 2 / 2)
    (hSv : |Sv| ≤ |S'| + bb ^ 2 / 2) (hr : |r| ≤ C2) (hm : |pa - A0| ≤ C0 * A0)
    (hwin : |A0 - Real.exp sr * G0| ≤ (C3 + C4 * |sr|) * (Real.exp sr * G0)) (hG0 : 0 ≤ G0)
    (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) (hC4 : 0 ≤ C4)
    (hρ0 : C3 + C4 * (bb ^ 2 / 2 + C2) + C0 +
      (C1 * (cap + bb ^ 2 / 2) * Real.exp (C1 * (cap + bb ^ 2 / 2)) *
          (C3 + C4 * ((1 + C1) * (cap + bb ^ 2 / 2) + bb ^ 2 / 2 + C2)) +
        C1 * (cap + bb ^ 2 / 2) * Real.exp (C1 * (cap + bb ^ 2 / 2)) * C0 +
        (C3 + C4 * ((1 + C1) * (cap + bb ^ 2 / 2) + bb ^ 2 / 2 + C2)) * C0 +
        C1 * (cap + bb ^ 2 / 2) * Real.exp (C1 * (cap + bb ^ 2 / 2)) *
          (C3 + C4 * ((1 + C1) * (cap + bb ^ 2 / 2) + bb ^ 2 / 2 + C2)) * C0) ≤ ρ0)
    (hη : C1 * Real.exp (C1 * (cap + bb ^ 2 / 2)) + C4 * (1 + C1) ≤ η) :
    |pa - Real.exp (-r) * G0 * Real.exp Sv| ≤ (ρ0 + η * |S'|) * (Real.exp (-r) * G0 * Real.exp Sv) := by
  set e1 := C1 * (cap + bb ^ 2 / 2)
  set T := Real.exp (-r) * G0 * Real.exp Sv
  have hT : 0 ≤ T := by positivity
  have hXc : |epsS| ≤ e1 := hX.trans (mul_le_mul_of_nonneg_left hS'c hC1)
  have hB : Real.exp sr * G0 = T * Real.exp epsS := by
    rw [hsr, show Sv + epsS - r = Sv + epsS + -r by ring, Real.exp_add, Real.exp_add]; ring
  set X' := C1 * |S'| * Real.exp e1
  have he : |epsS| * Real.exp |epsS| ≤ X' :=
    mul_le_mul hX (Real.exp_le_exp.2 hXc) (Real.exp_pos _).le (by positivity)
  have hE := abs_exp_sub_one (y := epsS)
  have h3 : Real.exp sr * G0 ≤ T * (1 + X') := by
    rw [hB]; exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 hE).2]) hT
  have h4 : |Real.exp sr * G0 - T| ≤ T * X' := by
    rw [hB, show T * Real.exp epsS - T = T * (Real.exp epsS - 1) by ring, abs_mul, abs_of_nonneg hT]
    exact mul_le_mul_of_nonneg_left (hE.trans he) hT
  have hX'0 : 0 ≤ X' := by positivity
  have halg := win_alg hT (by positivity) hX'0 (by positivity : 0 ≤ C3 + C4 * |sr|) hC0 hm hwin h3 h4
  refine halg.trans (mul_le_mul_of_nonneg_right ?_ hT)
  have hsr_le : |sr| ≤ (1 + C1) * |S'| + bb ^ 2 / 2 + C2 := by
    have a1 := abs_le.1 hSv; have a2 := abs_le.1 hX; have a3 := abs_le.1 hr
    rw [hsr, abs_le]; constructor <;> linarith
  set Ya := C3 + C4 * |sr|
  have hYa : Ya ≤ C3 + C4 * ((1 + C1) * |S'| + bb ^ 2 / 2 + C2) := by
    have := mul_le_mul_of_nonneg_left hsr_le hC4; linarith
  set Xm := e1 * Real.exp e1
  set Ym := C3 + C4 * ((1 + C1) * (cap + bb ^ 2 / 2) + bb ^ 2 / 2 + C2)
  have hYm : Ya ≤ Ym := by
    refine hYa.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hS'c (by linarith : (0 : ℝ) ≤ 1 + C1)
    have h2 : C4 * ((1 + C1) * |S'| + bb ^ 2 / 2 + C2) ≤
        C4 * ((1 + C1) * (cap + bb ^ 2 / 2) + bb ^ 2 / 2 + C2) :=
      mul_le_mul_of_nonneg_left (by linarith) hC4
    show _ ≤ C3 + C4 * ((1 + C1) * (cap + bb ^ 2 / 2) + bb ^ 2 / 2 + C2)
    linarith
  have hXm : X' ≤ Xm :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS'c hC1) (Real.exp_pos _).le
  have hYa0 : 0 ≤ Ya := by positivity
  have c1 : C0 * Ya ≤ C0 * Ym := mul_le_mul_of_nonneg_left hYm hC0
  have c2 : C0 * X' ≤ C0 * Xm := mul_le_mul_of_nonneg_left hXm hC0
  have c3 : Ya * X' ≤ Ym * Xm := mul_le_mul hYm hXm hX'0 (hYa0.trans hYm)
  have c4 : C0 * (Ya * X') ≤ C0 * (Ym * Xm) := mul_le_mul_of_nonneg_left c3 hC0
  have hηS : (C1 * Real.exp e1 + C4 * (1 + C1)) * |S'| ≤ η * |S'| :=
    mul_le_mul_of_nonneg_right hη (abs_nonneg _)
  have e : (1 + C0) * (1 + Ya) * (1 + X') - 1 =
      C0 + Ya + X' + C0 * Ya + C0 * X' + Ya * X' + C0 * (Ya * X') := by ring
  rw [e]
  have eX : X' = C1 * Real.exp e1 * |S'| := by ring
  have eρ : Xm * Ym + Xm * C0 + Ym * C0 + Xm * Ym * C0 = C0 * Ym + C0 * Xm + Ym * Xm + C0 * (Ym * Xm) := by
    ring
  have hρ0' : C3 + C4 * (bb ^ 2 / 2 + C2) + C0 + (Xm * Ym + Xm * C0 + Ym * C0 + Xm * Ym * C0) ≤ ρ0 := hρ0
  rw [eρ] at hρ0'
  have eY : C3 + C4 * ((1 + C1) * |S'| + bb ^ 2 / 2 + C2) =
      C3 + C4 * (bb ^ 2 / 2 + C2) + C4 * (1 + C1) * |S'| := by ring
  rw [eY] at hYa
  have eη : (C1 * Real.exp e1 + C4 * (1 + C1)) * |S'| = C1 * Real.exp e1 * |S'| + C4 * (1 + C1) * |S'| := by
    ring
  rw [eη] at hηS
  linarith

end VgwinP

section
variable {P : TestPlan} {q : ℤ → ℝ} {K : ℕ} {Z : Band K} {dS : Fin K → ℂ} {U : Use Y V Ξ P}
  {S : Source Ξ ι} {ρ nat eps bb Smax cap gb cb ρ0 η ρ1 zs zh res : ℝ} {C : ℕ → ℝ}

theorem vg_window (hN : GateNumV P q Z dS U S ρ nat eps bb Smax cap C)
    (hA : Arith P ρ nat bb Smax cap gb cb ρ0 η ρ1 zs zh res C) :
    ∀ j a l ξ, |(U.acts P q S).theta ρ j a (S.x ξ)| ≤ cap → (U.acts P q S).theta ρ j a (S.x ξ) ≤ Smax →
    |(U.acts P q S).pa j a l ξ - (U.acts P q S).P0 j a l * ((U.acts P q S).g j a l *
        Real.exp ((U.acts P q S).theta ρ j a (S.x ξ)))| ≤
      (ρ0 + η * |(U.acts P q S).theta' ρ j a (S.x ξ)|) * ((U.acts P q S).P0 j a l *
        ((U.acts P q S).g j a l * Real.exp ((U.acts P q S).theta ρ j a (S.x ξ)))) := by
  intro j a l ξ hS hSm
  have hS0 : |logRatio (ρ ^ 2) (U.v j a) (S.x ξ)| ≤ cap := hS
  have hSm0 : logRatio (ρ ^ 2) (U.v j a) (S.x ξ) ≤ Smax := hSm
  show |TestPlan.acceptedSum P q (U.Pm j a ξ) l (U.Sint j a (S.x ξ)) - (U.acts P q S).P0 j a l *
      ((U.acts P q S).g j a l * Real.exp (logRatio (ρ ^ 2) (U.v j a) (S.x ξ)))| ≤
    (ρ0 + η * |-(S.x ξ ⬝ᵥ U.v j a) / ρ ^ 2|) * ((U.acts P q S).P0 j a l *
      ((U.acts P q S).g j a l * Real.exp (logRatio (ρ ^ 2) (U.v j a) (S.x ξ))))
  rw [T_eq hN hA]
  obtain ⟨hsr, hS'c, hSv, hX, -, hr⟩ := stat_facts hN hA j a ξ hS0
  obtain ⟨hC0, -, hC1, hC2, hC3, hC4, -⟩ := hA.small
  have hXc := hX.trans (mul_le_mul_of_nonneg_left hS'c hC1)
  have hrr := abs_le.1 hr
  have hXX := abs_le.1 hXc
  have hSS := abs_le.1 hS0
  have h1 : -C 5 ≤ (U.Sint j a (S.x ξ) : ℝ) / nat := by rw [hsr]; have := hA.x1; linarith
  have h2 : (U.Sint j a (S.x ξ) : ℝ) / nat ≤ C 6 := by rw [hsr]; have := hA.x2; linarith
  have hρ0 := hA.ρ0
  dsimp only at hρ0
  exact window_real hsr hX hS'c hSv hr (accSum_rel P hN.q_nonneg (mask_rel hN j a ξ) l _)
    (hN.winA l l.isLt _ h1 h2) (G0_pos hN hA l l.isLt).le hC0 hC1 hC2 hC3 hC4 hρ0 hA.η

theorem vg_above_le (hN : GateNumV P q Z dS U S ρ nat eps bb Smax cap C)
    (hA : Arith P ρ nat bb Smax cap gb cb ρ0 η ρ1 zs zh res C) :
    ∀ j a l ξ, |(U.acts P q S).theta ρ j a (S.x ξ)| ≤ cap → Smax < (U.acts P q S).theta ρ j a (S.x ξ) →
    (U.acts P q S).pa j a l ξ ≤ (U.acts P q S).P0 j a l * ((U.acts P q S).g j a l *
        Real.exp ((U.acts P q S).theta ρ j a (S.x ξ)) * (1 + ρ1)) := by
  intro j a l ξ hS hSm
  have hS0 : |logRatio (ρ ^ 2) (U.v j a) (S.x ξ)| ≤ cap := hS
  have hSm0 : Smax < logRatio (ρ ^ 2) (U.v j a) (S.x ξ) := hSm
  show TestPlan.acceptedSum P q (U.Pm j a ξ) l (U.Sint j a (S.x ξ)) ≤ (U.acts P q S).P0 j a l *
      ((U.acts P q S).g j a l * Real.exp (logRatio (ρ ^ 2) (U.v j a) (S.x ξ)) * (1 + ρ1))
  rw [show (U.acts P q S).P0 j a l * ((U.acts P q S).g j a l * Real.exp (logRatio (ρ ^ 2) (U.v j a) (S.x ξ)) *
      (1 + ρ1)) = (U.acts P q S).P0 j a l * ((U.acts P q S).g j a l *
      Real.exp (logRatio (ρ ^ 2) (U.v j a) (S.x ξ))) * (1 + ρ1) by ring, T_eq hN hA]
  obtain ⟨hsr, hS'c, hSv, hX, hXc, hr⟩ := stat_facts hN hA j a ξ hS0
  obtain ⟨hC0, hC0', hC1, hC2, hC3, hC4, hC7, hC8, hC8', hC9, hC10, hC10', hC12, -⟩ := hA.small
  obtain ⟨hρ, -, hnat, hbb, hSmax, -⟩ := hA.pos
  have hrr := abs_le.1 hr
  have hXX := abs_le.1 (hX.trans hXc)
  have hSS := abs_le.1 hS0
  set Sv := logRatio (ρ ^ 2) (U.v j a) (S.x ξ)
  set S' := -(S.x ξ ⬝ᵥ U.v j a) / ρ ^ 2
  set s := U.Sint j a (S.x ξ)
  have hsn : (s : ℝ) = nat * ((s : ℝ) / nat) := by field_simp
  have hs0 : 0 ≤ s := by
    have h0 : 0 ≤ (s : ℝ) / nat := by rw [hsr]; have := hA.s_lo; linarith
    have : (0 : ℝ) ≤ s := by rw [hsn]; positivity
    exact_mod_cast this
  have hs1 : (s : ℝ) ≤ C 11 := by
    have hsr1 : (s : ℝ) / nat ≤ cap + C 1 * (cap + bb ^ 2 / 2) + C 2 := by rw [hsr]; linarith
    rw [hsn]
    exact (mul_le_mul_of_nonneg_left hsr1 hnat.le).trans hA.s_cap
  have hw := hN.wup l l.isLt s hs0 hs1
  have hw0 := hN.w0_lo l l.isLt
  have hm := accSum_rel P hN.q_nonneg (mask_rel hN j a ξ) l s
  have hG0 := (G0_pos hN hA l l.isLt).le
  set E := refSum P (1 / nat) l 0 P.low
  have hE0 : 0 ≤ E := (refSum_pos P hN.plan nat l l.isLt).le
  set sr := (s : ℝ) / nat
  set G := TestPlan.acceptedMass P q l
  set A0 := TestPlan.acceptedSum P q (TestPlan.uniformWeight P) l s
  have hpa : TestPlan.acceptedSum P q (U.Pm j a ξ) l s ≤ (1 + C 0) * A0 := by linarith [(abs_le.1 hm).2]
  have hCE : C 7 * E ≤ G / (1 - C 8) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have hA0 : A0 ≤ (1 + C 12) * Real.exp sr * (G / (1 - C 8)) := by
    refine hw.trans ?_
    rw [show C 7 * (1 + C 12) * Real.exp sr * E = (1 + C 12) * Real.exp sr * (C 7 * E) by ring]
    exact mul_le_mul_of_nonneg_left hCE (by positivity)
  have hB : Real.exp sr = Real.exp (-U.r j a) * Real.exp Sv * Real.exp (eps * S') := by
    rw [hsr, show Sv + eps * S' - U.r j a = Sv + eps * S' + -U.r j a by ring, Real.exp_add, Real.exp_add]
    ring
  have hee : Real.exp (eps * S') ≤ Real.exp (C 1 * (cap + bb ^ 2 / 2)) :=
    Real.exp_le_exp.2 (by linarith)
  set T := Real.exp (-U.r j a) * G * Real.exp Sv
  have hT : 0 ≤ T := by positivity
  have k1 : (1 + C 0) * A0 ≤ (1 + C 0) * (1 + C 12) / (1 - C 8) * (T * Real.exp (eps * S')) := by
    have := mul_le_mul_of_nonneg_left hA0 (by linarith : (0 : ℝ) ≤ 1 + C 0)
    refine this.trans (le_of_eq ?_)
    rw [hB]; field_simp; ring
  have k2 : (1 + C 0) * (1 + C 12) / (1 - C 8) * (T * Real.exp (eps * S')) ≤
      (1 + C 0) * (1 + C 12) / (1 - C 8) * (T * Real.exp (C 1 * (cap + bb ^ 2 / 2))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hee hT) (div_nonneg (by positivity) (by linarith))
  have k3 : (1 + C 0) * (1 + C 12) / (1 - C 8) * (T * Real.exp (C 1 * (cap + bb ^ 2 / 2))) =
      (1 + C 0) * (1 + C 12) * Real.exp (C 1 * (cap + bb ^ 2 / 2)) / (1 - C 8) * T := by ring
  have k4 := mul_le_mul_of_nonneg_right hA.ρ1_up hT
  linarith

theorem vg_zt_meas {K : ℕ} (P : TestPlan) (Z : Band K) (dS : Fin K → ℂ) (ρ nat eps : ℝ) (v : J → V → ι → ℝ)
    (r : J → V → ℝ) : ∀ j a l, Measurable (ztOf P Z dS ρ nat eps v r j a l) := by
  intro j a l
  have : Continuous (ztOf P Z dS ρ nat eps v r j a l) := by
    unfold ztOf Band.eval Lstat logRatio dotProduct
    fun_prop
  exact this.measurable

theorem vg_zt_dep {K : ℕ} (P : TestPlan) (Z : Band K) (dS : Fin K → ℂ) (ρ nat eps : ℝ) (U : Use Y V Ξ P) :
    ∀ j a l, Reads (Y.I j) (ztOf P Z dS ρ nat eps U.v U.r j a l) := by
  intro j a l y y' h
  have hd : y ⬝ᵥ U.v j a = y' ⬝ᵥ U.v j a := by
    unfold dotProduct
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ Y.I j
    · rw [h i hi]
    · rw [U.supp j a i hi, mul_zero, mul_zero]
  unfold ztOf Lstat logRatio
  rw [hd]

end

end Mldsa.LawG.VG
