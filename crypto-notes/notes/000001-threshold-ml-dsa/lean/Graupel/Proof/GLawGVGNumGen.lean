import Graupel.Proof.GLawGVGNumBase
import Graupel.Proof.GLawGVGSpec

open Finset

namespace Mldsa.LawG.VG
open Mldsa.LawG.VG.VgnumP

noncomputable def Cof (c : Fin 17 → ℚ) (x2 c7 : ℝ) : ℕ → ℝ := fun k =>
  if k = 6 then x2 else if k = 7 then c7 else if h : k < 17 then ((c ⟨k, h⟩ : ℚ) : ℝ) else 0

structure QOK (t lo Y8 sg : ℕ) (nat bb Smax gb cb ρ0 η ρ1 zs zh res : ℚ) (c : Fin 17 → ℚ)
    (nT nL nS : ℕ) : Prop where
  pos : 0 < nat ∧ 0 < bb ∧ 0 ≤ Smax ∧ Smax ≤ 84 / 5 * bb ∧ 0 < gb ∧ Smax ≤ 1 ∧
    84 / 5 * bb - Smax ≤ 1
  small : 0 ≤ c 0 ∧ c 0 < 1 ∧ 0 ≤ c 1 ∧ 0 ≤ c 2 ∧ 0 ≤ c 3 ∧ 0 ≤ c 4 ∧ 0 ≤ c 8 ∧ c 8 < 1 ∧
    0 ≤ c 9 ∧ 0 ≤ c 10 ∧ c 10 < 1 ∧ 0 ≤ c 12 ∧ 0 ≤ c 13 ∧ 0 ≤ c 14 ∧ c 14 < 1 ∧ 0 ≤ c 15
  e1 : c 1 * (84 / 5 * bb + bb ^ 2 / 2) + c 2 ≤ 1
  x1 : 84 / 5 * bb + c 1 * (84 / 5 * bb + bb ^ 2 / 2) + c 2 ≤ c 5
  smL : Smax + c 1 * (84 / 5 * bb + bb ^ 2 / 2) + c 2 ≤ ((lo : ℚ) - Y8 - sg) / nat
  slo : c 1 * (84 / 5 * bb + bb ^ 2 / 2) + c 2 ≤ Smax
  scap : nat * (84 / 5 * bb + c 1 * (84 / 5 * bb + bb ^ 2 / 2) + c 2) ≤ c 11
  ρ0 : c 3 + c 4 * (bb ^ 2 / 2 + c 2) + c 0 +
      (let e1 := c 1 * (84 / 5 * bb + bb ^ 2 / 2)
       let Xm := e1 * (1 + e1 + e1 ^ 2)
       let Ym := c 3 + c 4 * ((1 + c 1) * (84 / 5 * bb + bb ^ 2 / 2) + bb ^ 2 / 2 + c 2)
       Xm * Ym + Xm * c 0 + Ym * c 0 + Xm * Ym * c 0) ≤ ρ0
  η : c 1 * (1 + c 1 * (84 / 5 * bb + bb ^ 2 / 2) + (c 1 * (84 / 5 * bb + bb ^ 2 / 2)) ^ 2) + c 4 * (1 + c 1) ≤ η
  ρ1up : (1 + c 0) * (1 + c 12) * (1 + c 1 * (84 / 5 * bb + bb ^ 2 / 2) + (c 1 * (84 / 5 * bb + bb ^ 2 / 2)) ^ 2) / (1 - c 8) ≤ 1 + ρ1
  δ0 : 0 ≤ 1 - (1 - c 0) * (1 - c 10) * (1 - c 1 * (84 / 5 * bb + bb ^ 2 / 2)) / (1 + c 9)
  ρ1lo : (1 - (1 - c 0) * (1 - c 10) * (1 - c 1 * (84 / 5 * bb + bb ^ 2 / 2)) / (1 + c 9)) *
      eUB (84 / 5 * bb - Smax) nS ≤ ρ1
  nS_pos : 0 < nS
  LT : 1 < eLB ((t : ℚ) / nat) nT
  LL : 0 < eLB ((lo : ℚ) / nat) nL
  LS : 1 < eLB ((sg : ℚ) / nat) 5
  gbK : (1 + 1 / 2 ^ 15) / (nat * (1 - 1 / eLB ((t : ℚ) / nat) nT)) *
      (1 / 2 ^ 12 * (1 / eLB ((lo : ℚ) / nat) nL) / (1 - 1 / eLB ((sg : ℚ) / nat) 5)) *
      (1 + (c 1 * (84 / 5 * bb + bb ^ 2 / 2) + c 2) + (c 1 * (84 / 5 * bb + bb ^ 2 / 2) + c 2) ^ 2) * t ≤ gb * (1 - c 14)
  gbg : (1 + c 2 + c 2 ^ 2) * ((1 + 1 / 2 ^ 15) / (nat * (1 - 1 / eLB ((t : ℚ) / nat) nT))) * (1 + c 9) *
      (1 / 2 ^ 12 * (1 / eLB ((lo : ℚ) / nat) nL) / (1 - 1 / eLB ((sg : ℚ) / nat) 5)) * t ≤
      gb * (1 - c 14)
  c2le : c 2 ≤ 1 / 2
  cb : gb * eUB Smax nS ≤ cb
  zs : c 15 ≤ zs
  zh : (c 13 + c 0 * (1 + c 15 + c 13)) / (1 - c 14) ≤ zh
  res : 0 ≤ c 16 ∧ c 16 ≤ res

set_option maxHeartbeats 1000000 in
theorem arith_of (P : Graupel.Rejection.TestPlan) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {nat bb Smax gb cb ρ0 η ρ1 zs zh res : ℚ}
    {c : Fin 17 → ℚ} {c7 : ℝ} {nT nL nS : ℕ} (hmb : P.maskBits = 12)
    (hq : QOK P.modulus P.low P.floor P.gap nat bb Smax gb cb ρ0 η ρ1 zs zh res c nT nL nS) (hc7 : 0 < c7)
    (hC7 : c7 ≤ (1 + 1 / 2 ^ 15) / ((nat : ℝ) * (1 - Real.exp (-((P.modulus : ℝ) / nat))))) :
    Arith P ρ nat bb Smax (84 / 5 * (bb : ℝ)) gb cb ρ0 η ρ1 zs zh res
      (Cof c (((P.low : ℝ) - P.floor - P.gap) / nat) c7) := by
  have c0 : Cof c (((P.low : ℝ) - P.floor - P.gap) / nat) c7 0 = ((c 0 : ℚ) : ℝ) := by
    simp only [Cof]; norm_num <;> rfl
  have c1 : Cof c (((P.low : ℝ) - P.floor - P.gap) / nat) c7 1 = ((c 1 : ℚ) : ℝ) := by
    simp only [Cof]; norm_num <;> rfl
  have c2 : Cof c (((P.low : ℝ) - P.floor - P.gap) / nat) c7 2 = ((c 2 : ℚ) : ℝ) := by
    simp only [Cof]; norm_num <;> rfl
  have c3 : Cof c (((P.low : ℝ) - P.floor - P.gap) / nat) c7 3 = ((c 3 : ℚ) : ℝ) := by
    simp only [Cof]; norm_num <;> rfl
  have c4 : Cof c (((P.low : ℝ) - P.floor - P.gap) / nat) c7 4 = ((c 4 : ℚ) : ℝ) := by
    simp only [Cof]; norm_num <;> rfl
  have c5 : Cof c (((P.low : ℝ) - P.floor - P.gap) / nat) c7 5 = ((c 5 : ℚ) : ℝ) := by
    simp only [Cof]; norm_num <;> rfl
  have c8 : Cof c (((P.low : ℝ) - P.floor - P.gap) / nat) c7 8 = ((c 8 : ℚ) : ℝ) := by
    simp only [Cof]; norm_num <;> rfl
  have c9 : Cof c (((P.low : ℝ) - P.floor - P.gap) / nat) c7 9 = ((c 9 : ℚ) : ℝ) := by
    simp only [Cof]; norm_num <;> rfl
  have c10 : Cof c (((P.low : ℝ) - P.floor - P.gap) / nat) c7 10 = ((c 10 : ℚ) : ℝ) := by
    simp only [Cof]; norm_num <;> rfl
  have c11 : Cof c (((P.low : ℝ) - P.floor - P.gap) / nat) c7 11 = ((c 11 : ℚ) : ℝ) := by
    simp only [Cof]; norm_num <;> rfl
  have c12 : Cof c (((P.low : ℝ) - P.floor - P.gap) / nat) c7 12 = ((c 12 : ℚ) : ℝ) := by
    simp only [Cof]; norm_num <;> rfl
  have c13 : Cof c (((P.low : ℝ) - P.floor - P.gap) / nat) c7 13 = ((c 13 : ℚ) : ℝ) := by
    simp only [Cof]; norm_num <;> rfl
  have c14 : Cof c (((P.low : ℝ) - P.floor - P.gap) / nat) c7 14 = ((c 14 : ℚ) : ℝ) := by
    simp only [Cof]; norm_num <;> rfl
  have c15 : Cof c (((P.low : ℝ) - P.floor - P.gap) / nat) c7 15 = ((c 15 : ℚ) : ℝ) := by
    simp only [Cof]; norm_num <;> rfl
  have c16 : Cof c (((P.low : ℝ) - P.floor - P.gap) / nat) c7 16 = ((c 16 : ℚ) : ℝ) := by
    simp only [Cof]; norm_num <;> rfl
  have c6 : Cof c (((P.low : ℝ) - P.floor - P.gap) / nat) c7 6 = ((P.low : ℝ) - P.floor - P.gap) / nat := by
    simp [Cof]
  have c7e : Cof c (((P.low : ℝ) - P.floor - P.gap) / nat) c7 7 = c7 := by simp [Cof]
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hq.pos
  obtain ⟨s0, s0', s1, s2, s3, s4, s8, s8', s9, s10, s10', s12, s13, s14, s14', s15⟩ := hq.small
  have R : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ b := fun h => by exact_mod_cast h
  have R0 : ∀ {a : ℚ}, 0 ≤ a → (0 : ℝ) ≤ a := fun h => by exact_mod_cast h
  set e : ℝ := (c 1 : ℝ) * (84 / 5 * (bb : ℝ) + (bb : ℝ) ^ 2 / 2) with he
  have he0 : 0 ≤ e := by
    have : (0 : ℝ) ≤ c 1 := by exact_mod_cast s1
    have : (0 : ℝ) < bb := by exact_mod_cast p2
    positivity
  have he1 : e + c 2 ≤ 1 := by have := R hq.e1; push_cast at this; linarith
  have hc2 : (0 : ℝ) ≤ c 2 := by exact_mod_cast s2
  have hexp : Real.exp e ≤ 1 + e + e ^ 2 := exp_le_sq he0 (by linarith)
  have hnat : (0 : ℝ) < nat := by exact_mod_cast p1
  have hLT := hq.LT
  have hLL := hq.LL
  have hLS := hq.LS
  have eT : Real.exp (-((P.modulus : ℝ) / nat)) ≤ 1 / ((eLB ((P.modulus : ℚ) / nat) nT : ℚ) : ℝ) := by
    have := exp_neg_le_inv (y := (P.modulus : ℚ) / nat) (by positivity) (n := nT) (by linarith)
    push_cast at this ⊢; exact this
  have eL : Real.exp (-((P.low : ℝ) / nat)) ≤ 1 / ((eLB ((P.low : ℚ) / nat) nL : ℚ) : ℝ) := by
    have := exp_neg_le_inv (y := (P.low : ℚ) / nat) (by positivity) (n := nL) hLL
    push_cast at this ⊢; exact this
  have eS : Real.exp (-((P.gap : ℝ) / nat)) ≤ 1 / ((eLB ((P.gap : ℚ) / nat) 5 : ℚ) : ℝ) := by
    have := exp_neg_le_inv (y := (P.gap : ℚ) / nat) (by positivity) (n := 5) (by linarith)
    push_cast at this ⊢; exact this
  set LT : ℝ := ((eLB ((P.modulus : ℚ) / nat) nT : ℚ) : ℝ)
  set LL : ℝ := ((eLB ((P.low : ℚ) / nat) nL : ℚ) : ℝ)
  set LS : ℝ := ((eLB ((P.gap : ℚ) / nat) 5 : ℚ) : ℝ)
  have hLT' : 1 < LT := by simp only [LT]; exact_mod_cast hLT
  have hLL' : 0 < LL := by simp only [LL]; exact_mod_cast hLL
  have hLS' : 1 < LS := by simp only [LS]; exact_mod_cast hLS
  have B7 : c7 ≤ (1 + 1 / 2 ^ 15) / ((nat : ℝ) * (1 - 1 / LT)) := by
    refine hC7.trans (div_le_div_of_nonneg_left (by positivity) ?_ ?_)
    · have : 1 / LT < 1 := by rw [div_lt_one (by linarith)]; exact hLT'
      exact mul_pos hnat (by linarith)
    · exact mul_le_mul_of_nonneg_left (by linarith) hnat.le
  have BK : K0 P nat ≤ 1 / 2 ^ 12 * (1 / LL) / (1 - 1 / LS) := by
    unfold K0
    rw [hmb]
    have h1 : 0 < 1 - 1 / LS := by
      have : 1 / LS < 1 := by rw [div_lt_one (by linarith)]; exact hLS'
      linarith
    have h2 : 1 - 1 / LS ≤ 1 - Real.exp (-((P.gap : ℝ) / nat)) := by linarith
    calc 1 / 2 ^ 12 * Real.exp (-((P.low : ℝ) / nat)) / (1 - Real.exp (-((P.gap : ℝ) / nat)))
        ≤ 1 / 2 ^ 12 * (1 / LL) / (1 - Real.exp (-((P.gap : ℝ) / nat))) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left eL (by positivity)) (by linarith)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) h1 h2
  have K0pos : 0 ≤ K0 P nat := by
    unfold K0
    have : Real.exp (-((P.gap : ℝ) / nat)) < 1 := by
      rw [← Real.exp_zero]
      refine Real.exp_lt_exp.2 ?_
      have : (0 : ℝ) < P.gap := by
        have := (eLB ((P.gap : ℚ) / nat) 5)
        rcases Nat.eq_zero_or_pos P.gap with h | h
        · exfalso
          rw [h] at hLS
          norm_num [eLB] at hLS
        · exact_mod_cast h
      have := div_pos this hnat
      linarith
    have := Real.exp_pos (-((P.low : ℝ) / nat))
    have : 0 < 1 - Real.exp (-((P.gap : ℝ) / nat)) := by linarith
    positivity
  refine ⟨⟨hρ0, hρ1, hnat, by exact_mod_cast p2, by exact_mod_cast p3, by
      have := R p4; push_cast at this; exact this⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [c0, c1, c2, c3, c4, c7e, c8, c9, c10, c12, c13, c14]
    exact ⟨R0 s0, by exact_mod_cast s0', R0 s1, R0 s2, R0 s3, R0 s4, hc7, R0 s8, by exact_mod_cast s8',
      R0 s9, R0 s10, by exact_mod_cast s10', R0 s12, R0 s13, R0 s14, by exact_mod_cast s14'⟩
  · rw [c1, c2, c5]; have := R hq.x1; push_cast at this; exact this
  · rw [c1, c2, c6]; have := R hq.smL; push_cast at this; exact this
  · rw [c1, c2]; have := R hq.smL; push_cast at this; exact this
  · rw [c1, c2]; have := R hq.slo; push_cast at this; exact this
  · rw [c1, c2, c11]; have := R hq.scap; push_cast at this; exact this
  · rw [c0, c1, c2, c3, c4]
    have h := R hq.ρ0
    push_cast at h
    dsimp only
    set Y := (c 3 : ℝ) + c 4 * ((1 + c 1) * (84 / 5 * bb + bb ^ 2 / 2) + bb ^ 2 / 2 + c 2)
    have hY : 0 ≤ Y := by
      have : (0 : ℝ) ≤ c 3 := R0 s3
      have : (0 : ℝ) ≤ c 4 := R0 s4
      have : (0 : ℝ) ≤ c 1 := R0 s1
      have : (0 : ℝ) < bb := by exact_mod_cast p2
      positivity
    have hc0 : (0 : ℝ) ≤ c 0 := R0 s0
    rw [← he] at h
    have hX := mul_le_mul_of_nonneg_left hexp he0
    have hW : 0 ≤ Y + c 0 + Y * c 0 := by positivity
    have hm := mul_le_mul_of_nonneg_right hX hW
    have e1 : e * Real.exp e * Y + e * Real.exp e * c 0 + Y * c 0 + e * Real.exp e * Y * c 0 =
        e * Real.exp e * (Y + c 0 + Y * c 0) + Y * c 0 := by ring
    have e2 : e * (1 + e + e ^ 2) * Y + e * (1 + e + e ^ 2) * c 0 + Y * c 0 +
        e * (1 + e + e ^ 2) * Y * c 0 = e * (1 + e + e ^ 2) * (Y + c 0 + Y * c 0) + Y * c 0 := by ring
    rw [e1]; rw [e2] at h
    linarith
  · rw [c1, c4]
    have h := R hq.η; push_cast at h; rw [← he] at h
    have : (c 1 : ℝ) * Real.exp e ≤ c 1 * (1 + e + e ^ 2) := mul_le_mul_of_nonneg_left hexp (R0 s1)
    linarith
  · rw [c0, c1, c8, c12]
    have h := R hq.ρ1up; push_cast at h; rw [← he] at h
    refine le_trans ?_ h
    have h8' : (c 8 : ℝ) < 1 := by exact_mod_cast s8'
    have h8 : (0 : ℝ) < 1 - c 8 := by linarith
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp ?_) h8.le
    have : (0 : ℝ) ≤ c 0 := R0 s0
    have : (0 : ℝ) ≤ c 12 := R0 s12
    positivity
  · rw [c0, c1, c9, c10]
    have h := R hq.ρ1lo; push_cast at h; rw [← he] at h
    have hd := R hq.δ0; push_cast at hd; rw [← he] at hd
    have hE := exp_le_eUB (x := 84 / 5 * bb - Smax) (by linarith) p7 hq.nS_pos
    push_cast at hE
    have hn := one_sub_le_exp_neg e
    have hA : 0 ≤ (1 - (c 0 : ℝ)) * (1 - c 10) / (1 + c 9) := by
      have : (c 0 : ℝ) < 1 := by exact_mod_cast s0'
      have : (c 10 : ℝ) < 1 := by exact_mod_cast s10'
      have : (0 : ℝ) ≤ c 9 := R0 s9
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have hδ : 1 - (1 - (c 0 : ℝ)) * (1 - c 10) * Real.exp (-e) / (1 + c 9) ≤
        1 - (1 - (c 0 : ℝ)) * (1 - c 10) * (1 - e) / (1 + c 9) := by
      have := mul_le_mul_of_nonneg_left hn hA
      have e1 : (1 - (c 0 : ℝ)) * (1 - c 10) * Real.exp (-e) / (1 + c 9) =
          (1 - (c 0 : ℝ)) * (1 - c 10) / (1 + c 9) * Real.exp (-e) := by ring
      have e2 : (1 - (c 0 : ℝ)) * (1 - c 10) * (1 - e) / (1 + c 9) =
          (1 - (c 0 : ℝ)) * (1 - c 10) / (1 + c 9) * (1 - e) := by ring
      rw [e1, e2]; linarith
    have hE0 := Real.exp_pos (84 / 5 * (bb : ℝ) - Smax)
    calc _ ≤ (1 - (1 - (c 0 : ℝ)) * (1 - c 10) * (1 - e) / (1 + c 9)) *
          Real.exp (84 / 5 * (bb : ℝ) - Smax) := mul_le_mul_of_nonneg_right hδ hE0.le
      _ ≤ _ := (mul_le_mul_of_nonneg_left hE hd).trans h
  · rw [c1, c2, c7e, c14]
    have h := R hq.gbK; push_cast at h
    have hEx : Real.exp (e + c 2) ≤ 1 + (e + c 2) + (e + c 2) ^ 2 :=
      exp_le_sq (by linarith) he1
    have ht : (0 : ℝ) ≤ P.modulus := Nat.cast_nonneg _
    have b1 : c7 * K0 P nat ≤ (1 + 1 / 2 ^ 15) / ((nat : ℝ) * (1 - 1 / LT)) *
        (1 / 2 ^ 12 * (1 / LL) / (1 - 1 / LS)) := mul_le_mul B7 BK K0pos (le_trans hc7.le B7)
    have b2 := mul_le_mul b1 hEx (Real.exp_pos _).le (le_trans (by positivity) b1)
    have b3 := mul_le_mul_of_nonneg_right b2 ht
    refine b3.trans (le_of_eq_of_le ?_ h)
    simp only [LT, LL, LS, he] <;> push_cast <;> ring
  · rw [c2, c7e, c9, c14]
    have h := R hq.gbg; push_cast at h
    have hEx : Real.exp (c 2) ≤ 1 + c 2 + (c 2 : ℝ) ^ 2 :=
      exp_le_sq hc2 (by have := R hq.c2le; push_cast at this; linarith)
    have ht : (0 : ℝ) ≤ P.modulus := Nat.cast_nonneg _
    have h9 : (0 : ℝ) ≤ 1 + c 9 := by have : (0 : ℝ) ≤ c 9 := R0 s9; linarith
    have b1 := mul_le_mul hEx B7 hc7.le (by positivity)
    have b2 := mul_le_mul_of_nonneg_right b1 h9
    have b3 := mul_le_mul b2 BK K0pos (le_trans (by positivity) b2)
    have b4 := mul_le_mul_of_nonneg_right b3 ht
    refine b4.trans (le_of_eq_of_le ?_ h)
    simp only [LT, LL, LS] <;> push_cast <;> ring
  · have h := R hq.cb; push_cast at h
    have hE := exp_le_eUB (x := Smax) p3 p6 hq.nS_pos
    have : (0 : ℝ) < gb := by exact_mod_cast p5
    exact (mul_le_mul_of_nonneg_left hE this.le).trans h
  · rw [c15]; exact R hq.zs
  · rw [c0, c13, c14, c15]; have := R hq.zh; push_cast at this; exact this
  · rw [c16]; exact ⟨R0 hq.res.1, R hq.res.2⟩

end Mldsa.LawG.VG
