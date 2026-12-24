import Model.Lighter.AsB2
/-! The norm of the difference of the densities on the good set of the first level. -/
set_option linter.unusedSectionVars false
namespace Lighter.As
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej Rej.Asm Classical
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub Rej.EA
set_option exponentiation.threshold 500

theorem u_pt {u L a0 ar a0' ar' d g g0 gr gr' gd x e c S Q : ℝ} (h1 : ab (u - (1 + (a0 + ar))) ≤ x + e + g * c) (h2 : ab (L - (1 + (a0' + ar'))) ≤ e)
    (hd : d = a0 - a0') (hgd : ab d ≤ gd) (hr : ab ar ≤ gr) (hr' : ab ar' ≤ gr') (hg : g ≤ g0 + gr) (hc : 0 ≤ c) (hS : gr ≤ S) (hQ : gr' ≤ Q) :
    ab (u - L) ≤ x + 2 * e + (c * g0 + (gd + ((1 + c) * S + Q))) := by
  have p1 := le_ab (u - (1 + (a0 + ar)))
  have p2 := le_ab (L - (1 + (a0' + ar')))
  have p3 := le_ab d
  have p4 := le_ab ar
  have p5 := le_ab ar'
  have m := mul_le_left hc (show g ≤ g0 + S by grind)
  apply ab_le <;> grind
theorem u_num {x o o0 X e e1 fj sj s32 r1 r2 κ : ℝ} (he : 0 < e) (he' : e ≤ 1) (he1 : e1 = 1073741824 * e) (ho : 0 ≤ o ∧ o ≤ o0 ∧ o0 ≤ 1) (hX : 0 ≤ X ∧ X ≤ 1)
    (hf : 0 ≤ fj ∧ fj ≤ 1) (hs : 0 ≤ sj ∧ sj ≤ s32 ∧ s32 ≤ 1) (h1 : 0 ≤ r1 ∧ r1 ≤ 1) (h2 : 0 ≤ r2 ∧ r2 ≤ 1) (hκ : 0 ≤ κ ∧ κ ≤ 1) :
    x + 2 * e + ((o + X + e) * (fj + 4 * e + (sj + 4 * e)) + (sj + 4 * e + ((1 + (o + X + e)) * (r1 + e + ((1 + κ) * (r2 + e) + κ * (fj + e + (s32 + e))))
      + (r1 + e + ((1 + κ) * (r2 + e) + κ * (fj + e))))))
      ≤ x + sj + (fj + sj) * (o + X) + (2 + X + o0) * (r1 + r2 + κ * (fj + s32 + r2)) + e1 := by
  have e0' := Std.le_of_lt he
  have k1 := mul_le_right e0' hκ.2
  have k2 := mul_nonneg' hκ.1 (show 0 ≤ s32 by grind)
  have k3 := Noise.mul_le_mul4 hκ.1 hκ.2 (show 0 ≤ fj + s32 + r2 by grind) (show fj + s32 + r2 ≤ 3 by grind)
  have k4 := mul_nonneg' hκ.1 (show 0 ≤ fj + s32 + r2 by grind)
  have a1 : r1 + e + ((1 + κ) * (r2 + e) + κ * (fj + e + (s32 + e))) ≤ r1 + r2 + κ * (fj + s32 + r2) + 5 * e := by grind
  have a2 : r1 + e + ((1 + κ) * (r2 + e) + κ * (fj + e)) ≤ r1 + r2 + κ * (fj + s32 + r2) + 5 * e := by grind
  have a3 := mul_le_left (show 0 ≤ 1 + (o + X + e) by grind) a1
  generalize r1 + e + ((1 + κ) * (r2 + e) + κ * (fj + e + (s32 + e))) = S at *
  generalize r1 + e + ((1 + κ) * (r2 + e) + κ * (fj + e)) = Q at *
  have O0 : 0 ≤ r1 + r2 + κ * (fj + s32 + r2) := by grind
  have O1 : r1 + r2 + κ * (fj + s32 + r2) ≤ 5 := by grind
  generalize r1 + r2 + κ * (fj + s32 + r2) = O at *
  have b1 := mul_le_right O0 ho.2.1
  have b2 := mul_le_left e0' O1
  have b3 := mul_le_right e0' (show o + X + e ≤ 3 by grind)
  have b4 := mul_le_left e0' (show fj + sj ≤ 2 by grind)
  generalize (1 + (o + X + e)) * S = Z at *
  grind

variable {R : Row} {C : Num} {ν : Sh} {N : Nat} {b : Pat}
variable (hC : RF C) {P1 : R.Poly1 C} {P2 : R.Poly2 C} (hP : Parts N P1 P2 ν b)
noncomputable def Fm (P1 : R.Poly1 C) (P2 : R.Poly2 C) (y : XR) : ℝ := P1.F0 y.1 + P2.F0 y.2
noncomputable def Rr (N : Nat) (P1 : R.Poly1 C) (P2 : R.Poly2 C) (y : XR) : ℝ :=
  Fr N P1 y.1 + (Fr N P2 y.2 + F1 R.p1 R.L N y.1 * F1 R.p2 R.L N y.2)
theorem FF_split (P1 : R.Poly1 C) (P2 : R.Poly2 C) (N : Nat) : FF R N = fun y => Fm P1 P2 y + Rr N P1 P2 y := by
  rw [FF_eq]; funext y; unfold Fm Rr
  have a := F1_split P1 N y.1
  have c := F1_split P2 N y.2
  generalize F1 R.p1 R.L N y.1 * F1 R.p2 R.L N y.2 = w
  grind
theorem ER_split (P1 : R.Poly1 C) (P2 : R.Poly2 C) (N : Nat) (b : Pat) (y : XR) :
    ER2 R N b (FF R N) y = ER2 R N b (Fm P1 P2) y + ER2 R N b (Rr N P1 P2) y := by
  rw [FF_split P1 P2]; unfold ER2; exact (mean_EE R N).add _ _
include hC hP
theorem rest_le (u : XR) (h : gd b N P1 false u.1) : Ga2 R N b (Rr N P1 P2) u ≤ Ga (E1p R.p1 R.L N) (vis R.p1.d b) (Fr N P1) u.1
    + ((1 + ofRat (C.κ false false)) * Ga (E1p R.p2 R.L N) (vis R.p2.d b) (Fr N P2) u.2 + ofRat (C.κ false false) * Ga (E1p R.p2 R.L N) (vis R.p2.d b) P2.F0 u.2) := by
  have M2 := mE R.p2 R.L N
  have a := Ga2_three R N b (Fr N P1) (F1 R.p1 R.L N) (Fr N P2) (F1 R.p2 R.L N) u
  have c := hP.1.gaF false u.1
  rw [hP.1.xl_good h] at c
  have d := Ga_add (vs := vis R.p2.d b) M2 P2.F0 (Fr N P2) u.2
  rw [← funext (F1_split P2 N)] at d
  have m := Noise.mul_le_mul4 (Ga_spec (vs := vis R.p1.d b) (mE R.p1 R.L N) (F1 R.p1 R.L N) u.1).1 c
    (Ga_spec (vs := vis R.p2.d b) M2 (F1 R.p2 R.L N) u.2).1 d
  refine Std.le_trans a ?_
  grind
theorem n_D : N2 (EE R N) (fun y => Fm P1 P2 (sub2 R ν b y) - Fm P1 P2 y) (ofRat (C.sj (cnt b)) + 4 * e0) := by
  have e := hC.e1
  have s := hC.sj _ (cnt_le b)
  have z1 := (hC.part false).2.2.2.1
  have z2 := (hC.part true).2.2.2.1
  have y1 := (hC.small.2.2.1 false).2
  have y2 := (hC.small.2.2.1 true).2
  have ee := sq_nn e0
  have e1 : e0 * e0 ≤ 1 := by have := Noise.mul_le_mul4 (Std.le_of_lt e.2.1) (show e0 ≤ 1 by grind) (Std.le_of_lt e.2.1) (show e0 ≤ 1 by grind); grind
  have t := N2_two R N (G := fun y => P1.F0 (sub R.p1 R.L (n1 ν) b y) - P1.F0 y) (H := fun y => P2.F0 (sub R.p2 R.L (n2 ν) b y) - P2.F0 y)
    (Std.le_of_lt e.2.1) (by grind) s.1 s.2.1 s.2.2.1 ⟨z1, y1⟩ ⟨z2, y2⟩ s.2.2.2.2 ee (by
      have a := mul_le_right ee y1
      have c := mul_le_right ee y2
      have d := mul_le_right ee e1
      generalize e0 * e0 = η at *
      grind) hP.1.sh.1 hP.1.sh.2 hP.2.sh.1 hP.2.sh.2
  refine t.of_sq (mean_EE R N) (fun y => Std.le_of_eq ?_)
  unfold Fm sub2; grind
theorem n_F : N2 (EE R N) (Fm P1 P2) (ofRat C.fj + 4 * e0) := by
  have e := hC.e1
  have f := hC.fj
  have ee := sq_nn e0
  exact N2_two R N (G := P1.F0) (H := P2.F0) (x := 0) (z := 0) (η := e0) (Std.le_of_lt e.2.1) (by grind) (hC.part false).2.1 (hC.part true).2.1 f.1
    ⟨Std.le_refl _, by grind⟩ ⟨Std.le_refl _, by grind⟩ (by grind) (Std.le_of_lt e.2.1) (by grind)
    hP.1.f0.1 (by have := hP.1.f0.2; grind) hP.2.f0.1 (by have := hP.2.f0.2; grind)
theorem n_T1 : N2 (R.EA N) (fun k => Ga2 R N b (Fm P1 P2) (sub2 R ν b (R.pt N k))) (ofRat C.fj + 4 * e0 + (ofRat (C.sj (cnt b)) + 4 * e0)) := by
  have a := ((n_F hC hP).add (mean_EE R N) (n_D hC hP)).of_sq (mean_EE R N) (F := fun y => Fm P1 P2 (sub2 R ν b y))
    (fun y => Std.le_of_eq (by grind))
  simp only [Ga2_sub]
  exact N2_Ga2 R N b a
theorem n_f2 : N2 (E1p R.p2 R.L N) P2.F0 (ofRat C.fj + e0) := by
  have e := hC.e1
  have f := hC.fj
  have f2 := (hC.part true).2.1
  have l : ofRat (C.f true) ≤ ofRat C.fj := le_of_sq f.1 (by have := sq_nn (ofRat (C.f false)); grind)
  exact N2.le ⟨by grind, hP.2.f0.1⟩ (by grind)
theorem n_S3 : N2 (EAp R.p2 R.L N) (fun k => Ga (E1p R.p2 R.L N) (vis R.p2.d b) P2.F0 (sub R.p2 R.L (n2 ν) b (ptp R.p2 R.L N k))) (ofRat C.fj + e0 + (ofRat (C.sj 32) + e0)) := by
  have M2 := mE R.p2 R.L N
  have e := hC.e1
  have s := hC.sj _ (cnt_le b)
  have zz := mul_nonneg' (hC.part false).2.2.2.1 (hC.part true).2.2.2.1
  have l : ofRat (C.s true (cnt b)) ≤ ofRat (C.sj (cnt b)) := le_of_sq s.2.2.1 (by have := sq_nn (ofRat (C.s false (cnt b))); grind)
  have d : N2 (E1p R.p2 R.L N) (fun y => P2.F0 (sub R.p2 R.L (n2 ν) b y) - P2.F0 y) (ofRat (C.sj 32) + e0) :=
    N2.le ⟨by grind, hP.2.sh.1⟩ (by grind)
  have a := ((n_f2 hC hP).add M2 d).of_sq M2 (F := fun y => P2.F0 (sub R.p2 R.L (n2 ν) b y)) (fun y => Std.le_of_eq (by grind))
  simp only [Ga_sub]
  exact N2_Ga M2 ((R.p2.gr R.L).E_merge R.p2.n N _) a
end Lighter.As
