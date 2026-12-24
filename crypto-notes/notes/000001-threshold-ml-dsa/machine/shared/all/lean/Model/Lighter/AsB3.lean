import Model.Lighter.AsB2
/-! The upper density outside the good set, and both densities on it. -/
set_option linter.unusedSectionVars false
namespace Lighter.As
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej Rej.Asm Classical
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub Rej.EA
set_option exponentiation.threshold 500

theorem p_pt {W i1 i2 x1 x2 k1 k2 V c0 c : ℝ} (w0 : 0 ≤ W) (w1 : W ≤ i1 * i2) (a : 0 ≤ i1 ∧ i1 ≤ 1) (a' : 0 ≤ i2 ∧ i2 ≤ 1)
    (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hc : 0 ≤ c)
    (hV : V ≤ c0 + c * ((1 + k2) * x1 + ((1 + k1) * x2 + x1 * x2))) :
    W * V ≤ c0 * W + c * ((1 + k2) * (i1 * x1) + ((1 + k1) * (i2 * x2) + i1 * x1 * (i2 * x2))) := by
  have s1 := mul_le_left w0 hV
  have u1 : W ≤ i1 := by have := mul_le_left a.1 a'.2; grind
  have u2 : W ≤ i2 := by have := mul_le_right a'.1 a.2; grind
  have t1 := mul_le_left (show 0 ≤ 1 + k2 by grind) (mul_le_right h1 u1)
  have t2 := mul_le_left (show 0 ≤ 1 + k1 by grind) (mul_le_right h2 u2)
  have t3 := mul_le_right (mul_nonneg' h1 h2) w1
  have t : W * ((1 + k2) * x1 + ((1 + k1) * x2 + x1 * x2)) ≤ (1 + k2) * (i1 * x1) + ((1 + k1) * (i2 * x2) + i1 * x1 * (i2 * x2)) := by grind
  have t' := mul_le_left hc t
  grind
theorem p_up {u er g x0 e c θ Y : ℝ} (h : u - (1 + er) ≤ x0 + e + g * c) (h2 : er ≤ g) (hc : 0 ≤ c) (hg : g ≤ θ + Y) :
    u ≤ 1 + x0 + e + (1 + c) * θ + (1 + c) * Y := by
  have := mul_le_left (show 0 ≤ 1 + c by grind) hg
  grind
theorem sup_num {u L a a' g g' x x0 o o0 X e e1 θ B : ℝ} (h1 : ab (u - (1 + a)) ≤ x + e + g * (o + X + e)) (h2 : ab (L - (1 + a')) ≤ e)
    (ha : ab a ≤ g) (ha' : ab a' ≤ g') (g0 : 0 ≤ g) (hg : g ≤ θ) (hg' : g' ≤ θ) (hθ : θ ≤ 1) (hx : x ≤ x0) (ho : 0 ≤ o ∧ o ≤ o0) (hX : 0 ≤ X)
    (he : 0 < e) (he1 : e1 = 1073741824 * e) (hB : B * (1 - θ - e1) = x0 + (2 + X + o0) * θ + e1) (B0 : 0 ≤ B) :
    1 - θ - e1 ≤ L ∧ L ≤ 1 + θ + e1 ∧ ab (u - L) ≤ B * L := by
  have p1 := le_ab (u - (1 + a))
  have p2 := le_ab (L - (1 + a'))
  have p3 := le_ab a
  have p4 := le_ab a'
  have l : 1 - θ - e1 ≤ L := by grind
  refine ⟨l, by grind, ?_⟩
  have m := Noise.mul_le_mul4 g0 hg (show 0 ≤ o + X + e by grind) (show o + X + e ≤ o0 + X + e by grind)
  have m2 := mul_le_right (Std.le_of_lt he) hθ
  have m3 := mul_le_left B0 l
  apply ab_le <;> grind

variable {R : Row} {C : Num} {ν : Sh} {p : Nat → ℝ} {A' : Acc} {N : Nat} {v : Vs} {b : Pat}
variable (hC : RF C) (hl : ∀ i l, 1 ≤ ofRat (C.l i l)) {P1 : R.Poly1 C} {P2 : R.Poly2 C} (hP : Parts N P1 P2 ν b) (hN : NearAt R N C ν p A' v b)
include hC hP hN
theorem u_sup' (l : Bool) (k : XI) (h : gg N P1 P2 ν b l k = 1) : 1 - ofRat (C.th l) - ofRat Num.e1 ≤ R.L0 N b (R.pt N k) ∧
    R.L0 N b (R.pt N k) ≤ 1 + ofRat (C.th l) + ofRat Num.e1 ∧
    ab (Lup R N ν p (ofRat C.eps) A' v b (R.pt N k) - R.L0 N b (R.pt N k)) ≤ ofRat (C.B l) * R.L0 N b (R.pt N k) := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := (gg_iff N P1 P2 ν b l k).2.1 h
  have th := hC.th l
  have g := GaFF_le hP l (sub2 R ν b (R.pt N k))
  have g' := GaFF_le hP l (R.pt N k)
  rw [hP.1.xl_good a1, hP.2.xl_good a2, ← th.1] at g
  rw [hP.1.xl_good a3, hP.2.xl_good a4, ← th.1] at g'
  have c := cnt_le b
  exact sup_num (hN (R.pt N k)).1 (hN (R.pt N k)).2 (ab_ER2_le R N b _ _) (ab_ER2_le R N b _ _) (Ga2_spec R N b _ _).1
    (by grind) (by grind) (by grind) (hC.X0 _ c).2.2 ⟨(hC.om _ c).1, (hC.om _ c).2.1⟩ hC.X1.2.1 hC.e1.2.1 hC.e1.1 (hC.B l).1 (hC.B l).2
include hl
theorem P_bad' : R.EA N (fun k => in2 R N ν b k * (1 - gg N P1 P2 ν b true k) * Lup R N ν p (ofRat C.eps) A' v b (R.pt N k))
    ≤ 11 / 10 * ofRat (C.be true) := by
  have k1 := hC.lev false true
  have k2 := hC.lev true true
  have th := hC.th true
  have e := hC.e1
  have c := cnt_le b
  have o := hC.om _ c
  have x := hC.X0 _ c
  have x1 := hC.X1
  have c0 : 0 ≤ ofRat (C.om (cnt b)) + ofRat C.X1 + e0 := by grind
  have c1 : ofRat (C.om (cnt b)) + ofRat C.X1 + e0 ≤ 83 / 1000 := by grind
  have m := out_lin R N (w := fun k => in2 R N ν b k * (1 - gg N P1 P2 ν b true k)) (V := fun k => Lup R N ν p (ofRat C.eps) A' v b (R.pt N k))
    (a1 := fun k => inI R.p1 R.L (n1 ν) b N k * Xl b N P1 true (sub R.p1 R.L (n1 ν) b (ptp R.p1 R.L N k)))
    (a2 := fun k => inI R.p2 R.L (n2 ν) b N k * Xl b N P2 true (sub R.p2 R.L (n2 ν) b (ptp R.p2 R.L N k)))
    (c0 := 1 + ofRat (C.X0 (cnt b)) + e0 + (1 + (ofRat (C.om (cnt b)) + ofRat C.X1 + e0)) * ofRat (C.th true))
    (c := 1 + (ofRat (C.om (cnt b)) + ofRat C.X1 + e0)) (k1 := ofRat (C.κ false true)) (k2 := ofRat (C.κ true true)) (fun k => by
      have g := GaFF_le hP true (sub2 R ν b (R.pt N k))
      rw [← th.1] at g
      have w := in2_gg R N P1 P2 ν b true k
      exact p_pt w.1 w.2 (inI_01 _ _ _ _ _ _) (inI_01 _ _ _ _ _ _) (hP.1.xl_nonneg true _) (hP.2.xl_nonneg true _) k1.1 k2.1 (by grind)
        (p_up (Std.le_trans (le_ab _).1 (hN (R.pt N k)).1) (Std.le_trans (le_ab _).1 (ab_ER2_le R N b _ _)) c0 g))
  have b1 := beta_facts hC hl false true
  have b2 := beta_facts hC hl true true
  have W := bad_mass' hC hP true
  have q := Noise.mul_le_mul4 (show 0 ≤ 1 + (ofRat (C.om (cnt b)) + ofRat C.X1 + e0) by grind)
    (show 1 + (ofRat (C.om (cnt b)) + ofRat C.X1 + e0) ≤ 1083 / 1000 by grind) th.2.1 th.2.2
  rw [hC.be true] at W ⊢
  refine Std.le_trans m (out_num b1.2.1 b2.2 ⟨k1.1, k1.2.1⟩ ⟨k2.1, k2.2.1⟩
    ⟨(Pos.of_mean (mean_EA2 R N)).nonneg fun k => (in2_gg R N P1 P2 ν b true k).1, W⟩
    ⟨(Pos.of_mean (mEA _ _ _)).nonneg fun k => mul_nonneg' (inI_01 _ _ _ _ _ _).1 (hP.1.xl_nonneg true _), hP.1.xs true⟩
    ⟨(Pos.of_mean (mEA _ _ _)).nonneg fun k => mul_nonneg' (inI_01 _ _ _ _ _ _).1 (hP.2.xl_nonneg true _), hP.2.xs true⟩
    (by generalize (1 + (ofRat (C.om (cnt b)) + ofRat C.X1 + e0)) * ofRat (C.th true) = Z at *; grind) (by grind))
end Lighter.As
