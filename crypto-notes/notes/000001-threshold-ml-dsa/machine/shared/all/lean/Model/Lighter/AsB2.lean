import Model.Lighter.AsB1
import Model.Lighter.AsCast
/-! The good sets: masses outside them, and bounds on them. -/
set_option linter.unusedSectionVars false
namespace Lighter.As
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej Rej.Asm Classical
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub Rej.EA
set_option exponentiation.threshold 500

section
variable {p : Part} {L : Rat} {κ τ : Bool → Rat} {f r z Bt : Rat} {s : Nat → Rat} {P : p.Poly L κ τ f r z Bt s}
  {ν : Bool → Nat → Int} {b : Pat} {N : Nat} {l m : Bool → ℝ} {ro : ℝ}
noncomputable def F1 (p : Part) (L : Rat) (N : Nat) (y : Nat → ℝ) : ℝ := p.LL L N y - 1
theorem F1_sum (P : p.Poly L κ τ f r z Bt s) (N : Nat) : F1 p L N = fun y => sumTo P.J fun j => P.F (0 + j) N y := by
  funext y; unfold F1; rw [P.split]; simp only [Nat.zero_add]; grind
theorem F1_split (P : p.Poly L κ τ f r z Bt s) (N : Nat) (y : Nat → ℝ) : F1 p L N y = P.F0 y + Fr N P y := by
  have h := sumTo_split P.J0 (P.J - P.J0) (fun j => P.F j N y)
  have hJ := P.hJ
  rw [show P.J0 + (P.J - P.J0) = P.J by omega, P.main] at h
  unfold F1 Fr; rw [P.split, h]; grind
theorem inI_cases (p : Part) (L : Rat) (ν : Bool → Nat → Int) (b : Pat) (N : Nat) (k : Nat → Int) :
    inI p L ν b N k = 0 ∨ inI p L ν b N k = 1 := by unfold inI iv; split <;> simp
theorem inI_01 (p : Part) (L : Rat) (ν : Bool → Nat → Int) (b : Pat) (N : Nat) (k : Nat → Int) :
    0 ≤ inI p L ν b N k ∧ inI p L ν b N k ≤ 1 := by rcases inI_cases p L ν b N k with h | h <;> rw [h] <;> constructor <;> grind
namespace PartAt
variable (H : PartAt ν b N P l m ro)
include H
theorem gaF (lv : Bool) (y : Nat → ℝ) : Ga (E1p p L N) (vis p.d b) (F1 p L N) y ≤ ofRat (κ lv) + Xl b N P lv y := by
  rw [F1_sum P N]; exact (H.pcs lv).Ga_part (a := 0) (m := P.J) (by omega) y
theorem xl_nonneg (lv : Bool) (y : Nat → ℝ) : 0 ≤ Xl b N P lv y := (H.pcs lv).Xs_nonneg y
theorem xl_good {lv : Bool} {y : Nat → ℝ} (h : gd b N P lv y) : Xl b N P lv y = 0 := (H.pcs lv).Xs_good h
theorem bad0 (lv : Bool) : EAp p L N (fun k => 1 - iv (gd b N P lv (ptp p L N k))) ≤ ofRat (τ lv) := (H.pcs lv).E_bad
theorem xs0 (lv : Bool) : EAp p L N (fun k => Xl b N P lv (ptp p L N k)) ≤ ofRat (κ lv) * ofRat (τ lv) := (H.pcs lv).E_Xs
end PartAt
end

theorem iv_cases' (q : Prop) : (¬ q ∧ (iv q : ℝ) = 0) ∨ (q ∧ (iv q : ℝ) = 1) := by
  by_cases h : q
  · exact Or.inr ⟨h, iv_true h⟩
  · exact Or.inl ⟨h, iv_false h⟩
theorem FF_eq (R : Row) (N : Nat) : FF R N = fun y => F1 R.p1 R.L N y.1 + (F1 R.p2 R.L N y.2 + F1 R.p1 R.L N y.1 * F1 R.p2 R.L N y.2) := by
  funext y; unfold FF F1; grind
theorem union_pt {i i' a a' c c' g : ℝ} (hi : i = 0 ∨ i = 1) (hi' : i' = 0 ∨ i' = 1) (ha : a = 0 ∨ a = 1) (ha' : a' = 0 ∨ a' = 1)
    (hc : c = 0 ∨ c = 1) (hc' : c' = 0 ∨ c' = 1) (hg : g = 0 ∨ g = 1) (h : a = 1 → a' = 1 → c = 1 → c' = 1 → g = 1) :
    i * i' * (1 - g) ≤ i * (1 - a) + (i' * (1 - a') + ((1 - c) + (1 - c'))) := by
  have ii : i * i' ≤ i ∧ i * i' ≤ i' ∧ i * i' ≤ 1 := by
    rcases hi with e | e <;> rcases hi' with e' | e' <;> rw [e, e'] <;> grind
  have t1 : 0 ≤ i * (1 - a) := mul_nonneg' (by grind) (by grind)
  have t2 : 0 ≤ i' * (1 - a') := mul_nonneg' (by grind) (by grind)
  have t3 : 0 ≤ 1 - c := by grind
  have t4 : 0 ≤ 1 - c' := by grind
  rcases hg with hg | hg
  · rcases ha with ha | ha
    · rw [hg, ha]; grind
    rcases ha' with ha' | ha'
    · rw [hg, ha']; grind
    rcases hc with hc | hc
    · rw [hg, hc]; grind
    rcases hc' with hc' | hc'
    · rw [hg, hc']; grind
    have := h ha ha' hc hc'; grind
  · rw [hg]; grind
theorem iv_or (q : Prop) : (iv q : ℝ) = 0 ∨ (iv q : ℝ) = 1 := by rcases iv_cases' q with h | h <;> simp [h.2]
theorem of_iv {q : Prop} (h : (iv q : ℝ) = 1) : q := by
  rcases iv_cases' q with h' | h'
  · rw [h'.2] at h; grind
  · exact h'.1
theorem prod_bound {g h k k' x x' : ℝ} (g0 : 0 ≤ g) (h0 : 0 ≤ h) (hg : g ≤ k + x) (hh : h ≤ k' + x') :
    g + (h + g * h) ≤ (1 + k) * (1 + k') - 1 + ((1 + k') * x + ((1 + k) * x' + x * x')) := by
  have := Noise.mul_le_mul4 g0 hg h0 hh
  grind
/-- The mass of a density outside the good set, in numbers. -/
theorem out_num {W A1 A2 b1 b2 k1 k2 c0 c : ℝ} (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2 ∧ b2 ≤ 1) (hk1 : 0 ≤ k1 ∧ k1 ≤ 1 / 100) (hk2 : 0 ≤ k2 ∧ k2 ≤ 1 / 100)
    (hW : 0 ≤ W ∧ W ≤ b1 + b2) (h1 : 0 ≤ A1 ∧ A1 ≤ k1 * b1) (h2 : 0 ≤ A2 ∧ A2 ≤ k2 * b2) (hc0 : c0 ≤ 1045 / 1000) (hc : 0 ≤ c ∧ c ≤ 109 / 100) :
    c0 * W + c * ((1 + k2) * A1 + ((1 + k1) * A2 + A1 * A2)) ≤ 11 / 10 * (b1 + b2) := by
  have a1 : A1 ≤ 1 / 100 * b1 := Std.le_trans h1.2 (mul_le_right hb1 hk1.2)
  have a2 : A2 ≤ 1 / 100 * b2 := Std.le_trans h2.2 (mul_le_right hb2.1 hk2.2)
  have t1 := mul_le_right h1.1 hk2.2
  have t2 := mul_le_right h2.1 hk1.2
  have t3 := mul_le_left h1.1 (show A2 ≤ 1 / 100 by grind)
  have t0 := mul_nonneg' hk2.1 h1.1
  have t0' := mul_nonneg' hk1.1 h2.1
  have t0'' := mul_nonneg' h1.1 h2.1
  have u : (1 + k2) * A1 + ((1 + k1) * A2 + A1 * A2) ≤ 102 / 10000 * (b1 + b2) := by grind
  have u0 : 0 ≤ (1 + k2) * A1 + ((1 + k1) * A2 + A1 * A2) := by grind
  have w1 := mul_le_right u0 hc.2
  have w2 := mul_le_right hW.1 hc0
  generalize (1 + k2) * A1 + ((1 + k1) * A2 + A1 * A2) = X at *
  grind
theorem out_lin (R : Row) (N : Nat) {w V : XI → ℝ} {a1 a2 : (Nat → Int) → ℝ} {c0 c k1 k2 : ℝ}
    (h : ∀ k, w k * V k ≤ c0 * w k + c * ((1 + k2) * a1 k.1 + ((1 + k1) * a2 k.2 + a1 k.1 * a2 k.2))) :
    R.EA N (fun k => w k * V k) ≤ c0 * R.EA N w + c * ((1 + k2) * EAp R.p1 R.L N a1
      + ((1 + k1) * EAp R.p2 R.L N a2 + EAp R.p1 R.L N a1 * EAp R.p2 R.L N a2)) := by
  have M := mean_EA2 R N
  have m := M.mono _ _ h
  rw [M.add, M.smul, M.smul, M.add, M.smul, M.add, M.smul, EA_fst, EA_snd, EA_two] at m
  exact m

variable {R : Row} {C : Num} {ν : Sh} {p : Nat → ℝ} {A' : Acc} {N : Nat} {v : Vs} {b : Pat}
variable (hC : RF C) (hl : ∀ i l, 1 ≤ ofRat (C.l i l)) {P1 : R.Poly1 C} {P2 : R.Poly2 C} (hP : Parts N P1 P2 ν b)
theorem gg_iff (N : Nat) {R : Row} {C : Num} (P1 : R.Poly1 C) (P2 : R.Poly2 C) (ν : Sh) (b : Pat) (l : Bool) (k : XI) :
    (gg N P1 P2 ν b l k = 0 ∨ gg N P1 P2 ν b l k = 1) ∧ (gg N P1 P2 ν b l k = 1 ↔ (gd b N P1 l (sub2 R ν b (R.pt N k)).1 ∧
      gd b N P2 l (sub2 R ν b (R.pt N k)).2) ∧ gd b N P1 l (R.pt N k).1 ∧ gd b N P2 l (R.pt N k).2) := by
  unfold gg iv; split
  · next h => exact ⟨Or.inr rfl, fun _ => h, fun _ => rfl⟩
  · next h => exact ⟨Or.inl rfl, fun e => by grind, fun e => absurd e h⟩
theorem in2_gg (R : Row) (N : Nat) {C : Num} (P1 : R.Poly1 C) (P2 : R.Poly2 C) (ν : Sh) (b : Pat) (l : Bool) (k : XI) :
    0 ≤ in2 R N ν b k * (1 - gg N P1 P2 ν b l k) ∧ in2 R N ν b k * (1 - gg N P1 P2 ν b l k) ≤ in2 R N ν b k := by
  have a := inI_01 R.p1 R.L (n1 ν) b N k.1
  have c := inI_01 R.p2 R.L (n2 ν) b N k.2
  have i := mul_nonneg' a.1 c.1
  have g : gg N P1 P2 ν b l k = 0 ∨ gg N P1 P2 ν b l k = 1 := (gg_iff N P1 P2 ν b l k).1
  unfold in2
  rcases g with g | g <;> rw [g] <;> constructor <;> grind
include hP
theorem GaFF_le (l : Bool) (y : XR) : Ga2 R N b (FF R N) y ≤ (1 + ofRat (C.κ false l)) * (1 + ofRat (C.κ true l)) - 1
    + ((1 + ofRat (C.κ true l)) * Xl b N P1 l y.1 + ((1 + ofRat (C.κ false l)) * Xl b N P2 l y.2 + Xl b N P1 l y.1 * Xl b N P2 l y.2)) := by
  rw [FF_eq]
  exact Std.le_trans (Ga2_three R N b _ _ _ _ y) (prod_bound (Ga_spec (mE R.p1 R.L N) _ _).1
    (Ga_spec (mE R.p2 R.L N) _ _).1 (hP.1.gaF l y.1) (hP.2.gaF l y.2))
include hC
theorem bad_mass' (l : Bool) : R.EA N (fun k => in2 R N ν b k * (1 - gg N P1 P2 ν b l k)) ≤ ofRat (C.be l) := by
  have M := mean_EA2 R N
  have m := M.mono (fun k => in2 R N ν b k * (1 - gg N P1 P2 ν b l k))
    (fun k => inI R.p1 R.L (n1 ν) b N k.1 * (1 - iv (gd b N P1 l (sub R.p1 R.L (n1 ν) b (ptp R.p1 R.L N k.1))))
      + (inI R.p2 R.L (n2 ν) b N k.2 * (1 - iv (gd b N P2 l (sub R.p2 R.L (n2 ν) b (ptp R.p2 R.L N k.2))))
      + ((1 - iv (gd b N P1 l (ptp R.p1 R.L N k.1))) + (1 - iv (gd b N P2 l (ptp R.p2 R.L N k.2))))))
    (fun k => union_pt (inI_cases _ _ _ _ _ _) (inI_cases _ _ _ _ _ _) (iv_or _) (iv_or _) (iv_or _) (iv_or _) (gg_iff N P1 P2 ν b l k).1
      (fun a a' c c' => (gg_iff N P1 P2 ν b l k).2.2 ⟨⟨of_iv a, of_iv a'⟩, of_iv c, of_iv c'⟩))
  rw [M.add, M.add, M.add,
    EA_fst R N (fun k => inI R.p1 R.L (n1 ν) b N k * (1 - iv (gd b N P1 l (sub R.p1 R.L (n1 ν) b (ptp R.p1 R.L N k))))),
    EA_snd R N (fun k => inI R.p2 R.L (n2 ν) b N k * (1 - iv (gd b N P2 l (sub R.p2 R.L (n2 ν) b (ptp R.p2 R.L N k))))),
    EA_fst R N (fun k => 1 - iv (gd b N P1 l (ptp R.p1 R.L N k))), EA_snd R N (fun k => 1 - iv (gd b N P2 l (ptp R.p2 R.L N k)))] at m
  have a := hP.1.bad l
  have c := hP.2.bad l
  have a' := hP.1.bad0 l
  have c' := hP.2.bad0 l
  rw [hC.be l]
  grind
omit hP in
include hl in
theorem beta_facts (i l : Bool) : ofRat (C.τ i l) ≤ (ofRat (C.l i l) + 1) * ofRat (C.τ i l) + ofRat (C.m i l) ∧
    0 ≤ (ofRat (C.l i l) + 1) * ofRat (C.τ i l) + ofRat (C.m i l) ∧ (ofRat (C.l i l) + 1) * ofRat (C.τ i l) + ofRat (C.m i l) ≤ 1 := by
  obtain ⟨_, _, t0, t1, m0, m1, l1⟩ := hC.lev i l
  have l0 := hl i l
  have a := mul_le_right t0 l0
  have c := mul_le_right t0 l1
  refine ⟨by grind, by grind, by grind⟩
variable (hN : NearAt R N C ν p A' v b)
include hl hN
theorem Q_bad' : R.EA N (fun k => in2 R N ν b k * (1 - gg N P1 P2 ν b true k) * R.L0 N b (R.pt N k)) ≤ 11 / 10 * ofRat (C.be true) := by
  have k1 := hC.lev false true
  have k2 := hC.lev true true
  have th := hC.th true
  have e := hC.e1
  have m := out_lin R N (w := fun k => in2 R N ν b k * (1 - gg N P1 P2 ν b true k)) (V := fun k => R.L0 N b (R.pt N k))
    (a1 := fun k => Xl b N P1 true (ptp R.p1 R.L N k)) (a2 := fun k => Xl b N P2 true (ptp R.p2 R.L N k))
    (c0 := 1 + e0 + ofRat (C.th true)) (c := 1) (k1 := ofRat (C.κ false true)) (k2 := ofRat (C.κ true true)) (fun k => by
      have n := (le_ab _).1 |> fun h => Std.le_trans h (hN (R.pt N k)).2
      have g := Std.le_trans (Std.le_trans (le_ab _).1 (ab_ER2_le R N b (FF R N) (R.pt N k))) (GaFF_le hP true (R.pt N k))
      rw [← th.1] at g
      have w := in2_gg R N P1 P2 ν b true k
      have i1 := inI_01 R.p1 R.L (n1 ν) b N k.1
      have i2 := inI_01 R.p2 R.L (n2 ν) b N k.2
      have i : in2 R N ν b k ≤ 1 := by have := Noise.mul_le_mul4 i1.1 i1.2 i2.1 i2.2; unfold in2; grind
      have x1 := hP.1.xl_nonneg true (ptp R.p1 R.L N k.1)
      have x2 := hP.2.xl_nonneg true (ptp R.p2 R.L N k.2)
      have y0 : 0 ≤ (1 + ofRat (C.κ true true)) * Xl b N P1 true (ptp R.p1 R.L N k.1) + ((1 + ofRat (C.κ false true))
          * Xl b N P2 true (ptp R.p2 R.L N k.2) + Xl b N P1 true (ptp R.p1 R.L N k.1) * Xl b N P2 true (ptp R.p2 R.L N k.2)) := by
        have := mul_nonneg' (show 0 ≤ 1 + ofRat (C.κ true true) by grind) x1
        have := mul_nonneg' (show 0 ≤ 1 + ofRat (C.κ false true) by grind) x2
        have := mul_nonneg' x1 x2
        grind
      have hV : R.L0 N b (R.pt N k) ≤ 1 + e0 + ofRat (C.th true) + ((1 + ofRat (C.κ true true)) * Xl b N P1 true (ptp R.p1 R.L N k.1)
          + ((1 + ofRat (C.κ false true)) * Xl b N P2 true (ptp R.p2 R.L N k.2)
          + Xl b N P1 true (ptp R.p1 R.L N k.1) * Xl b N P2 true (ptp R.p2 R.L N k.2))) := by
        change _ ≤ _ + (_ * Xl b N P1 true (ptp R.p1 R.L N k.1) + (_ * Xl b N P2 true (ptp R.p2 R.L N k.2)
          + Xl b N P1 true (ptp R.p1 R.L N k.1) * Xl b N P2 true (ptp R.p2 R.L N k.2))) at g
        grind
      have s1 := mul_le_left w.1 hV
      have s2 := mul_le_right y0 (Std.le_trans w.2 i)
      generalize (1 + ofRat (C.κ true true)) * Xl b N P1 true (ptp R.p1 R.L N k.1) + ((1 + ofRat (C.κ false true))
          * Xl b N P2 true (ptp R.p2 R.L N k.2) + Xl b N P1 true (ptp R.p1 R.L N k.1) * Xl b N P2 true (ptp R.p2 R.L N k.2)) = Y at *
      generalize in2 R N ν b k * (1 - gg N P1 P2 ν b true k) = W at *
      grind)
  have b1 := beta_facts hC hl false true
  have b2 := beta_facts hC hl true true
  have W := bad_mass' hC hP true
  rw [hC.be true] at W ⊢
  refine Std.le_trans m (out_num b1.2.1 b2.2 ⟨k1.1, k1.2.1⟩ ⟨k2.1, k2.2.1⟩
    ⟨(Pos.of_mean (mean_EA2 R N)).nonneg fun k => (in2_gg R N P1 P2 ν b true k).1, W⟩
    ⟨(Pos.of_mean (mEA _ _ _)).nonneg fun k => hP.1.xl_nonneg true _, Std.le_trans (hP.1.xs0 true) (mul_le_left k1.1 b1.1)⟩
    ⟨(Pos.of_mean (mEA _ _ _)).nonneg fun k => hP.2.xl_nonneg true _, Std.le_trans (hP.2.xs0 true) (mul_le_left k2.1 b2.1)⟩
    (by grind) (by grind))
end Lighter.As
