import NistP.Models.P384Ifma512.Base
import NistP.Formulas.Shipped.Tree8LaneForeignFactor
import NistP.Scalar.CombData.P384Ifma512Zen5Large

/-!
# P-384, IFMA on 512-bit registers: `[k]G` with two groups of lanes

Lanes 0 to 3 and lanes 4 to 7 have tables of their own, at the scale `1 / 2`.  Each lane adds its eight points, lane `j + 4` is added to
lane `j`, and the final combination has three steps.  The certified schedule `p384_ifma512_zen5_large` shows that no addition is exceptional.
-/
namespace NistP.Models.P384Ifma512
open NistP.Sched NistP.Formulas

/-- `(2 ^ 384 - 1 - n) / 2 - 4`. -/
def offsetG : Nat := offset + 60

def plusG (u r l : Nat) : Bool := tooth u r l 5 ^^ (l % 4 != 3)
def tableG (u r l : Nat) : Nat := if l < 4 then (if r = 0 then (if plusG u r l then 8 else 0) else r) else 9 + r
def negateG (u r l : Nat) : Bool := !(r == 0 && l < 4) && !plusG u r l

/-- `8 - T₀`, `T₁`, .., `T₇`, `8 + T₀`, `16 T₀`, .., `16 T₇`. -/
def storedG : List Sched.Table :=
  [⟨8 - (roundTable 0).top, (roundTable 0).low.map (- ·)⟩] ++ (List.range' 1 7).map roundTable ++ [⟨8 + (roundTable 0).top, (roundTable 0).low⟩] ++
    (List.range 8).map fun r => ⟨16 * (roundTable r).top, (roundTable r).low.map (16 * ·)⟩

def multipleG (u r l : Nat) : Int :=
  let e := (storedG.getD (tableG u r l) default).entry (combEntry u r l)
  if negateG u r l then -e else e

theorem tableG_lt (u : ℕ) {r : ℕ} (hr : r < 8) (l : ℕ) : tableG u r l < 17 := by
  unfold tableG; split_ifs <;> omega

/-- The vectors from the third level on. -/
structure Cols (R : Type) where
  (g X N T f A W U Q V M : ℕ → R)

def Cols.map {A B : Type} (h : A → B) (t : Cols A) : Cols B :=
  ⟨h ∘ t.g, h ∘ t.X, h ∘ t.N, h ∘ t.T, h ∘ t.f, h ∘ t.A, h ∘ t.W, h ∘ t.U, h ∘ t.Q, h ∘ t.V, h ∘ t.M⟩

/-- What a lane reads at the fourth level. -/
def Cols.env {A : Type} (t : Cols A) (l : ℕ) : List A :=
  [t.g l, t.g ((l + 4) % 8), t.X l, t.X ((l + 4) % 8), t.N l, t.N ((l + 4) % 8), t.T l, t.f l, t.f (l ^^^ 1), t.A l, t.A (l ^^^ 2), t.W l, t.U l,
    t.Q l, t.Q (4 + l % 4), t.V l, t.M l]

def colLeft : List Expr := [6, 7, 9, 11, 12, 13, 15, 16].map .var

/-- The multiplications of the fourth level; the upper lanes make the common factor and its cube. -/
def colRight (low : Bool) : List Expr :=
  let v := Expr.var
  [.mul (v 0) (v 1), .mul (v 6) (.sub (v 2) (v 3)), .mul (v 7) (v 8), .mul (v 8) (if low then .sub (v 5) (v 4) else .sub (v 2) (v 3)), .mul (v 11) (v 10),
    .mul (v 12) (v 12), .mul (if low then .sub (.neg (v 2)) (v 3) else v 12) (.smul 4 (v 14)),
    if low then .mul (v 12) (.add (.smul 2 (.add (v 15) (v 13))) (v 15)) else .mul (.sub (.neg (v 4)) (v 5)) (v 15)]

def laneIn {A : Type} (x y : ℕ → ℕ → A) (l : ℕ) (w : A) : List A :=
  [x 0 l, y 0 l, x 1 l, y 1 l, x 2 l, y 2 l, x 3 l, y 3 l, x 4 l, y 4 l, x 5 l, y 5 l, x 6 l, y 6 l, x 7 l, y 7 l, w]

/-- The lane computes its tree, with the factor from the lane in the other half, and the multiplications of the fourth level. -/
def Cols.Lane {F : Type} [CommRing F] (t : Cols F) (x y : ℕ → ℕ → F) (l : ℕ) : Prop :=
  tree_8_lane_foreign_factor.prog.eval (laneIn x y l (t.g ((l + 4) % 8))) = [t.X l, t.N l, t.g l] ∧
    colLeft.map (·.eval (t.env l)) = (colRight (l < 4)).map (·.eval (t.env l))

/-- The columns in the lanes that the join reads. -/
def Cols.x {F : Type} [CommRing F] (t : Cols F) (l : ℕ) : F := t.V (l - 4) + t.Q (l - 4)
def Cols.y {F : Type} [CommRing F] (t : Cols F) (l : ℕ) : F := t.M (l - 4) + t.M l

def Cols.join {F : Type} [CommRing F] (t : Cols F) : F × F × F :=
  let s := joinState t.x t.y 3
  (4 * s.1, 4 * s.2.1, 8 * t.A 0 * t.A 2 * s.2.2)

section
variable {F : Type} [Field F] [DecidableEq F] {a b : F}

theorem sum_first (h2 : (2 : F) ≠ 0) {A B : Pt a b} {f x₁ y₁ x₂ y₂ l p u v X N : F} (h₁ : Over A f x₁ (2 * y₁)) (h₂ : Over B f x₂ (2 * y₂))
    (hp : p = (x₁ - x₂) * l) (h0 : f * p ≠ 0) (hu : u = l * (y₂ - y₁)) (hv : v = p ^ 2 * (-x₁ - x₂)) (hX : X = u ^ 2 + v)
    (hN : N = u * (v + 2 * X) + (-y₁ - y₂) * (p * p ^ 2)) : Over (A + B) (f * p) X N := by
  subst hN hX hu hv
  exact (Over.chord h2 h₁ h₂ l p (-2 * (l * (y₂ - y₁))) h0 rfl hp (by ring) (by ring) (by subst hp; ring)).1

theorem sum_next (h2 : (2 : F) ≠ 0) {A B : Pt a b} {f X₁ N₁ X₂ N₂ l c u v X N : F} (h₁ : Over A f X₁ N₁) (h₂ : Over B f X₂ N₂)
    (hc : c = (X₁ - X₂) * l) (hf : f ≠ 0) (h0 : c ≠ 0) (hu : u = (N₂ - N₁) * l) (hv : v = (-X₁ - X₂) * (4 * c ^ 2)) (hX : X = u ^ 2 + v)
    (hN : N = u * (v + 2 * X) + (-N₁ - N₂) * (c * (4 * c ^ 2))) : Over (A + B) (f * (2 * c)) X N :=
  (sum_over h2 h₁ h₂ hc hf h0 hu (v := v) (by rw [hv]; ring)).congr rfl rfl (by rw [hX]; ring) (by rw [hN, hX]; ring)

/-- The tree of a lane on points at a common scale. -/
theorem lane_sum (h2 : (2 : F) ≠ 0) {x y : ℕ → ℕ → F} {l : ℕ} {f W X Y g : F} (hf : f ≠ 0)
    (ε : tree_8_lane_foreign_factor.prog.eval (laneIn x y l W) = [X, Y, g]) {Q : ℕ → Pt a b}
    (q : ∀ r < 8, Over (Q r) f (x r l) (2 * y r l)) (ok : TreeOk Q) : g ≠ 0 ∧ (W ≠ 0 → Over (treeSum Q) (f * (4 * (g * W))) X Y) := by
  refine tree_8_lane_foreign_factor.lines ε ?_
  intro
    h0 s0 d0 r0 h1 s1 d1 r1 h2' s2 d2 r2 h3 s3 d3 r3 h01 l3 p h23 l2 l0 l1 p2 p3 v0 u0 X0 N0 v1 u1 X1 N1
    v2 u2 X2 N2 v3 u3 X3 N3 H0 H1 P U0 U1 P2 P3 V0 V1 Y0 Y1 M0 M1 h pP C U c2 c3 V
    εh0 εs0 εd0 εr0 εh1 εs1 εd1 εr1 εh2 εs2 εd2 εr2 εh3 εs3 εd3 εr3 εh01 εl3 εp εh23 εl2 εl0 εl1 εp2 εp3
    εv0 εu0 εX0 εN0 εv1 εu1 εX1 εN1 εv2 εu2 εX2 εN2 εv3 εu3 εX3 εN3 εH0 εH1 εP εU0 εU1 εP2 εP3 εV0 εV1
    εY0 εY1 εM0 εM1 εh εpP εg εC εU εc2 εc3 εV εX εY
  have n0 : h0 ≠ 0 := εh0 ▸ den_ne hf (q 0 (by decide)) (q 1 (by decide)) ok.a0
  have n1 : h1 ≠ 0 := εh1 ▸ den_ne hf (q 2 (by decide)) (q 3 (by decide)) ok.a1
  have n2 : h2' ≠ 0 := εh2 ▸ den_ne hf (q 4 (by decide)) (q 5 (by decide)) ok.a2
  have n3 : h3 ≠ 0 := εh3 ▸ den_ne hf (q 6 (by decide)) (q 7 (by decide)) ok.a3
  have np : p ≠ 0 := by rw [εp, εl3, εh01]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero n0 n1) n2) n3
  have nf := mul_ne_zero hf np
  have z0 := sum_first h2 (q 0 (by decide)) (q 1 (by decide)) (l := l0) (by rw [← εh0, εp, εl3, εh01, εl0, εh23]; ring) nf
    (εd0 ▸ εu0) (εs0 ▸ εp2 ▸ εv0) εX0 (εr0 ▸ εp2 ▸ εp3 ▸ εN0)
  have z1 := sum_first h2 (q 2 (by decide)) (q 3 (by decide)) (l := l1) (by rw [← εh1, εp, εl3, εh01, εl1, εh23]; ring) nf
    (εd1 ▸ εu1) (εs1 ▸ εp2 ▸ εv1) εX1 (εr1 ▸ εp2 ▸ εp3 ▸ εN1)
  have z2 := sum_first h2 (q 4 (by decide)) (q 5 (by decide)) (l := l2) (by rw [← εh2, εp, εl3, εl2]; ring) nf
    (εd2 ▸ εu2) (εs2 ▸ εp2 ▸ εv2) εX2 (εr2 ▸ εp2 ▸ εp3 ▸ εN2)
  have z3 := sum_first h2 (q 6 (by decide)) (q 7 (by decide)) (l := l3) (by rw [← εh3, εp]; ring) nf
    (εd3 ▸ εu3) (εs3 ▸ εp2 ▸ εv3) εX3 (εr3 ▸ εp2 ▸ εp3 ▸ εN3)
  have m0 : H0 ≠ 0 := εH0 ▸ den_ne nf z0 z1 ok.b0
  have m1 : H1 ≠ 0 := εH1 ▸ den_ne nf z2 z3 ok.b1
  have nP : P ≠ 0 := εP ▸ mul_ne_zero m0 m1
  have w0 := sum_next h2 z0 z1 (l := H1) (εH0 ▸ εP) nf nP εU0 (εP2 ▸ εV0) εY0 (εP2 ▸ εP3 ▸ εM0)
  have w1 := sum_next h2 z2 z3 (l := H0) (by rw [← εH1, εP]; ring) nf nP εU1 (εP2 ▸ εV1) εY1 (εP2 ▸ εP3 ▸ εM1)
  have nq := mul_ne_zero nf (mul_ne_zero h2 nP)
  have nh : h ≠ 0 := εh ▸ den_ne nq w0 w1 ok.c
  refine ⟨by rw [εg, εpP]; exact mul_ne_zero (mul_ne_zero np nP) nh, fun hW => ?_⟩
  exact (sum_next h2 w0 w1 (l := W) (by rw [← εh, εC]; ring) nq (εC ▸ mul_ne_zero hW nh) (by rw [εU]; ring) (εc2 ▸ εV) εX (εc2 ▸ εc3 ▸ εY)).congr
    rfl (by rw [εg, εpP, εC]; ring) rfl rfl

theorem column (h2 : (2 : F) ≠ 0) {A B : Pt a b} {s X X' N N' f c d e U C Q Q' V V' M M' k : F} (hA : Over A (2 * s) X N) (hB : Over B (2 * s) X' N')
    (ns : s ≠ 0) (nh : X - X' ≠ 0) (nc : c ≠ 0) (nd : d ≠ 0) (ne : e ≠ 0) (ef : f = s * (X - X')) (ek : k = f * (c * (d * e))) (eU : U = c * (N' - N) * (d * e))
    (eC : C = -c * (X' - X) * (-d * -e)) (eQ : Q = U * U) (eQ' : Q' = C * C) (eV : V = (-X - X') * (4 * Q')) (eV' : V' = C * (4 * Q'))
    (eM : M = U * (2 * (V + Q) + V)) (eM' : M' = (-N' - N) * V') : Over (A + B) (4 * k) (V + Q) (M + M') := by
  have hc : C = (X - X') * (c * (d * e)) := by rw [eC]; ring
  exact (sum_next h2 hA hB hc (mul_ne_zero h2 ns) (hc ▸ mul_ne_zero nh (mul_ne_zero nc (mul_ne_zero nd ne))) (u := U) (v := V) (by rw [eU]; ring)
    (by rw [eV, eQ']; ring) (X := V + Q) (by rw [eQ]; ring) (N := M + M') (by rw [eM, eM', eV', eQ']; ring)).congr rfl (by rw [ek, ef, hc]; ring) rfl rfl

/-- STATUS: If the lanes compute their trees and the multiplications of the fourth level, on points at the scale `1 / 2`, and no addition in the trees or
between the halves is exceptional, then the four columns hold the sums of lanes `j` and `j + 4` over one scale that is not zero. -/
theorem Cols.correct (h2 : (2 : F) ≠ 0) {t : Cols F} {x y : ℕ → ℕ → F} (e : ∀ l < 8, t.Lane x y l) {f : F} (hf : 2 * f = 1) {Q : ℕ → ℕ → Pt a b}
    (q : ∀ l < 8, ∀ r < 8, Over (Q l r) f (x r l) (2 * y r l)) (ok : ∀ l < 8, TreeOk (Q l)) (ok' : ∀ j < 4, AddOk (treeSum (Q j)) (treeSum (Q (j + 4)))) :
    4 * (t.A 0 * t.A 2) ≠ 0 ∧ ∀ j < 4, Over (treeSum (Q j) + treeSum (Q (j + 4))) (4 * (t.A 0 * t.A 2)) (t.x (j + 4)) (t.y (j + 4)) := by
  have nf : f ≠ 0 := fun h => by simp [h] at hf
  have s := fun l h => lane_sum h2 nf (e l h).1 (q l h) (ok l h)
  have ng : ∀ j < 4, t.g j * t.g (j + 4) ≠ 0 := fun j h => mul_ne_zero (s j (by omega)).1 (s _ (by omega)).1
  have lo : ∀ j < 4, Over (treeSum (Q j)) (2 * (t.g j * t.g (j + 4))) (t.X j) (t.N j) := fun j h =>
    ((s j (by omega)).2 (s _ (by omega)).1).congr rfl (by rw [Nat.mod_eq_of_lt (by omega)]; linear_combination -2 * (t.g j * t.g (j + 4)) * hf) rfl rfl
  have hi : ∀ j < 4, Over (treeSum (Q (j + 4))) (2 * (t.g j * t.g (j + 4))) (t.X (j + 4)) (t.N (j + 4)) := fun j h =>
    ((s _ (by omega)).2 (s _ (by omega)).1).congr rfl (by rw [show (j + 4 + 4) % 8 = j by omega]; linear_combination -2 * (t.g j * t.g (j + 4)) * hf) rfl rfl
  have nh := fun j h => den_ne (mul_ne_zero h2 (ng j h)) (lo j h) (hi j h) (ok' j h)
  have c := fun l h => (e l h).2
  have c0 := c 0 (by decide); have c1 := c 1 (by decide); have c2 := c 2 (by decide); have c3 := c 3 (by decide)
  have c4 := c 4 (by decide); have c5 := c 5 (by decide); have c6 := c 6 (by decide); have c7 := c 7 (by decide)
  simp only [colLeft, colRight, Cols.env, List.map, Expr.eval, List.getD_cons_succ, List.getD_cons_zero, List.cons.injEq, and_true, Nat.reduceAdd, Nat.reduceMod,
    Nat.reduceXor, Nat.reduceLT, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, Nat.lt_irrefl, Int.cast_ofNat, Nat.zero_add, Nat.zero_xor,
    Nat.xor_self, Nat.ofNat_pos, Nat.zero_mod, Nat.add_zero, Nat.mod_self] at c0 c1 c2 c3 c4 c5 c6 c7
  obtain ⟨T0, f0, A0, W0, U0, Q0, V0, M0⟩ := c0
  obtain ⟨T1, f1, A1, W1, U1, Q1, V1, M1⟩ := c1
  obtain ⟨T2, f2, A2, W2, U2, Q2, V2, M2⟩ := c2
  obtain ⟨T3, f3, A3, W3, U3, Q3, V3, M3⟩ := c3
  obtain ⟨T4, f4, A4, W4, U4, Q4, V4, M4⟩ := c4
  obtain ⟨T5, f5, A5, W5, U5, Q5, V5, M5⟩ := c5
  obtain ⟨T6, f6, A6, W6, U6, Q6, V6, M6⟩ := c6
  obtain ⟨T7, f7, A7, W7, U7, Q7, V7, M7⟩ := c7
  rw [T0] at f0; rw [T1] at f1; rw [T2] at f2; rw [T3] at f3
  replace f4 : t.f 4 = -t.f 0 := by rw [f4, T4, f0]; ring
  replace f5 : t.f 5 = -t.f 1 := by rw [f5, T5, f1]; ring
  replace f6 : t.f 6 = -t.f 2 := by rw [f6, T6, f2]; ring
  replace f7 : t.f 7 = -t.f 3 := by rw [f7, T7, f3]; ring
  have n0 : t.f 0 ≠ 0 := f0 ▸ mul_ne_zero (ng 0 (by decide)) (nh 0 (by decide))
  have n1 : t.f 1 ≠ 0 := f1 ▸ mul_ne_zero (ng 1 (by decide)) (nh 1 (by decide))
  have n2 : t.f 2 ≠ 0 := f2 ▸ mul_ne_zero (ng 2 (by decide)) (nh 2 (by decide))
  have n3 : t.f 3 ≠ 0 := f3 ▸ mul_ne_zero (ng 3 (by decide)) (nh 3 (by decide))
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  refine ⟨mul_ne_zero h4 (by rw [A0, A2]; exact mul_ne_zero (mul_ne_zero n0 n1) (mul_ne_zero n2 n3)), fun j hj => ?_⟩
  have col := fun j h => @column F _ _ a b h2 _ _ _ _ _ _ _ (t.f j) (t.f (j ^^^ 1)) (t.f (j ^^^ 2)) (t.f (j ^^^ 3)) (t.U j) (t.U (j + 4)) (t.Q j) (t.Q (j + 4))
    (t.V j) (t.V (j + 4)) (t.M j) (t.M (j + 4)) (t.A 0 * t.A 2) (lo j h) (hi j h) (ng j h) (nh j h)
  interval_cases j
  · exact col 0 hj n1 n2 n3 f0 (by rw [A0, A2]; exact mul_assoc ..) (by rw [U0, W0, A2]; try rfl) (by rw [U4, W4, A6, f5, f6, f7]; try rfl) Q0 Q4 V0 V4 M0 M4
  · exact col 1 hj n0 n3 n2 f1 (by rw [A0, A2]; show _ = t.f 1 * (t.f 0 * (t.f 3 * t.f 2)); ring) (by rw [U1, W1, A3]; try rfl)
      (by rw [U5, W5, A7, f4, f6, f7]; try rfl) Q1 Q5 V1 V5 M1 M5
  · exact col 2 hj n3 n0 n1 f2 (by rw [A0, A2]; show _ = t.f 2 * (t.f 3 * (t.f 0 * t.f 1)); ring) (by rw [U2, W2, A0]; try rfl)
      (by rw [U6, W6, A4, f4, f5, f7]; try rfl) Q2 Q6 V2 V6 M2 M6
  · exact col 3 hj n2 n1 n0 f3 (by rw [A0, A2]; show _ = t.f 3 * (t.f 2 * (t.f 1 * t.f 0)); ring) (by rw [U3, W3, A1]; try rfl)
      (by rw [U7, W7, A5, f4, f5, f6]; try rfl) Q3 Q7 V3 V7 M3 M7

/-- STATUS: Horner's rule across four columns: from `R 0` in the last column and `-A i` in the others, all over one scale that is not zero, the join gives Jacobian
coordinates of `R 3`, where `R (i + 1) = 2 R i + A i`, if no step is exceptional. -/
theorem Cols.join_correct (h2 : (2 : F) ≠ 0) {R A : ℕ → Pt a b} {t : Cols F} (hs : 4 * (t.A 0 * t.A 2) ≠ 0)
    (h7 : Over (R 0) (4 * (t.A 0 * t.A 2)) (t.x 7) (t.y 7)) (hA : ∀ i < 3, Over (-A i) (4 * (t.A 0 * t.A 2)) (t.x (6 - i)) (t.y (6 - i)))
    (hR : ∀ i < 3, R (i + 1) = R i + R i + A i ∧ R i ≠ A i ∧ R (i + 1) ≠ 0) : Rep.jac (R 3) t.join.1 t.join.2.1 t.join.2.2 := by
  have key : ∀ i ≤ 3, 4 * (t.A 0 * t.A 2) * (joinState t.x t.y i).2.2 ≠ 0 ∧
      Over (R i) (4 * (t.A 0 * t.A 2) * (joinState t.x t.y i).2.2) (joinState t.x t.y i).1 (joinState t.x t.y i).2.1 := by
    intro i
    induction i with
    | zero => exact fun _ => by simpa only [joinState, mul_one] using ⟨hs, h7⟩
    | succ i ih =>
      intro hi
      obtain ⟨a1, a2⟩ := ih (by omega)
      obtain ⟨b1, b2, b3⟩ := hR i (by omega)
      rw [b1] at b3 ⊢
      exact joinStep_correct h2 a1 a2 ((hA _ (by omega)).lift _ rfl (by ring) (by ring)) b2 b3
  obtain ⟨a1, a2⟩ := key 3 le_rfl
  refine Over.jac h2 (a2.lift 2 ?_ ?_ ?_) ?_ <;> simp only [Cols.join]
  · ring
  · ring
  · ring
  · intro h; exact mul_ne_zero a1 h2 (by linear_combination h)

end

private abbrev S := p384_ifma512_zen5_large

private def sel (l i : ℕ) : Sel := if l % 4 = 3 then .bit i else .nbit i
private def top (r l : ℕ) : Sel := if r = 0 ∧ l < 4 then .one else sel l (8 * (6 * r + 5) + l)
private def low (r l : ℕ) : List Sel := (List.range (if r = 0 ∧ l < 4 then 6 else 5)).map fun t => sel l (8 * (6 * r + t) + l)

private theorem steps_look : ∀ l < 8, ∀ r < 8, S.steps[15 * l + r]? = some (.look (2 * r + l / 4) (top r l) (low r l)) := by decide +kernel

private theorem steps_add : ∀ l < 8, ∀ j < 7, S.steps[15 * l + (8 + j)]? = some (.add (15 * l + 2 * j) (15 * l + (2 * j + 1))) := by decide +kernel

private def across (j : ℕ) : ℕ := if j = 3 then 120 else 127 - 3 * j

private theorem steps_across : ∀ j < 4, S.steps[across j]? = some (.add (15 * j + 14) (15 * (j + 4) + 14)) ∧ 120 ≤ across j := by decide +kernel

private theorem steps_join : ∀ i < 3, S.steps[122 + 3 * i]? = some (.neg (across (2 - i))) ∧ across (2 - i) < 122 + 3 * i ∧
    S.steps[120 + 3 * (i + 1)]? = some (.dblAdd (120 + 3 * i) (122 + 3 * i) true) := by decide +kernel

private theorem tables_eq : ∀ r < 8, ∀ l < 8, ¬ (r = 0 ∧ l < 4) → S.tables.getD (2 * r + l / 4) default = storedG.getD (if l < 4 then r else 9 + r) default := by
  decide +kernel

private theorem sel_eval (u l i : ℕ) : (sel l i).eval u = (u.testBit i ^^ (l % 4 != 3)) := by
  by_cases h : l % 4 = 3
  · simp [sel, Sel.eval, h]
  · simp [sel, Sel.eval, h, bne_iff_ne.2 h]

private theorem round_zero : ∀ c b0 b1 b2 b3 b4 b5 : Bool,
    let bit := fun (b : Bool) => if (b ^^ c) = true then 1 else 0
    let same := fun (b : Bool) => if b = b5 then 1 else 0
    (S.tables.getD 0 default).entry (bit b0 + 2 * (bit b1 + 2 * (bit b2 + 2 * (bit b3 + 2 * (bit b4 + 2 * (bit b5 + 2 * 0)))))) =
      (storedG.getD (if (b5 ^^ c) = true then 8 else 0) default).entry (same b0 + 2 * (same b1 + 2 * (same b2 + 2 * (same b3 + 2 * (same b4 + 2 * 0))))) := by
  decide +kernel

private theorem looked_eq {A : Type*} [AddCommGroup A] (H : A) (u : ℕ) {r l : ℕ} (hr : r < 8) (hl : l < 8) :
    Schedule.looked (fun tab i => (S.tables.getD tab default).entry i • H) u (2 * r + l / 4) (top r l) (low r l) = multipleG u r l • H := by
  by_cases h : r = 0 ∧ l < 4
  · obtain ⟨rfl, h⟩ := h
    have := round_zero (l % 4 != 3) (tooth u 0 l 0) (tooth u 0 l 1) (tooth u 0 l 2) (tooth u 0 l 3) (tooth u 0 l 4) (tooth u 0 l 5)
    simp only [Schedule.looked, top, low, h, and_self, show Sel.one.eval u = true from rfl, ite_true, List.range, List.range.loop, List.map, index,
      sel_eval, multipleG, negateG, tableG, combEntry, List.foldr, plusG, beq_self_eq_true, decide_true, Bool.and_self, Bool.not_true, Bool.false_and,
      Bool.false_eq_true, ite_false, show 2 * 0 + l / 4 = 0 by omega]
    simp only [tooth] at this ⊢
    congr 1
  · have e : index u ((top r l).eval u) (low r l) = combEntry u r l := by
      simp only [top, low, h, ite_false, List.range, List.range.loop, List.map, index, sel_eval, combEntry, List.foldr, tooth, Bool.xor_left_inj]
      congr
    have e' : (top r l).eval u = plusG u r l := by simp only [top, h, ite_false, sel_eval, plusG, tooth]
    have t : tableG u r l = if l < 4 then r else 9 + r := by unfold tableG; split_ifs <;> omega
    have n : negateG u r l = !plusG u r l := by
      have : (r == 0 && decide (l < 4)) = false := by simpa using h
      rw [negateG, this]; rfl
    rw [Schedule.looked, e, e', tables_eq r hr l hl h, multipleG, t, n]
    cases plusG u r l <;> simp

private theorem of_safe {F : Type} [Field F] [DecidableEq F] (h2 : (2 : F) ≠ 0) {a b : F} {T : ℕ → ℕ → Pt a b} {u : ℕ} (safe : S.Safe T u)
    {x y : ℕ → ℕ → F} {f : F} (hf : 2 * f = 1) (hxy : ∀ r < 8, ∀ l < 8, Over (S.reg T u (15 * l + r)) f (x r l) (2 * y r l))
    {t : Cols F} (ht : ∀ l < 8, t.Lane x y l) : Rep.jac (S.reg T u (120 + 3 * 3)) t.join.1 t.join.2.1 t.join.2.2 := by
  have add := fun l hl j hj => Schedule.reg_add safe (steps_add l hl j hj) (by omega) (by omega)
  have lane : ∀ l < 8, TreeOk (fun r => S.reg T u (15 * l + r)) ∧ treeSum (fun r => S.reg T u (15 * l + r)) = S.reg T u (15 * l + 14) := by
    intro l hl
    obtain ⟨e0, o0⟩ := add l hl 0 (by decide); obtain ⟨e1, o1⟩ := add l hl 1 (by decide)
    obtain ⟨e2, o2⟩ := add l hl 2 (by decide); obtain ⟨e3, o3⟩ := add l hl 3 (by decide)
    obtain ⟨e4, o4⟩ := add l hl 4 (by decide); obtain ⟨e5, o5⟩ := add l hl 5 (by decide)
    obtain ⟨e6, o6⟩ := add l hl 6 (by decide)
    simp only [Nat.reduceMul, Nat.reduceAdd] at e0 e1 e2 e3 e4 e5 e6 o0 o1 o2 o3 o4 o5 o6
    rw [e4, e5] at e6 o6
    rw [e0, e1] at o4
    rw [e2, e3] at o5
    rw [e0, e1, e2, e3] at e6 o6
    exact ⟨⟨o0, o1, o2, o3, o4, o5, o6⟩, e6.symm⟩
  have acr := fun j hj => Schedule.reg_add safe (steps_across j hj).1 (by have := (steps_across j hj).2; omega) (by have := (steps_across j hj).2; omega)
  obtain ⟨hs, sums⟩ := Cols.correct h2 ht hf (Q := fun l r => S.reg T u (15 * l + r)) (fun l hl r hr => hxy r hr l hl) (fun l hl => (lane l hl).1)
    fun j hj => by rw [(lane j (by omega)).2, (lane _ (by omega)).2]; exact (acr j hj).2
  have col : ∀ j < 4, Over (S.reg T u (across j)) (4 * (t.A 0 * t.A 2)) (t.x (j + 4)) (t.y (j + 4)) := fun j hj => by
    rw [(acr j hj).1, ← (lane j (by omega)).2, ← (lane _ (by omega)).2]; exact sums j hj
  refine Cols.join_correct h2 (R := fun i => S.reg T u (120 + 3 * i)) (A := fun i => -S.reg T u (across (2 - i))) hs (col 3 (by decide))
    (fun i hi => ?_) fun i hi => ?_
  · rw [neg_neg, show 6 - i = 2 - i + 4 by omega]; exact col _ (by omega)
  · obtain ⟨a, c, b⟩ := steps_join i hi
    have take : ∀ {j}, j < 120 + 3 * (i + 1) → ((run T u [] S.steps).take (120 + 3 * (i + 1))).getD j 0 = S.reg T u j := fun h => by
      simp [Schedule.reg, List.getD_eq_getElem?_getD, h]
    obtain ⟨h1, h3⟩ := Schedule.step_spec (T := T) (x := u) b
    replace h3 := h3 safe
    rw [eval_dblAdd, take (by omega), take (by omega), Schedule.reg_neg a c] at h1
    rw [ok_dblAdd_opp, take (by omega), take (by omega), Schedule.reg_neg a c] at h3
    exact ⟨h1, h3.2.2.1, fun e => h3.2.2.2 (h1 ▸ e)⟩

attribute [local irreducible] Cols.join in
/-- STATUS: P-384, IFMA on 512-bit registers, two groups of lanes: for `1 ≤ k < n`, if the lanes read, as `(x / 4, y / 8)`, the multiples of an `H` with
`2 H = G` that the digits of `k + offsetG` name and the vectors satisfy the equations of the lanes, then the join gives Jacobian coordinates of `[k]G` with `Z ≠ 0`. -/
theorem groups_of_points {k : ℕ} (h0 : 1 ≤ k) (hk : k < P384.n) {H : P384.Point} (hH : (2 : ℤ) • H = P384.G) {x y : ℕ → ℕ → P384.F}
    (hxy : ∀ r < 8, ∀ l < 8, IsAff (multipleG (k + offsetG) r l • H) (4 * x r l) (8 * y r l)) {t : Cols P384.F} (ht : ∀ l < 8, t.Lane x y l) :
    Rep.jac (k • P384.G) t.join.1 t.join.2.1 t.join.2.2 := by
  have hS : FixedBase P384 S (.offset offsetG) 2 1 [] := Certified.fixedBase P384 p384_ifma512_zen5_large.certified
  obtain ⟨res, safe⟩ := hS H (fun tab i => (S.tables.getD tab default).entry i • H) hH (fun _ _ _ _ => rfl) k h0 hk
  simp only [Recoding.x, Recoding.neg, sgn, Bool.false_eq_true, ite_false, one_smul, Schedule.result_eq, show S.out = 120 + 3 * 3 from rfl] at res safe
  rw [← res]
  have hf := mul_inv_cancel₀ P384.two_ne_zero'
  generalize (2 : P384.F)⁻¹ = f at hf
  refine of_safe P384.two_ne_zero' (safe List.not_mem_nil) hf (fun r hr l hl => ?_) ht
  rw [Schedule.reg_look (steps_look l hl r hr), looked_eq H _ hr hl]
  exact .of_isAff (hxy r hr l hl) (by linear_combination -(x r l * (2 * f + 1)) * hf) (by linear_combination -(2 * y r l * (4 * f ^ 2 + 2 * f + 1)) * hf)

end NistP.Models.P384Ifma512
