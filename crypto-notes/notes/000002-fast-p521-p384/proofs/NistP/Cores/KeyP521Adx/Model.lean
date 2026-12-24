import NistP.Cores.Key.Pairs521
import NistP.Formulas.Over
import NistP.Formulas.Common.Column4Prepared31m8s
import NistP.Formulas.Addition.AddCozLast5m2s
import NistP.Arith.NetSound
import NistP.Models.Common.Chars
/-!
# P-521 on 64-bit words with two carry chains: the sum of a key's rows on field elements

The state after a row holds minus the sum so far over a denominator that has every earlier one as a factor.
-/
namespace NistP.Cores.KeyP521Adx
open NistP.Arith.Net

section
variable {K : Type*} [Field K] [DecidableEq K] {a b : K} {P Q : Pt a b}

theorem neg_sum (h2 : (2 : K) ≠ 0) {f X₁ N₁ X₂ N₂ g e u w X N f' : K} (h₁ : Over P f X₁ N₁) (h₂ : Over Q f X₂ N₂)
    (he : e = (X₁ - X₂) * g) (hu : u = g * (N₁ - N₂)) (hw : w = 4 * e ^ 2 * (X₁ + X₂)) (hX : X = u ^ 2 - w)
    (hN : N = u * (2 * X - w) + 4 * e ^ 2 * e * (N₁ + N₂)) (hf : f' = 2 * e * f) (h0 : f' ≠ 0) : Over (-(P + Q)) f' X N :=
  (Over.chord h2 h₁ h₂ (2 * g) (2 * e) (2 * u) h0 (by rw [hf]; ring) (by rw [he]; ring) (by rw [hu]; ring)
    (by rw [hX, hw]; ring) rfl).1.neg.congr rfl rfl rfl (by rw [hN, hw, hu, he]; ring)

theorem neg_pair (h2 : (2 : K) ≠ 0) {x₁ y₁ x₂ y₂ l f u w X N : K} (h₁ : IsAff P x₁ y₁) (h₂ : IsAff Q x₂ y₂)
    (hf : f = (x₁ - x₂) * l) (hu : u = l * (y₁ - y₂)) (hw : w = f ^ 2 * (x₁ + x₂)) (hX : X = u ^ 2 - w)
    (hN : N = u * (2 * X - w) + f ^ 2 * f * (y₁ + y₂)) (h0 : f ≠ 0) : Over (-(P + Q)) f X N :=
  (Over.chord h2 (f := 1) (X₁ := x₁) (N₁ := 2 * y₁) (X₂ := x₂) (N₂ := 2 * y₂) ⟨_, _, h₁, by ring, by ring⟩ ⟨_, _, h₂, by ring, by ring⟩
    l f (2 * u) h0 (by ring) hf (by rw [hu]; ring) (by rw [hX, hw]; ring) rfl).1.neg.congr rfl rfl rfl
    (by rw [hN, hw, hu, hf]; ring)

theorem turn {f X N : K} (h : Over P f X N) : Over (-P) (-f) X N := by
  obtain ⟨x, y, h, rfl, rfl⟩ := h
  exact ⟨x, -y, h.neg, by ring, by ring⟩

/-- The state for the sum `S`, prepared for a row with the x-coordinates `xa .. xd`. -/
def State (S : Pt a b) (X N F L0 L1 xa xb xc xd : K) : Prop :=
  ∃ z, L0 = (xc - xd) * z ∧ L1 = (xa - xb) * z ∧ F = (xa - xb) * (xc - xd) * z ∧ (F ≠ 0 → Over (-S) F X N)

variable {S P0 P1 P2 P3 : Pt a b} {x0 y0 x1 y1 x2 y2 x3 y3 : K}

/-- The two sums that a row ends with. -/
theorem two_sums (h2 : (2 : K) ≠ 0) {X N F L0 L1 PP PPP c0 w0 XA NA c1 w1 XB NB h0 h1 e W T m0 v0 XU NU m1 v1 XV NV : K}
    (p0 : IsAff P0 x0 y0) (p1 : IsAff P1 x1 y1) (p2 : IsAff P2 x2 y2) (p3 : IsAff P3 x3 y3) (s : State S X N F L0 L1 x0 x1 x2 x3)
    (e1 : PP = F ^ 2) (e2 : PPP = PP * F) (e3 : c0 = L0 * (y0 - y1)) (e4 : w0 = PP * (x0 + x1)) (e5 : XA = c0 ^ 2 - w0)
    (e6 : NA = c0 * (2 * XA - w0) + PPP * (y0 + y1)) (e7 : c1 = L1 * (y2 - y3)) (e8 : w1 = PP * (x2 + x3)) (e9 : XB = c1 ^ 2 - w1)
    (e10 : NB = c1 * (2 * XB - w1) + PPP * (y2 + y3)) (e11 : h0 = XA - X) (e12 : h1 = XB - X) (e13 : e = h0 * h1)
    (e14 : W = 4 * e ^ 2) (e15 : T = W * e) (e16 : m0 = h1 * (NA - N)) (e17 : v0 = W * (XA + X)) (e18 : XU = m0 ^ 2 - v0)
    (e19 : NU = m0 * (2 * XU - v0) + T * (NA + N)) (e20 : m1 = h0 * (NB - N)) (e21 : v1 = W * (XB + X)) (e22 : XV = m1 ^ 2 - v1)
    (e23 : NV = m1 * (2 * XV - v1) + T * (NB + N)) (z : 2 * e * F ≠ 0) :
    Over (S + (P0 + P1)) (2 * e * F) XU NU ∧ Over (S + (P2 + P3)) (2 * e * F) XV NV := by
  obtain ⟨t, l0, l1, f, r⟩ := s
  have f0 : F ≠ 0 := right_ne_zero_of_mul z
  have A := neg_pair h2 p0 p1 (f := F) (by rw [f, l0]; ring) e3 (e1 ▸ e4) e5 (e1 ▸ e2 ▸ e6) f0
  have B := neg_pair h2 p2 p3 (f := F) (by rw [f, l1]; ring) e7 (e1 ▸ e8) e9 (e1 ▸ e2 ▸ e10) f0
  exact ⟨(neg_sum h2 A (r f0) (e11 ▸ e13) e16 (e14 ▸ e17) e18 (e14 ▸ e15 ▸ e19) rfl z).congr (by abel) rfl rfl rfl,
    (neg_sum h2 B (r f0) (by rw [e13, e12, mul_comm]) e20 (e14 ▸ e21) e22 (e14 ▸ e15 ▸ e23) rfl z).congr (by abel) rfl rfl rfl⟩

theorem first_ok (h2 : (2 : K) ≠ 0) {xa xb xc xd G PP PPP c0 w0 XA NA c1 w1 XB NB g q z w k u t X N L0 L1 F : K}
    (p0 : IsAff P0 x0 y0) (p1 : IsAff P1 x1 y1) (p2 : IsAff P2 x2 y2) (p3 : IsAff P3 x3 y3)
    (e0 : G = (x0 - x1) * (x2 - x3)) (e1 : PP = G ^ 2) (e2 : PPP = PP * G) (e3 : c0 = (x2 - x3) * (y0 - y1)) (e4 : w0 = PP * (x0 + x1))
    (e5 : XA = c0 ^ 2 - w0) (e6 : NA = c0 * (2 * XA - w0) + PPP * (y0 + y1)) (e7 : c1 = (x0 - x1) * (y2 - y3)) (e8 : w1 = PP * (x2 + x3))
    (e9 : XB = c1 ^ 2 - w1) (e10 : NB = c1 * (2 * XB - w1) + PPP * (y2 + y3)) (e11 : g = (xa - xb) * (xc - xd)) (e12 : q = (XA - XB) * g)
    (e13 : z = (2 * XB - 2 * XA) * G) (e14 : w = q ^ 2) (e15 : k = w * q) (e16 : u = g * (NA - NB)) (e17 : t = w * (4 * XA + 4 * XB))
    (e18 : X = u ^ 2 - t) (e19 : N = u * (2 * X - t) + k * (4 * NA + 4 * NB)) (e20 : L0 = z * (xc - xd)) (e21 : L1 = z * (xa - xb))
    (e22 : F = z * g) : State (P0 + P1 + P2 + P3) X N F L0 L1 xa xb xc xd := by
  refine ⟨z, by rw [e20]; ring, by rw [e21]; ring, by rw [e22, e11]; ring, fun f0 => ?_⟩
  have f : F = -(2 * q * G) := by rw [e22, e13, e12]; ring
  have z : 2 * q * G ≠ 0 := fun c => f0 (by rw [f, c, neg_zero])
  have g0 : G ≠ 0 := right_ne_zero_of_mul z
  have A := neg_pair h2 p0 p1 e0 e3 (e1 ▸ e4) e5 (e1 ▸ e2 ▸ e6) g0
  have B := neg_pair h2 p2 p3 (f := G) (by rw [e0, mul_comm]) e7 (e1 ▸ e8) e9 (e1 ▸ e2 ▸ e10) g0
  exact (turn (neg_sum h2 A B e12 e16 (by rw [e17, e14]; ring) e18 (by rw [e19, e15, e14]; ring) rfl z)).congr (by abel) f rfl rfl

theorem col_ok (h2 : (2 : K) ≠ 0) {X N F L0 L1 xa xb xc xd X' N' F' L0' L1' Z' : K}
    (p0 : IsAff P0 x0 y0) (p1 : IsAff P1 x1 y1) (p2 : IsAff P2 x2 y2) (p3 : IsAff P3 x3 y3) (s : State S X N F L0 L1 x0 x1 x2 x3)
    (ε : Formulas.column_4_prepared_31m8s.prog.eval [X, N, F, L0, L1, x0, y0, x1, y1, x2, y2, x3, y3, xa - xb, xc - xd] =
      [X', N', F', L0', L1', Z']) : State (S + S + (P0 + P1 + P2 + P3)) X' N' F' L0' L1' xa xb xc xd := by
  refine Formulas.column_4_prepared_31m8s.lines ε fun PP PPP c0 w0 XA NA c1 w1 XB NB h0 h1 e W T m0 v0 XU NU m1 v1 XV NV H dd k q u w
    e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e31 e32 e33 e34 e35 => ?_
  refine ⟨Z', e33, e34, by rw [e35, e33]; ring, fun f0 => ?_⟩
  have f : F' = 2 * k * (2 * e * F) := by rw [e35, e33, e32, e26, e25]; ring
  obtain ⟨U, V⟩ := two_sums h2 p0 p1 p2 p3 s e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23
    (right_ne_zero_of_mul (f ▸ f0))
  exact (neg_sum h2 U V (e24 ▸ e26) e28 (e27 ▸ e29) e30 (e27 ▸ e31) f f0).congr (by abel) rfl rfl rfl

theorem end_ok (h2 : (2 : K) ≠ 0) {f XU NU XV NV g X Y Z : K} (U : f ≠ 0 → Over P f XU NU) (V : f ≠ 0 → Over Q f XV NV) (hg : g = 2 * f)
    (ε : Formulas.add_coz_last_5m2s.prog.eval [XU, NU, XV, NV, g] = [X, Y, Z]) (z : Z ≠ 0) : Rep.jac (P + Q) X Y Z := by
  refine Formulas.add_coz_last_5m2s.lines ε fun h c A u w e1 e2 e3 e4 e5 e6 e7 e8 => ?_
  have f0 : f ≠ 0 := fun k => z (by rw [e8, hg, k]; ring)
  obtain ⟨x, y, p, hx, hy⟩ := (Over.chord h2 (V f0) (U f0) (-2) (2 * h) (2 * c) (X := X) (N := 2 * Y) z (by rw [e8, hg]; ring)
    (by rw [e1]; ring) (by rw [e2]; ring) (by rw [e6, e4, e5, e3]; ring) (by rw [e7, e4, e5, e3, e1]; ring)).1
  exact ⟨x, y, add_comm Q P ▸ p, z, hx, mul_left_cancel₀ h2 (by rw [hy]; ring)⟩

/-! ### Sums that are not exceptional keep the denominator from 0 -/

theorem apart {f X₁ N₁ X₂ N₂ : K} (hf : f ≠ 0) (h₁ : Over P f X₁ N₁) (h₂ : Over Q f X₂ N₂) (h : AddOk P Q) : X₁ - X₂ ≠ 0 :=
  (Over.sub_ne_zero_iff hf h₁ h₂).2 ⟨sub_ne_zero.2 h.ne, h.add_ne⟩

theorem apart_aff (h₁ : IsAff P x0 y0) (h₂ : IsAff Q x1 y1) (h : AddOk P Q) : x0 - x1 ≠ 0 :=
  apart (f := 1) (N₁ := 2 * y0) (N₂ := 2 * y1) one_ne_zero ⟨_, _, h₁, by ring, by ring⟩ ⟨_, _, h₂, by ring, by ring⟩ h

theorem two_sums_nz (h2 : (2 : K) ≠ 0) {X N F L0 L1 PP PPP c0 w0 XA NA c1 w1 XB NB h0 h1 e : K}
    (p0 : IsAff P0 x0 y0) (p1 : IsAff P1 x1 y1) (p2 : IsAff P2 x2 y2) (p3 : IsAff P3 x3 y3) (s : State S X N F L0 L1 x0 x1 x2 x3)
    (e1 : PP = F ^ 2) (e2 : PPP = PP * F) (e3 : c0 = L0 * (y0 - y1)) (e4 : w0 = PP * (x0 + x1)) (e5 : XA = c0 ^ 2 - w0)
    (e6 : NA = c0 * (2 * XA - w0) + PPP * (y0 + y1)) (e7 : c1 = L1 * (y2 - y3)) (e8 : w1 = PP * (x2 + x3)) (e9 : XB = c1 ^ 2 - w1)
    (e10 : NB = c1 * (2 * XB - w1) + PPP * (y2 + y3)) (e11 : h0 = XA - X) (e12 : h1 = XB - X) (e13 : e = h0 * h1)
    (f0 : F ≠ 0) (u : AddOk S (P0 + P1)) (v : AddOk S (P2 + P3)) : 2 * e * F ≠ 0 := by
  obtain ⟨t, l0, l1, f, r⟩ := s
  have A := neg_pair h2 p0 p1 (f := F) (by rw [f, l0]; ring) e3 (e1 ▸ e4) e5 (e1 ▸ e2 ▸ e6) f0
  have B := neg_pair h2 p2 p3 (f := F) (by rw [f, l1]; ring) e7 (e1 ▸ e8) e9 (e1 ▸ e2 ▸ e10) f0
  rw [e13, e11, e12]
  exact mul_ne_zero (mul_ne_zero h2 (mul_ne_zero (apart f0 A (r f0) u.symm.neg_left.neg_right) (apart f0 B (r f0) v.symm.neg_left.neg_right))) f0

theorem first_nz (h2 : (2 : K) ≠ 0) {xa xb xc xd G PP PPP c0 w0 XA NA c1 w1 XB NB g z F : K}
    (p0 : IsAff P0 x0 y0) (p1 : IsAff P1 x1 y1) (p2 : IsAff P2 x2 y2) (p3 : IsAff P3 x3 y3)
    (e0 : G = (x0 - x1) * (x2 - x3)) (e1 : PP = G ^ 2) (e2 : PPP = PP * G) (e3 : c0 = (x2 - x3) * (y0 - y1)) (e4 : w0 = PP * (x0 + x1))
    (e5 : XA = c0 ^ 2 - w0) (e6 : NA = c0 * (2 * XA - w0) + PPP * (y0 + y1)) (e7 : c1 = (x0 - x1) * (y2 - y3)) (e8 : w1 = PP * (x2 + x3))
    (e9 : XB = c1 ^ 2 - w1) (e10 : NB = c1 * (2 * XB - w1) + PPP * (y2 + y3)) (e11 : g = (xa - xb) * (xc - xd))
    (e13 : z = (2 * XB - 2 * XA) * G) (e22 : F = z * g)
    (u : AddOk P0 P1) (v : AddOk P2 P3) (w : AddOk (P0 + P1) (P2 + P3)) (d0 : xa - xb ≠ 0) (d1 : xc - xd ≠ 0) : F ≠ 0 := by
  have g0 : G ≠ 0 := e0 ▸ mul_ne_zero (apart_aff p0 p1 u) (apart_aff p2 p3 v)
  have A := neg_pair h2 p0 p1 e0 e3 (e1 ▸ e4) e5 (e1 ▸ e2 ▸ e6) g0
  have B := neg_pair h2 p2 p3 (f := G) (by rw [e0, mul_comm]) e7 (e1 ▸ e8) e9 (e1 ▸ e2 ▸ e10) g0
  rw [e22, e13, e11, ← mul_sub]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 (apart g0 B A w.symm.neg_left.neg_right)) g0) (mul_ne_zero d0 d1)

theorem col_nz (h2 : (2 : K) ≠ 0) {X N F L0 L1 xa xb xc xd X' N' F' L0' L1' Z' : K}
    (p0 : IsAff P0 x0 y0) (p1 : IsAff P1 x1 y1) (p2 : IsAff P2 x2 y2) (p3 : IsAff P3 x3 y3) (s : State S X N F L0 L1 x0 x1 x2 x3)
    (ε : Formulas.column_4_prepared_31m8s.prog.eval [X, N, F, L0, L1, x0, y0, x1, y1, x2, y2, x3, y3, xa - xb, xc - xd] =
      [X', N', F', L0', L1', Z']) (f0 : F ≠ 0) (a : AddOk S (P0 + P1)) (b : AddOk S (P2 + P3)) (c : AddOk (S + (P0 + P1)) (S + (P2 + P3)))
    (d0 : xa - xb ≠ 0) (d1 : xc - xd ≠ 0) : F' ≠ 0 := by
  refine Formulas.column_4_prepared_31m8s.lines ε fun PP PPP c0 w0 XA NA c1 w1 XB NB h0 h1 e W T m0 v0 XU NU m1 v1 XV NV H dd k q u w
    e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e31 e32 e33 e34 e35 => ?_
  have z := two_sums_nz h2 p0 p1 p2 p3 s e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 f0 a b
  obtain ⟨U, V⟩ := two_sums h2 p0 p1 p2 p3 s e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 z
  rw [show F' = 2 * ((XU - XV) * ((xa - xb) * (xc - xd))) * (2 * e * F) by rw [e35, e33, e32, e24]; ring]
  exact mul_ne_zero (mul_ne_zero h2 (mul_ne_zero (apart z U V c) (mul_ne_zero d0 d1))) z

theorem end_nz (h2 : (2 : K) ≠ 0) {f XU NU XV NV g X Y Z : K} (f0 : f ≠ 0) (U : Over P f XU NU) (V : Over Q f XV NV) (hg : g = 2 * f)
    (ε : Formulas.add_coz_last_5m2s.prog.eval [XU, NU, XV, NV, g] = [X, Y, Z]) (c : AddOk P Q) : Z ≠ 0 := by
  refine Formulas.add_coz_last_5m2s.lines ε fun h c' A u w e1 e2 e3 e4 e5 e6 e7 e8 => ?_
  have d := apart f0 U V c
  have d' := apart f0 V U c.symm
  simp only [e8, e1, hg, ne_eq, mul_eq_zero, not_or]
  tauto

end

/-! ## The steps -/

def Row {C : Curve} (a : List C.F) (o : Nat) (P0 P1 P2 P3 : C.Point) : Prop :=
  IsAff P0 (a.getD o 0) (a.getD (o + 1) 0) ∧ IsAff P1 (a.getD (o + 2) 0) (a.getD (o + 3) 0) ∧
  IsAff P2 (a.getD (o + 4) 0) (a.getD (o + 5) 0) ∧ IsAff P3 (a.getD (o + 6) 0) (a.getD (o + 7) 0)

def Holds {C : Curve} (S : C.Point) (s : List C.F) (xa xb xc xd : C.F) : Prop :=
  State S (s.getD 0 0) (s.getD 1 0) (s.getD 2 0) (s.getD 3 0) (s.getD 4 0) xa xb xc xd

def First {C : Curve} (a b : List C.F) : Prop := ∀ P0 P1 P2 P3, Row a 0 P0 P1 P2 P3 →
  Holds (P0 + P1 + P2 + P3) b (a.getD 8 0) (a.getD 9 0) (a.getD 10 0) (a.getD 11 0) ∧
  (AddOk P0 P1 → AddOk P2 P3 → AddOk (P0 + P1) (P2 + P3) → a.getD 8 0 - a.getD 9 0 ≠ 0 → a.getD 10 0 - a.getD 11 0 ≠ 0 → b.getD 2 0 ≠ 0)

def Col {C : Curve} (a b : List C.F) : Prop := ∀ S P0 P1 P2 P3, Row a 5 P0 P1 P2 P3 →
  Holds S a (a.getD 5 0) (a.getD 7 0) (a.getD 9 0) (a.getD 11 0) →
  Holds (S + S + (P0 + P1 + P2 + P3)) b (a.getD 13 0) (a.getD 14 0) (a.getD 15 0) (a.getD 16 0) ∧
  (a.getD 2 0 ≠ 0 → AddOk S (P0 + P1) → AddOk S (P2 + P3) → AddOk (S + (P0 + P1)) (S + (P2 + P3)) →
    a.getD 13 0 - a.getD 14 0 ≠ 0 → a.getD 15 0 - a.getD 16 0 ≠ 0 → b.getD 2 0 ≠ 0)

def Last {C : Curve} (a b : List C.F) : Prop := ∀ S P0 P1 P2 P3, Row a 5 P0 P1 P2 P3 →
  Holds S a (a.getD 5 0) (a.getD 7 0) (a.getD 9 0) (a.getD 11 0) →
  (b.getD 2 0 ≠ 0 → Rep.jac (S + S + (P0 + P1 + P2 + P3)) (b.getD 0 0) (b.getD 1 0) (b.getD 2 0)) ∧
  (a.getD 2 0 ≠ 0 → AddOk S (P0 + P1) → AddOk S (P2 + P3) → AddOk (S + (P0 + P1)) (S + (P2 + P3)) → b.getD 2 0 ≠ 0)

def vars (s n : Nat) : List Lin := (List.range' s n).map .var
def ahead (r : Nat) : List Lin := [.var (8 * r), .var (8 * r + 2), .var (8 * r + 4), .var (8 * r + 6)]
def colStep (col r : Nat) : FStep := ⟨col, vars (288 + 5 * r) 5 ++ vars (8 * (r + 1)) 8 ++ ahead (r + 2), 288 + 5 * (r + 1), 5⟩

def steps (first col last : Nat) : List FStep :=
  ⟨first, vars 0 8 ++ ahead 1, 288, 5⟩ :: ((List.range 34).map (colStep col) ++ [⟨last, vars 458 5 ++ vars 280 8, 463, 3⟩])

theorem keySum_succ {A : Type} [AddCommGroup A] (c : Nat) (E : Nat → A) : keySum (c + 1) 0 E =
    keySum c 0 E + keySum c 0 E + (E (4 * c) + E (4 * c + 1) + E (4 * c + 2) + E (4 * c + 3)) := by
  have w : ∀ j < 4, keyWeight (c + 1) 0 (4 * c + j) = 1 := fun j h => by
    simp [keyWeight, show (4 * c + j) / 4 = c by omega]
  have d : ((List.range (4 * c)).map fun i => keyWeight (c + 1) 0 i • E i) =
      (List.range (4 * c)).map fun i => keyWeight c 0 i • E i + keyWeight c 0 i • E i :=
    List.map_congr_left fun i h => by
      have := List.mem_range.1 h
      simp only [keyWeight, Nat.zero_testBit, Bool.false_eq_true, ite_false, one_mul]
      rw [show c + 1 - 1 - i / 4 = c - 1 - i / 4 + 1 by omega, pow_succ, mul_two, add_smul]
  have w0 := w 0 (by decide)
  unfold keySum
  rw [show 4 * (c + 1) = 4 * c + 1 + 1 + 1 + 1 by omega]
  simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, d,
    List.sum_map_add, Nat.add_assoc, Nat.reduceAdd, w 1, w 2, w 3, Nat.add_zero, Nat.reduceLT, one_smul, add_zero] at w0 ⊢
  rw [w0, one_smul]; abel

/-- STATUS: P-521 on 64-bit words with two carry chains: steps that act as the three stages say add up the rows of a key, unless Z is 0; on the comb entries that a number in `High` picks for one point it is not. -/
theorem steps_sound {first col last : Nat} {R : Nat → List P521.F → List P521.F → Prop}
    (h1 : ∀ a b, R first a b → First a b) (h2 : ∀ a b, R col a b → Col a b) (h3 : ∀ a b, R last a b → Last a b)
    {a b : List P521.F} (ha : a.length = 288) (h : Rel R (steps first col last) (vars 463 3) a b) : KeyRel P521 key521 0 a b := by
  obtain ⟨v, hv, hs, rfl⟩ := h
  suffices key : ∀ E, KeyIn P521 key521 a E → (((vars 463 3).map (·.eval v)).getD 2 0 ≠ 0 → Rep.jac (keySum key521.cols 0 E)
      (((vars 463 3).map (·.eval v)).getD 0 0) (((vars 463 3).map (·.eval v)).getD 1 0) (((vars 463 3).map (·.eval v)).getD 2 0)) ∧
      (Pairs.Columns 36 E → ((vars 463 3).map (·.eval v)).getD 2 0 ≠ 0) from
    ⟨fun E hE => (key E hE).1, fun P h hP hh hE => (key _ hE).2 (Pairs.columns521 hP hh).1⟩
  intro E hE
  have pt : ∀ i < 144, IsAff (E i) (v (2 * i)) (v (2 * i + 1)) := fun i hi => by
    have := hE i hi
    rw [hv, ha] at this
    simpa [key521, List.getD_eq_getElem?_getD, show 2 * i < 288 by omega, show 2 * i + 1 < 288 by omega] using this
  have row : ∀ r < 36, IsAff (E (4 * r)) (v (8 * r)) (v (8 * r + 1)) ∧ IsAff (E (4 * r + 1)) (v (8 * r + 2)) (v (8 * r + 3)) ∧
      IsAff (E (4 * r + 2)) (v (8 * r + 4)) (v (8 * r + 5)) ∧ IsAff (E (4 * r + 3)) (v (8 * r + 6)) (v (8 * r + 7)) := fun r hr =>
    ⟨by convert pt (4 * r) (by omega) using 2 <;> omega, by convert pt (4 * r + 1) (by omega) using 2 <;> omega,
      by convert pt (4 * r + 2) (by omega) using 2 <;> omega, by convert pt (4 * r + 3) (by omega) using 2 <;> omega⟩
  have dif : Pairs.Columns 36 E → ∀ r < 36, v (8 * r) - v (8 * r + 2) ≠ 0 ∧ v (8 * r + 4) - v (8 * r + 6) ≠ 0 := fun c r hr =>
    ⟨apart_aff (row r hr).1 (row r hr).2.1 (c.left r hr), apart_aff (row r hr).2.2.1 (row r hr).2.2.2 (c.right r hr)⟩
  have st : ∀ r ≤ 34, State (keySum (r + 1) 0 E) (v (288 + 5 * r)) (v (288 + 5 * r + 1)) (v (288 + 5 * r + 2)) (v (288 + 5 * r + 3))
      (v (288 + 5 * r + 4)) (v (8 * (r + 1))) (v (8 * (r + 1) + 2)) (v (8 * (r + 1) + 4)) (v (8 * (r + 1) + 6)) ∧ (Pairs.Columns 36 E → v (288 + 5 * r + 2) ≠ 0) := by
    intro r
    induction r with
    | zero =>
      intro _
      have := h1 _ _ (hs _ List.mem_cons_self) _ _ _ _ (by simpa [Row, vars, ahead, List.range'] using row 0 (by decide))
      rw [keySum_succ]
      refine ⟨by simpa [Holds, vars, ahead, List.range', keySum] using this.1, fun c => ?_⟩
      exact this.2 (c.left 0 (by decide)) (c.right 0 (by decide)) c.first (by simpa [vars, ahead, List.range'] using (dif c 1 (by decide)).1)
        (by simpa [vars, ahead, List.range'] using (dif c 1 (by decide)).2)
    | succ r ih =>
      intro hr
      have := h2 _ _ (hs (colStep col r) (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 (by omega))))))
        _ _ _ _ _ (by simpa [Row, colStep, vars, ahead, List.range', Nat.add_assoc] using row (r + 1) (by omega))
        (by simpa [Holds, colStep, vars, ahead, List.range', Nat.add_assoc] using (ih (by omega)).1)
      rw [keySum_succ]
      refine ⟨by simpa [Holds, colStep, vars, ahead, List.range', Nat.add_assoc] using this.1, fun c => ?_⟩
      have n := c.next (r + 1) (by omega) (by omega)
      simpa [colStep, vars, ahead, List.range', Nat.add_assoc] using this.2 (by simpa [colStep, vars, ahead, List.range', Nat.add_assoc] using (ih (by omega)).2 c)
        n.1 n.2.1 n.2.2 (by simpa [colStep, vars, ahead, List.range', Nat.add_assoc] using (dif c (r + 2) (by omega)).1)
        (by simpa [colStep, vars, ahead, List.range', Nat.add_assoc] using (dif c (r + 2) (by omega)).2)
  have := h3 _ _ (hs ⟨last, vars 458 5 ++ vars 280 8, 463, 3⟩ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)))
    _ _ _ _ _ (by simpa [Row, vars, List.range'] using row 35 (by decide))
    (by simpa [Holds, vars, List.range'] using (st 34 le_rfl).1)
  rw [show key521.cols = 35 + 1 from rfl, keySum_succ]
  refine ⟨fun hz => by simpa [vars, List.range'] using this.1 (by simpa [vars, List.range'] using hz), fun c => ?_⟩
  have n := c.next 35 (by decide) (by decide)
  simpa [vars, List.range'] using this.2 (by simpa [vars, List.range'] using (st 34 le_rfl).2 c) n.1 n.2.1 n.2.2

end NistP.Cores.KeyP521Adx
