import NistP.Models.P384Ifma512.BaseModel
import NistP.Formulas.Shipped.Tree8LaneForeignFactor
import NistP.Formulas.Shipped.DaddParabolaMinusEntry10m3s

/-! # The tree and the join of `[k]G` are programs of the formula catalogue -/
namespace NistP.Models.P384Ifma512
open NistP.Formulas

variable {F : Type} [CommRing F]

/-- STATUS: A lane of the tree computes the program `tree-8-lane-foreign-factor`, given the cube `P3` and the factor
`W` that other lanes make. -/
theorem Tree.Lane.formula {t : Tree F} {x y : ℕ → ℕ → F} {l : ℕ} (e : t.Lane x y l)
    (h3 : t.P3 l = t.P l * t.P2 l) :
    tree_8_lane_foreign_factor.prog.eval [x 0 l, y 0 l, x 1 l, y 1 l, x 2 l, y 2 l, x 3 l, y 3 l,
       x 4 l, y 4 l, x 5 l, y 5 l, x 6 l, y 6 l, x 7 l, y 7 l, t.W l] = [t.X l, t.Y l, t.g l] := by
  obtain ⟨X, Y, g, ε⟩ := tree_8_lane_foreign_factor.shape (x 0 l) (y 0 l) (x 1 l) (y 1 l)
    (x 2 l) (y 2 l) (x 3 l) (y 3 l) (x 4 l) (y 4 l) (x 5 l) (y 5 l)
    (x 6 l) (y 6 l) (x 7 l) (y 7 l) (t.W l)
  rw [ε]
  refine tree_8_lane_foreign_factor.lines ε ?_
  clear ε
  intro
    h0 s0 d0 r0 h1 s1 d1 r1 h2 s2 d2 r2 h3 s3 d3 r3 h01 l3 p h23 l2 l0 l1 p2 p3 v0 u0 X0 N0 v1 u1 X1 N1
    v2 u2 X2 N2 v3 u3 X3 N3 H0 H1 P U0 U1 P2 P3 V0 V1 Y0 Y1 M0 M1 h pP C U c2 c3 V
    εh0 εs0 εd0 εr0 εh1 εs1 εd1 εr1 εh2 εs2 εd2 εr2 εh3 εs3 εd3 εr3 εh01 εl3 εp εh23 εl2 εl0 εl1 εp2 εp3
    εv0 εu0 εX0 εN0 εv1 εu1 εX1 εN1 εv2 εu2 εX2 εN2 εv3 εu3 εX3 εN3 εH0 εH1 εP εU0 εU1 εP2 εP3 εV0 εV1
    εY0 εY1 εM0 εM1 εh εpP εg εC εU εc2 εc3 εV εX εY
  obtain rfl : h0 = t.h0 l := by rw [εh0, e.h0]
  obtain rfl : s0 = t.s0 l := by rw [εs0, e.s0]
  obtain rfl : d0 = t.d0 l := by rw [εd0, e.d0]
  obtain rfl : r0 = t.r0 l := by rw [εr0, e.r0]
  obtain rfl : h1 = t.h1 l := by rw [εh1, e.h1]
  obtain rfl : s1 = t.s1 l := by rw [εs1, e.s1]
  obtain rfl : d1 = t.d1 l := by rw [εd1, e.d1]
  obtain rfl : r1 = t.r1 l := by rw [εr1, e.r1]
  obtain rfl : h2 = t.h2 l := by rw [εh2, e.h2]
  obtain rfl : s2 = t.s2 l := by rw [εs2, e.s2]
  obtain rfl : d2 = t.d2 l := by rw [εd2, e.d2]
  obtain rfl : r2 = t.r2 l := by rw [εr2, e.r2]
  obtain rfl : h3 = t.h3 l := by rw [εh3, e.h3]
  obtain rfl : s3 = t.s3 l := by rw [εs3, e.s3]
  obtain rfl : d3 = t.d3 l := by rw [εd3, e.d3]
  obtain rfl : r3 = t.r3 l := by rw [εr3, e.r3]
  obtain rfl : h01 = t.h01 l := by rw [εh01, e.h01]
  obtain rfl : l3 = t.l3 l := by rw [εl3, e.l3]
  obtain rfl : p = t.p l := by rw [εp, e.p]
  obtain rfl : h23 = t.h23 l := by rw [εh23, e.h23]
  obtain rfl : l2 = t.l2 l := by rw [εl2, e.l2]
  obtain rfl : l0 = t.l0 l := by rw [εl0, e.l0]
  obtain rfl : l1 = t.l1 l := by rw [εl1, e.l1]
  obtain rfl : p2 = t.p2 l := by rw [εp2, e.p2]; ring
  obtain rfl : p3 = t.p3 l := by rw [εp3, e.p3]
  obtain rfl : v0 = t.v0 l := by rw [εv0, e.v0]
  obtain rfl : u0 = t.u0 l := by rw [εu0, e.u0]
  obtain rfl : X0 = t.X0 l := by rw [εX0, e.X0]; ring
  obtain rfl : N0 = t.N0 l := by rw [εN0, e.N0, e.w0, e.X0]; ring
  obtain rfl : v1 = t.v1 l := by rw [εv1, e.v1]
  obtain rfl : u1 = t.u1 l := by rw [εu1, e.u1]
  obtain rfl : X1 = t.u1 l * t.u1 l + t.v1 l := by rw [εX1]; ring
  obtain rfl : N1 = t.u1 l * t.w1 l + t.r1 l * t.p3 l := by rw [εN1, e.w1]; ring
  obtain rfl : v2 = t.v2 l := by rw [εv2, e.v2]
  obtain rfl : u2 = t.u2 l := by rw [εu2, e.u2]
  obtain rfl : X2 = t.X2 l := by rw [εX2, e.X2]; ring
  obtain rfl : N2 = t.N2 l := by rw [εN2, e.N2, e.w2, e.X2]; ring
  obtain rfl : v3 = t.v3 l := by rw [εv3, e.v3]
  obtain rfl : u3 = t.u3 l := by rw [εu3, e.u3]
  obtain rfl : X3 = t.u3 l * t.u3 l + t.v3 l := by rw [εX3]; ring
  obtain rfl : N3 = t.u3 l * t.w3 l + t.r3 l * t.p3 l := by rw [εN3, e.w3]; ring
  obtain rfl : H0 = t.H0 l := by rw [εH0, e.H0]; ring
  obtain rfl : H1 = t.H1 l := by rw [εH1, e.H1]; ring
  obtain rfl : P = t.P l := by rw [εP, e.P]
  obtain rfl : U0 = t.U0 l := by rw [εU0, e.U0, e.E0]
  obtain rfl : U1 = t.U1 l := by rw [εU1, e.U1, e.E1]
  obtain rfl : P2 = t.P2 l := by rw [εP2, e.P2, e.PP]; ring
  obtain rfl : P3 = t.P3 l := by rw [εP3, h3]
  obtain rfl : V0 = t.V0 l := by rw [εV0, e.V0, e.S0]; ring
  obtain rfl : V1 = t.V1 l := by rw [εV1, e.V1, e.S1]; ring
  obtain rfl : Y0 = t.Y0 l := by rw [εY0, e.Y0]; ring
  obtain rfl : Y1 = t.U1 l * t.U1 l + t.V1 l := by rw [εY1]; ring
  obtain rfl : M0 = t.M0 l := by rw [εM0, e.M0, e.W0, e.R0, e.Y0]; ring
  obtain rfl : M1 = t.U1 l * t.W1 l + t.R1 l * t.P3 l := by rw [εM1, e.W1, e.R1]; ring
  obtain rfl : h = t.h l := by rw [εh, e.h]; ring
  obtain rfl : pP = t.pP l := by rw [εpP, e.pP]
  obtain rfl : g = t.g l := by rw [εg, e.g]
  obtain rfl : C = t.C l := by rw [εC, e.C]
  obtain rfl : U = t.U l := by rw [εU, e.U, e.e]
  obtain rfl : c2 = t.c2 l := by rw [εc2, e.c2, e.CC]; ring
  obtain rfl : c3 = t.c3 l := by rw [εc3, e.c3]
  obtain rfl : V = t.V l := by rw [εV, e.V, e.s]; ring
  obtain rfl : X = t.X l := by rw [εX, e.X]; ring
  obtain rfl : Y = t.Y l := by rw [εY, e.Y, e.w, e.r, e.X]; ring
  rfl

/-- STATUS: A step of the join is the program `dadd-parabola-minus-entry-10m3s` and one product. -/
theorem joinStep_formula (X Y Z v t : F) : ∃ g, (joinStep X Y Z v t).2.2 = Z * g ∧
    dadd_parabola_minus_entry_10m3s.prog.eval [X, Y, v, t] =
      [(joinStep X Y Z v t).1, (joinStep X Y Z v t).2.1, g] := by
  refine ⟨_, rfl, ?_⟩
  simp only [dadd_parabola_minus_entry_10m3s.prog, Slp.eval, Slp.runLines, Expr.eval, joinStep, List.map,
    List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ, List.cons.injEq, and_true]
  push_cast
  refine ⟨?_, ?_, ?_⟩ <;> ring

end NistP.Models.P384Ifma512
