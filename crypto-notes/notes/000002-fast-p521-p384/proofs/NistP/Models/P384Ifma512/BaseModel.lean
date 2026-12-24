import NistP.Models.P384Ifma512.BaseDigits
import Mathlib.Algebra.Ring.Defs

/-!
# P-384, IFMA on 512-bit registers, `[k]G`: the computation on field elements

A vector is a function of the lane.  Each lane adds its eight points in a tree of affine additions whose
denominators are not inverted but multiplied into a scale; the last level puts all lanes on one scale.
Horner's rule `R ← 2 R + A` then joins the lanes.
-/
namespace NistP.Models.P384Ifma512

variable {F : Type} [CommRing F]

/-- Lane `l` takes lane `ix[l]`. -/
def perm (v : ℕ → F) (ix : List ℕ) (l : ℕ) : F := v (ix.getD l 0)

/-- Even lanes from `a`, odd lanes from `b`. -/
def blend (a b : ℕ → F) (l : ℕ) : F := if l % 2 = 1 then b l else a l

/-- The vectors of the tree. -/
structure Tree (F : Type) where
  (h0 s0 d0 r0 h1 s1 d1 r1 h2 s2 d2 r2 h3 s3 d3 r3 h01 l3 p h23 l2 l0 l1 p2 p3 v0 u0 v1 u1 v2 u2 v3 u3 X0 w0
   N0 H0 S0 w1 E0 R0 X2 w2 N2 H1 S1 w3 E1 R1 P U0 U1 PP P2 V0 Y0 W0 V1 h s W1 pP g g1 oa ob A pb pa pq B P3 k2
   v W M0 e r C U CC c2 c3 V X w Y : ℕ → F)

/-- The equations of the tree, one for each vector, in lane `l`; `x r l`, `y r l` is the point of round `r`. -/
structure Tree.Lane (t : Tree F) (x y : ℕ → ℕ → F) (l : ℕ) : Prop where
  h0 : t.h0 l = x 0 l - x 1 l
  s0 : t.s0 l = -x 0 l - x 1 l
  d0 : t.d0 l = y 1 l - y 0 l
  r0 : t.r0 l = -y 0 l - y 1 l
  h1 : t.h1 l = x 2 l - x 3 l
  s1 : t.s1 l = -x 2 l - x 3 l
  d1 : t.d1 l = y 3 l - y 2 l
  r1 : t.r1 l = -y 2 l - y 3 l
  h2 : t.h2 l = x 4 l - x 5 l
  s2 : t.s2 l = -x 4 l - x 5 l
  d2 : t.d2 l = y 5 l - y 4 l
  r2 : t.r2 l = -y 4 l - y 5 l
  h3 : t.h3 l = x 6 l - x 7 l
  s3 : t.s3 l = -x 6 l - x 7 l
  d3 : t.d3 l = y 7 l - y 6 l
  r3 : t.r3 l = -y 6 l - y 7 l
  h01 : t.h01 l = t.h0 l * t.h1 l
  l3 : t.l3 l = t.h01 l * t.h2 l
  p : t.p l = t.l3 l * t.h3 l
  h23 : t.h23 l = t.h2 l * t.h3 l
  l2 : t.l2 l = t.h01 l * t.h3 l
  l0 : t.l0 l = t.h23 l * t.h1 l
  l1 : t.l1 l = t.h23 l * t.h0 l
  p2 : t.p2 l = t.p l * t.p l
  p3 : t.p3 l = t.p l * t.p2 l
  v0 : t.v0 l = t.p2 l * t.s0 l
  u0 : t.u0 l = t.l0 l * t.d0 l
  v1 : t.v1 l = t.p2 l * t.s1 l
  u1 : t.u1 l = t.l1 l * t.d1 l
  v2 : t.v2 l = t.p2 l * t.s2 l
  u2 : t.u2 l = t.l2 l * t.d2 l
  v3 : t.v3 l = t.p2 l * t.s3 l
  u3 : t.u3 l = t.l3 l * t.d3 l
  X0 : t.X0 l = t.u0 l * t.u0 l + t.v0 l
  w0 : t.w0 l = 2 * (t.u0 l * t.u0 l) + 3 * t.v0 l
  N0 : t.N0 l = t.u0 l * t.w0 l + t.r0 l * t.p3 l
  H0 : t.H0 l = t.X0 l - t.u1 l * t.u1 l - t.v1 l
  S0 : t.S0 l = -t.X0 l - t.u1 l * t.u1 l - t.v1 l
  w1 : t.w1 l = 2 * (t.u1 l * t.u1 l) + 3 * t.v1 l
  E0 : t.E0 l = t.u1 l * t.w1 l + t.r1 l * t.p3 l - t.N0 l
  R0 : t.R0 l = -(t.u1 l * t.w1 l) - t.r1 l * t.p3 l - t.N0 l
  X2 : t.X2 l = t.u2 l * t.u2 l + t.v2 l
  w2 : t.w2 l = 2 * (t.u2 l * t.u2 l) + 3 * t.v2 l
  N2 : t.N2 l = t.u2 l * t.w2 l + t.r2 l * t.p3 l
  H1 : t.H1 l = t.X2 l - t.u3 l * t.u3 l - t.v3 l
  S1 : t.S1 l = -t.X2 l - t.u3 l * t.u3 l - t.v3 l
  w3 : t.w3 l = 2 * (t.u3 l * t.u3 l) + 3 * t.v3 l
  E1 : t.E1 l = t.u3 l * t.w3 l + t.r3 l * t.p3 l - t.N2 l
  R1 : t.R1 l = -(t.u3 l * t.w3 l) - t.r3 l * t.p3 l - t.N2 l
  P : t.P l = t.H0 l * t.H1 l
  U0 : t.U0 l = t.E0 l * t.H1 l
  U1 : t.U1 l = t.E1 l * t.H0 l
  PP : t.PP l = t.P l * t.P l
  P2 : t.P2 l = 4 * t.PP l
  V0 : t.V0 l = t.S0 l * t.P2 l
  Y0 : t.Y0 l = t.U0 l * t.U0 l + t.V0 l
  W0 : t.W0 l = 2 * (t.U0 l * t.U0 l) + 3 * t.V0 l
  V1 : t.V1 l = t.S1 l * t.P2 l
  h : t.h l = t.Y0 l - t.U1 l * t.U1 l - t.V1 l
  s : t.s l = -t.Y0 l - t.U1 l * t.U1 l - t.V1 l
  W1 : t.W1 l = 2 * (t.U1 l * t.U1 l) + 3 * t.V1 l
  pP : t.pP l = t.p l * t.P l
  g : t.g l = t.pP l * t.h l
  g1 : t.g1 l = perm t.g [1, 0, 3, 2, 5, 4, 7, 6] l
  oa : t.oa l = blend t.g t.P l
  ob : t.ob l = blend t.g1 t.P2 l
  A : t.A l = t.oa l * t.ob l
  pb : t.pb l = perm t.A [2, 2, 0, 0, 6, 6, 4, 4] l
  pa : t.pa l = blend t.P (perm t.A [0, 0, 2, 2, 4, 4, 6, 6]) l
  pq : t.pq l = blend t.P2 t.pb l
  B : t.B l = t.pa l * t.pq l
  P3 : t.P3 l = blend t.B t.A l
  k2 : t.k2 l = perm t.B [5, 5, 5, 5, 1, 1, 1, 1] l
  v : t.v l = t.pb l * t.k2 l
  W : t.W l = t.g1 l * t.v l
  M0 : t.M0 l = t.U0 l * t.W0 l + t.R0 l * t.P3 l
  e : t.e l = t.U1 l * t.W1 l + t.R1 l * t.P3 l - t.M0 l
  r : t.r l = -(t.U1 l * t.W1 l) - t.R1 l * t.P3 l - t.M0 l
  C : t.C l = t.W l * t.h l
  U : t.U l = t.W l * t.e l
  CC : t.CC l = t.C l * t.C l
  c2 : t.c2 l = 4 * t.CC l
  c3 : t.c3 l = t.C l * t.c2 l
  V : t.V l = t.s l * t.c2 l
  X : t.X l = t.U l * t.U l + t.V l
  w : t.w l = 2 * (t.U l * t.U l) + 3 * t.V l
  Y : t.Y l = t.U l * t.w l + t.r l * t.c3 l

/-- The tree as a function. -/
def tree (x y : ℕ → ℕ → F) : Tree F :=
  let h0 := fun l => x 0 l - x 1 l
  let s0 := fun l => -x 0 l - x 1 l
  let d0 := fun l => y 1 l - y 0 l
  let r0 := fun l => -y 0 l - y 1 l
  let h1 := fun l => x 2 l - x 3 l
  let s1 := fun l => -x 2 l - x 3 l
  let d1 := fun l => y 3 l - y 2 l
  let r1 := fun l => -y 2 l - y 3 l
  let h2 := fun l => x 4 l - x 5 l
  let s2 := fun l => -x 4 l - x 5 l
  let d2 := fun l => y 5 l - y 4 l
  let r2 := fun l => -y 4 l - y 5 l
  let h3 := fun l => x 6 l - x 7 l
  let s3 := fun l => -x 6 l - x 7 l
  let d3 := fun l => y 7 l - y 6 l
  let r3 := fun l => -y 6 l - y 7 l
  let h01 := fun l => h0 l * h1 l
  let l3 := fun l => h01 l * h2 l
  let p := fun l => l3 l * h3 l
  let h23 := fun l => h2 l * h3 l
  let l2 := fun l => h01 l * h3 l
  let l0 := fun l => h23 l * h1 l
  let l1 := fun l => h23 l * h0 l
  let p2 := fun l => p l * p l
  let p3 := fun l => p l * p2 l
  let v0 := fun l => p2 l * s0 l
  let u0 := fun l => l0 l * d0 l
  let v1 := fun l => p2 l * s1 l
  let u1 := fun l => l1 l * d1 l
  let v2 := fun l => p2 l * s2 l
  let u2 := fun l => l2 l * d2 l
  let v3 := fun l => p2 l * s3 l
  let u3 := fun l => l3 l * d3 l
  let X0 := fun l => u0 l * u0 l + v0 l
  let w0 := fun l => 2 * (u0 l * u0 l) + 3 * v0 l
  let N0 := fun l => u0 l * w0 l + r0 l * p3 l
  let H0 := fun l => X0 l - u1 l * u1 l - v1 l
  let S0 := fun l => -X0 l - u1 l * u1 l - v1 l
  let w1 := fun l => 2 * (u1 l * u1 l) + 3 * v1 l
  let E0 := fun l => u1 l * w1 l + r1 l * p3 l - N0 l
  let R0 := fun l => -(u1 l * w1 l) - r1 l * p3 l - N0 l
  let X2 := fun l => u2 l * u2 l + v2 l
  let w2 := fun l => 2 * (u2 l * u2 l) + 3 * v2 l
  let N2 := fun l => u2 l * w2 l + r2 l * p3 l
  let H1 := fun l => X2 l - u3 l * u3 l - v3 l
  let S1 := fun l => -X2 l - u3 l * u3 l - v3 l
  let w3 := fun l => 2 * (u3 l * u3 l) + 3 * v3 l
  let E1 := fun l => u3 l * w3 l + r3 l * p3 l - N2 l
  let R1 := fun l => -(u3 l * w3 l) - r3 l * p3 l - N2 l
  let P := fun l => H0 l * H1 l
  let U0 := fun l => E0 l * H1 l
  let U1 := fun l => E1 l * H0 l
  let PP := fun l => P l * P l
  let P2 := fun l => 4 * PP l
  let V0 := fun l => S0 l * P2 l
  let Y0 := fun l => U0 l * U0 l + V0 l
  let W0 := fun l => 2 * (U0 l * U0 l) + 3 * V0 l
  let V1 := fun l => S1 l * P2 l
  let h := fun l => Y0 l - U1 l * U1 l - V1 l
  let s := fun l => -Y0 l - U1 l * U1 l - V1 l
  let W1 := fun l => 2 * (U1 l * U1 l) + 3 * V1 l
  let pP := fun l => p l * P l
  let g := fun l => pP l * h l
  let g1 := fun l => perm g [1, 0, 3, 2, 5, 4, 7, 6] l
  let oa := fun l => blend g P l
  let ob := fun l => blend g1 P2 l
  let A := fun l => oa l * ob l
  let pb := fun l => perm A [2, 2, 0, 0, 6, 6, 4, 4] l
  let pa := fun l => blend P (perm A [0, 0, 2, 2, 4, 4, 6, 6]) l
  let pq := fun l => blend P2 pb l
  let B := fun l => pa l * pq l
  let P3 := fun l => blend B A l
  let k2 := fun l => perm B [5, 5, 5, 5, 1, 1, 1, 1] l
  let v := fun l => pb l * k2 l
  let W := fun l => g1 l * v l
  let M0 := fun l => U0 l * W0 l + R0 l * P3 l
  let e := fun l => U1 l * W1 l + R1 l * P3 l - M0 l
  let r := fun l => -(U1 l * W1 l) - R1 l * P3 l - M0 l
  let C := fun l => W l * h l
  let U := fun l => W l * e l
  let CC := fun l => C l * C l
  let c2 := fun l => 4 * CC l
  let c3 := fun l => C l * c2 l
  let V := fun l => s l * c2 l
  let X := fun l => U l * U l + V l
  let w := fun l => 2 * (U l * U l) + 3 * V l
  let Y := fun l => U l * w l + r l * c3 l
  ⟨h0, s0, d0, r0, h1, s1, d1, r1, h2, s2, d2, r2, h3, s3, d3, r3, h01, l3, p, h23, l2, l0, l1, p2, p3, v0,
   u0, v1, u1, v2, u2, v3, u3, X0, w0, N0, H0, S0, w1, E0, R0, X2, w2, N2, H1, S1, w3, E1, R1, P, U0, U1, PP,
   P2, V0, Y0, W0, V1, h, s, W1, pP, g, g1, oa, ob, A, pb, pa, pq, B, P3, k2, v, W, M0, e, r, C, U, CC, c2,
   c3, V, X, w, Y⟩

theorem tree_lane (x y : ℕ → ℕ → F) (l : ℕ) : (tree x y).Lane x y l :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl⟩

/-- One step `2 R + A` of the final combination: `R = (X, Y, Z)` with `Y` twice the y-coordinate, and `-A = (v, t)` over
the same denominator. -/
def joinStep (X Y Z v t : F) : F × F × F :=
  let a := X - v
  let q := Y + t
  let w := 2 * X + v
  let b := 4 * (a * a)
  let g := q * q - b * w
  let e := a * Y
  let f := e * b
  let K := f + q * g
  let L := 2 * Y * (K + f) - g * g
  (4 * e * K + v * (g * g), 2 * K * L + t * (g * g * g), Z * g)

/-- The state after `i` steps: lanes `7, 6, .., 7 - i` are joined. -/
def joinState (x y : ℕ → F) : ℕ → F × F × F
  | 0 => (x 7, y 7, 1)
  | i + 1 =>
    let s := joinState x y i
    joinStep s.1 s.2.1 s.2.2 (x (6 - i) * (s.2.2 * s.2.2)) (y (6 - i) * (s.2.2 * s.2.2 * s.2.2))

/-- The join as a relation between successive states. -/
theorem joinState_eq {x y : ℕ → F} {st : ℕ → F × F × F} {v t : ℕ → F} (h0 : st 0 = (x 7, y 7, 1))
    (hv : ∀ i < 7, v i = x (6 - i) * ((st i).2.2 * (st i).2.2))
    (ht : ∀ i < 7, t i = y (6 - i) * ((st i).2.2 * (st i).2.2 * (st i).2.2))
    (hs : ∀ i < 7, st (i + 1) = joinStep (st i).1 (st i).2.1 (st i).2.2 (v i) (t i)) :
    ∀ i ≤ 7, joinState x y i = st i
  | 0, _ => h0.symm
  | i + 1, h => by rw [joinState, joinState_eq h0 hv ht hs i (by omega), hs i h, hv i h, ht i h]

/-- Jacobian coordinates on the given curve. -/
def join (x y k2 : ℕ → F) : F × F × F :=
  let s := joinState x y 7
  (4 * s.1, 4 * s.2.1, 8 * k2 0 * k2 4 * s.2.2)

/-- The whole core, for the stored tables `tx`, `ty` (table, entry). -/
def coreBase (tx ty : ℕ → ℕ → F) (k : ℕ) : F × F × F :=
  let u := k + offset
  let x := fun r l => tx (tableOf u r l) (combEntry u r l)
  let y := fun r l => let y := ty (tableOf u r l) (combEntry u r l); if negate u r l then -y else y
  let t := tree x y
  join t.X t.Y t.k2

end NistP.Models.P384Ifma512
