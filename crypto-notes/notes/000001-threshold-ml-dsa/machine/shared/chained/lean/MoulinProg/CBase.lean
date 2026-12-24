import MoulinProg.CDef
import MoulinProg.LStream
import MoulinProg.LExt
import MoulinProg.LFft
import MoulinProg.LGauss
import MoulinProg.CPackCode
/-! Rows of products, rows of elements, and the states of the checks. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)
noncomputable section

/-- The first n rows of a, and n rows of 64 bytes from place o on, are the elements f. -/
def RowsE (a : Vec) (n : Nat) (f : Nat → EP) : Prop := 8 * n ≤ a.size ∧ ∀ z, z < 8 * n → rd a z = (XP.coord (f (z / 8)) (z % 8)).val
def WE (a : Vec) (o n : Nat) (f : Nat → EP) : Prop := W8 a o (8 * n) fun z => XP.coord (f (z / 8)) (z % 8)
/-- b is a string of bytes that is a outside the places with p. -/
structure But (p : Nat → Prop) (a b : Vec) : Prop where
  size : b.size = a.size
  bnd : Bnd b 256
  same : ∀ n, ¬ p n → rd b n = rd a n
def Ico (lo hi n : Nat) : Prop := lo ≤ n ∧ n < hi
def scE : EP := XP.emb (sc Fields.P)
/-- The numbers of the relations of all products, for segments (relations, products of each) after b relations. -/
def segRows : List (Nat × Nat) → Nat → List Nat
  | [], _ => []
  | s :: l, b => (List.range s.1).flatMap (fun r => List.replicate s.2 (b + r + 1)) ++ segRows l (b + s.1)
/-- q holds the segments l. -/
structure SegOk (q : Vec) (l : List (Nat × Nat)) : Prop where
  size : q.size = 128
  cnt : rd q 12 ≤ l.length
  prods : rd q 13 = (segRows l 0).length
  rels : rd q 14 = (l.map (·.1)).sum
  first : 0 < rd q 12 → rd q 16 = 0
  none : rd q 12 = 0 → rd q 13 = 0
  step : ∀ s, s < rd q 12 → 1 ≤ rd q (80 + s) ∧ rd q (16 + s) < rd q 13 ∧ rd q (48 + s) ≤ rd q 14 ∧
    (s + 1 < rd q 12 → rd q (16 + s) < rd q (16 + (s + 1))) ∧
    ∀ t, rd q (16 + s) ≤ t → t < (if s + 1 < rd q 12 then rd q (16 + (s + 1)) else rd q 13) →
      (segRows l 0).getD t 0 = rd q (48 + s) + (t - rd q (16 + s)) / rd q (80 + s) + 1

/-- A row: n products (u, v) of the relations w0 + ι t, a tail of nt pairs (tx, ty), and the sizes of the folds. -/
structure RowD where
  (n nt w0 m : Nat)
  ι : Nat → Nat
  (u v : Nat → FP)
  (tx ty : Nat → EP)
def RowD.x (D : RowD) (γ : EP) (t : Nat) : EP :=
  if t < D.n then γ ^ (D.w0 + D.ι t) * XP.emb (D.u t) else if t < D.n + D.nt then D.tx (t - D.n) else 0
def RowD.y (D : RowD) (t : Nat) : EP := if t < D.n then XP.emb (D.v t) else if t < D.n + D.nt then D.ty (t - D.n) else 0
structure RowOk (D : RowD) (sx tl q : Vec) : Prop where
  bnd : Bnd sx 256
  small : sx.size < 2 ^ 40
  par : rd q 7 = D.n ∧ rd q 8 = D.w0 ∧ rd q 9 = D.nt ∧ rd q 11 = D.m
  sizes : 1 ≤ D.m ∧ D.m ≤ 2559 ∧ D.n + D.nt ≤ 972 * D.m ∧ D.nt ≤ 130 ∧ D.w0 < 2 ^ 30
  seg : ∃ l, SegOk q l ∧ l.length ≤ 32 ∧ (l.map (·.1)).sum < 2 ^ 30 ∧ (segRows l 0).length = D.n ∧ ∀ t, t < D.n → D.ι t = (segRows l 0).getD t 0
  head : rd q 1 ≤ D.n ∧ if rd q 0 = 1 then W8 sx (rd q 2) (rd q 1) D.u ∧ ∀ t, t < rd q 1 → D.v t = D.u t
    else ∃ r a ρ ρ', rd q 1 = 2 * r ∧ (0 < r → W8 sx (rd q 2) r a ∧ W8 sx (rd q 3) r ρ ∧ W8 sx (rd q 4) r ρ') ∧ ∀ h, h < r →
      D.u (2 * h) = a h - ρ h ∧ D.v (2 * h) = a h + ρ h ∧ D.u (2 * h + 1) = ρ' h ∧ D.v (2 * h + 1) = ρ h
  rest : W8 sx (rd q 5) (D.n - rd q 1) (fun t => D.u (rd q 1 + t)) ∧ W8 sx (rd q 6) (D.n - rd q 1) fun t => D.v (rd q 1 + t)
  tail : tl.size = 2080 ∧ ∀ r, r < D.nt → IsE XP (slice tl (16 * r) 8) (D.tx r) ∧ IsE XP (slice tl (16 * r + 8) 8) (D.ty r)
/-- g is the matrix of b. -/
def IsG (g : Vec) (b : EP) : Prop := g.size = 128 ∧ ∀ a c, a < 8 → c < 8 →
  rd g (8 * a + c) = (XP.coord b ((8 + c - a) % 8)).val % 2 ^ 22 * (if c < a then 17 else 1) ∧
  rd g (64 + 8 * a + c) = (XP.coord b ((8 + c - a) % 8)).val / 2 ^ 22 * (if c < a then 17 else 1)
/-- The same on words, for a public b. -/
def IsW (g : Vec) (b : EP) : Prop := g.size = 128 ∧ ∀ a c i, a < 8 → c < 8 → i < 2 → rd g (16 * c + 2 * a + i) < 16291530649 ∧
  (nat (rd g (16 * c + 2 * a + i)) : FP) * sc Fields.P = XP.coord b ((8 + c - a) % 8) * nat (if c < a then 17 else 1) * nat (2 ^ (22 + 17 * i))
/-- The points of the first fold, the inner product at a point of it, and point i of the sums of the second fold. -/
def ptF (j : Nat) : FP := zetaL ^ if j < 972 then 2 * j else 2 * (j - 972) + 1
def ip1 (m : Nat) (x y : Nat → EP) (ε : EP) : EP := lsum (List.range m) fun e => (trueFold m).f1 x ε e * (trueFold m).f1 y ε e
def natE (k : Nat) : EP := XP.emb (nat k)
def pt2 (i : Nat) : EP := natE (if i = 0 then 0 else i + 1)
def thru (m : Nat) (f : Nat → EP) (ε : EP) : EP := interp natE (List.range (m + 1)) f ε
/-- The room that the messages of a check need. -/
def chkMsg (m : Nat) : Nat := 72 * 972 + 72 * m + 400
/-- The place of the vectors after the first fold. -/
def vAt (oc m : Nat) : Nat := oc + 64 * (1944 + 2 * m + 2)
def ext0 (a : EP) (f : Nat → EP) (j : Nat) : EP := if j = 0 then a else f (j - 1)
def sumE (c : Common) (j : Nat) : EP := eltAt XP (c.sum.p.getD · 0) (8 * j)

/-- The state of the check of a key generation after the common parts cs. -/
structure CkK (R : Par) (i : Place) (f : OffK) (s : Val → FP) (cs : List Common) (px sx : Vec) : Prop where
  coin : R.k < cs.length → WE px f.pc 1 (fun _ => R.coinAt cs R.k) ∧ W4 px (f.pc + 64) 16 (MM.XQ.coord (R.coinQ cs))
  h1 : i ∈ R.D → cs.length = R.k + 2 →
    WE sx (f.oc + 64) (1944 - 2) fun j => R.layout.elt (3 + j) s + sumE (cs.getD (R.k + 1) .nil) j
  vec : i ∈ R.D → R.k + 3 ≤ cs.length → cs.length ≤ R.k + 4 →
    let L := R.layout; let lg := R.log (cs.take R.k); let γ := R.coinAt cs R.k; let γ' := R.coinAt cs (R.k + 2)
    let v := vAt f.oc R.M2
    WE sx v (R.M2 + 1) (ext0 (L.elt L.ex0 s) fun p => L.fold1 (L.xv lg γ s) p γ') ∧
    WE sx (v + 64 * (R.M2 + 1)) (R.M2 + 1) (ext0 (L.elt L.ey0 s) fun p => L.fold1 (L.yv lg s) p γ') ∧
    WE sx (v + 256 * (R.M2 + 1)) 1 fun _ => L.z1 lg γ (R.s2 cs) γ' s
  h2 : i ∈ R.D → cs.length = R.k + 4 →
    WE sx f.oc 1 (fun _ => R.layout.elt (R.layout.m2 0) s + R.s4 cs 0) ∧
    WE sx (f.oc + 128) (2 * R.M2 - 1) fun j => R.layout.elt (R.layout.m2 (j + 2)) s + R.s4 cs (j + 2)
/-- The state of the check of a packed batch. -/
structure CkP (R : Par) (i : Place) (f : OffP) (a b : Nat → FP) (cs : List Common) (px sx : Vec) : Prop where
  coin : 10 < cs.length → WE px f.pc 2 (fun e => R.pCoin cs 10 e) ∧ W4 px (f.pc + 128) 16 (MM.XQ.coord (R.pCoinQ cs)) ∧ R.pCoin cs 10 1 ≠ 0
  h1 : i ∈ R.S → cs.length = 12 → WE sx (f.oc + 64) (2 * R.task.M1 - 2) fun j =>
    ((R.lay cs).P.h1 (j + 1)).fn (Par.upE b) (XP.emb (ptP i)) + (R.lay cs).s1 (j + 1)
  vec : 13 ≤ cs.length → cs.length ≤ 14 →
    let L := R.lay cs; let x := XP.emb (ptP i); let A := Par.upE a; let B := Par.upE b; let lg := L.P.log A B
    let m := R.task.M2; let v := vAt f.oc m
    WE sx v (m + 1) (ext0 (L.P.x0.fn A x) (L.Φ.f1 (Packed.ent1 (lg.first L.γ L.ς) x) L.γ1)) ∧
    WE sx (v + 64 * (m + 1)) (m + 1) (ext0 (L.P.y0.fn A x) (L.Φ.f1 (Packed.ent2 (lg.first L.γ L.ς) x) L.γ1)) ∧
    (i ∈ R.S → WE sx (v + 128 * (m + 1)) (m + 1) (ext0 (L.P.x0'.fn B x) (L.Φ.f1 (Packed.ent1 (lg.second L.γ) x) L.γ1)) ∧
      WE sx (v + 192 * (m + 1)) (m + 1) (ext0 (L.P.y0'.fn B x) (L.Φ.f1 (Packed.ent2 (lg.second L.γ) x) L.γ1)) ∧
      WE sx (v + 256 * (m + 1)) 1 fun _ => L.Φ.z1 (lg.target L.γ L.ς x) (fun j => (L.P.h1 j).fn B x + L.s1 j) L.γ1)
  h2 : i ∈ R.S → cs.length = 14 →
    let L := R.lay cs; let x := XP.emb (ptP i)
    WE sx f.oc 1 (fun _ => (L.P.h2 0).fn (Par.upE b) x + L.s2 0) ∧
    WE sx (f.oc + 128) (2 * R.task.M2 - 1) fun j => (L.P.h2 (j + 2)).fn (Par.upE b) x + L.s2 (j + 2)
end
end Threshold.JPf
