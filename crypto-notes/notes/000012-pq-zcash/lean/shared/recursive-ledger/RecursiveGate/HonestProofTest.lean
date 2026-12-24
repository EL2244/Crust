import RecursiveGate.HonestLogExec
import RecursiveGate.HonestCodewords
import RecursiveGate.StoredTableRows
/-! The honest log, the test of one proof: its steps, both trees, g. -/
namespace RecursiveGate
open CompiledCircuits TowerField Leaf LedgerRules.ChainCircuits HonestCodewords
abbrev Km := Dg × List K
variable (E : Array Cx) (find : UInt64 → Nat) (key : Dg) (en : Nat → Bool)
/-- steps, newest first: the state they lead to; all are listed and chained -/
def walkX : List Km → Dg × Bool
  | [] => (key, true)
  | z :: u => let y := walkX u; ((xof fc z.1 z.2 0).1, y.2 && msgOk E find z.1 z.2 && dg z.2 0 = y.1)
def viewX : List Km → List (List K × Km) × List K
  | [] => ([], [])
  | z :: u => let v := viewX u; if en u.length then (v.1 ++ [(v.2 ++ z.2.drop 4, z)], []) else (v.1, v.2 ++ z.2.drop 4)
/-- the first n coin words of a step -/
def cwX (z : Km) (n : Nat) : List K := let B := (Array.range (n / 8 + 2)).map fun j => let y := xof realC z.1 z.2 j; y.1.l ++ y.2.l
  (List.range n).map fun j => let i := if j < 4 then j else j + 4; (B.getD (i / 8) []).getD (i % 8) 0
def us (l : List K) : Us := (l.map (⟨·⟩)).toArray
/-- an honest proof: shape, steps, table, zone and mask, salts, tree keys -/
structure Pf where
  s : RecursiveVerifier.NodeText.Sp
  As : Nat
  en : Nat → Bool
  st : List Km
  (w z sl : ByteArray)
  km : Nat → W4
namespace Pf
variable (p : Pf)
/-- rows of tree 0: zone blocks and mask from z, the table from w -/
def t (a i : Nat) : UInt64 := let l := 2 ^ (8 - p.s.k0); let zb := if p.s.zk then 2 ^ p.s.k0 else 0; let y := i % l + l * a + 256 * (i / l)
  if a < p.s.R then if i / l < zb then wt 208 p.z y else wt 208 p.w (y - 256 * zb) else wu p.z (208 * zb + 3 * i + (a - p.s.R))
def a : Nat := 21 + p.s.nb + 2 * p.s.zk.toNat
def c : Nat := p.a + p.s.k0 + p.s.zk.toNat
def g (i : Nat) : List K × Km := (viewX p.en p.st).1.getD i ([], dg [] 0, [])
def hx : Hx := ⟨us (((p.g 1).1.drop 4).take p.s.nk), us ((List.range (3 * p.s.k0)).map fun j => (cwX (p.g (p.a + j / 3)).2 3).getD (j % 3) 0), us (if p.s.zk then cwX (p.g (p.a + p.s.k0)).2 3 else [1, 0, 0]),
  us (cwX (p.g p.c).2 (2 * (p.s.r + 1))), us ((p.g (p.c + 1)).1.take (p.s.k1 + 1))⟩
def T0 : Tr := let x := p.hx; let P := pts p.s; let T := rows0 p.s p.t; ⟨p.s.t0, p.s.d0, m0 p.s, p.km, lf0 p.s x P (rdS p.sl) T⟩
def T1 : Tr := let F1 := rows1 p.s (fold1 p.s p.hx p.t); let P := pts p.s; ⟨p.s.t1, p.s.d1, p.s.mh + p.s.mm, p.km, lf1 p.s P F1⟩
end Pf
variable (A : Nat → Pf)
def trees (τ : Nat) : Tr := if τ % 2 = 0 then (A (τ / 2)).T0 else (A (τ / 2)).T1
/-- The test of a proof whose trees have the numbers τ, τ + 1 -/
def honP (τ : Nat) (p : Pf) : Bool :=
  (walkX E find key p.st).2 && p.c + 1 < (viewX p.en p.st).1.length && p.s.r < 1000 && gOk p.s p.hx (pts p.s) (rows1 p.s (fold1 p.s p.hx p.t)) p.As &&
  treeOk E find τ p.T0 (dg (p.g 1).1 0) && treeOk E find (τ + 1) p.T1 (dg (p.g p.c).1 0)
def honOk (j : Nat) : Bool := honP E find key (2 * j) (A j)
end RecursiveGate
