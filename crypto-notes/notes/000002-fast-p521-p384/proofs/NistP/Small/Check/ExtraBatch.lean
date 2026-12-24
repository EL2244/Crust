import NistP.Small.Check.ExtraLift
/-! # Batches, on lists (not trusted: Small/Extra/Batch.lean).  In rows and tables a point is (x, y). -/
namespace NistP.SmallBase

/-- The columns of a strip -/
def stripOf (bits : Nat) : Nat := if bits = 521 then 88 else 96

/-- The tooth at place k in HEADS -/
def toothAt (g k : Nat) : Nat := 7 * (k % g) + [6, 2, 5, 1, 4, 0, 3].getD (k / g) 0

/-- From 7g teeth, table by table, to the U = T6 ± T5 ± T4 ± T3 and the V = T2 ± T1 ± T0 -/
def headLevels (g : Nat) : List Level :=
  let each (v : Nat) := (List.range g).map (7 * · + v)
  let side (k : Nat) := (List.range (4 * g)).map fun i => g * (2 * (i / g) + k) + i % g
  [⟨(each 6 ++ each 2).zip (each 5 ++ each 1), each 4 ++ each 0 ++ each 3⟩, ⟨(List.range (4 * g)).map fun i => (i, 4 * g + i % (2 * g)), List.range' (6 * g) g⟩,
    ⟨(side 0).zipIdx.map fun x => (x.1, 8 * g + x.2 % g), side 1⟩]
/-- The places of U and V for entry e, counted over all tables; V is added if bit 2 is set. -/
def summands (g e : Nat) : Nat × Nat :=
  let j := 7 - e / 8 % 8
  let k := if e % 8 < 4 then e % 8 else 7 - e % 8
  (g * (j / 4 + j / 2 % 2 * 2 + j % 2 * 4) + e / 64, g * (8 + k / 2 + k % 2 * 2) + e / 64)

namespace Ops
variable {α : Type} (A : Ops α)

/-- One chain, whose product so far is l: if u inverts the whole product, the inverses of the hs, and that of l. -/
def unchain (u : α) : α → List α → List α × α
  | _, [] => ([], u)
  | l, h :: r => let t := unchain u (A.mul l h) r; (A.mul l t.2 :: t.1, A.mul t.2 h)

/-- Chain c of run has every run-th element. -/
def strand (run : Nat) (h : List α) (c : Nat) : List α := (List.range (h.length / run - 1)).map fun i => h.getD (run * (i + 1) + c) A.zero
/-- The cofactors of the chains, and the product of all -/
def ends (run : Nat) (h : List α) : List α × α := A.others ((List.range run).map fun c => (A.strand run h c).foldl A.mul (h.getD c A.zero))
/-- All inverses, if i inverts the product -/
def inverses (run : Nat) (h : List α) (i : α) : List α :=
  let s := (List.range run).map fun c => let t := A.unchain (A.mul ((A.ends run h).1.getD c A.zero) i) (h.getD c A.zero) (A.strand run h c); t.2 :: t.1
  (List.range h.length).map fun j => (s.getD (j % run) []).getD (j / run) A.zero

def gaps (ps : List ((α × α) × (α × α))) : List α := ps.map fun p => A.sub p.1.1 p.2.1
def plus (p : (α × α) × (α × α)) (l : α) : α × α :=
  let m := A.mul (A.sub p.2.2 p.1.2) l
  let x := A.sub (A.mul m m) (A.sub (A.dbl p.1.1) (A.sub p.1.1 p.2.1))
  (x, A.sub (A.mul m (A.sub x p.1.1)) p.1.2)
/-- row: the sums, if i inverts the product of the gaps -/
def row (run : Nat) (ps : List ((α × α) × (α × α))) (i : α) : List (α × α) := List.zipWith A.plus ps (A.inverses run (A.gaps ps) i)

/-- What is zero if off is and the teeth (x, 2y) of g tables lie on the curve; b is 4b. -/
def offAll (g : Nat) (b off : α) (ps : List (α × α)) : α :=
  A.sub (A.allZero (7 * g) ((List.range (7 * g)).map (fun k => let p := A.nth ps (toothAt g k); A.sub (A.cubic b p.1) (A.mul p.2 p.2)) ++ [off])) A.zero
/-- The heads (X, N), and twice their F² and F³ -/
def heads (g : Nat) (teeth : List (α × α)) : List (α × α) × (α × α) :=
  let st := (headLevels g).foldl A.next (teeth, [(A.one, A.one)])
  (st.1, A.dbl (A.nth st.2 0).1, A.sub (A.dbl (A.nth st.2 0).2) A.zero)
/-- What is added for n entries from first on -/
def halves (g first n : Nat) (l : List (α × α)) : List ((α × α) × (α × α)) :=
  (List.range' first n).map fun e => (A.nth l (summands g e).1, if e % 8 < 4 then A.neg (A.nth l (summands g e).2) else A.nth l (summands g e).2)
def twiceY (l : List (α × α)) : List (α × α) := l.map fun p => (p.1, A.add p.2 p.2)

end Ops
end NistP.SmallBase
