import NistP.SmallBase.Check.Rows
/-! # One point by windows of six places, on lists -/
namespace NistP.SmallBase

/-- X and N over Z, with U·V − F + N² = 3X² − 3Z⁴ -/
structure Tangent (α : Type) where
  (X N Z U V F : α)

namespace Ops
variable {α : Type} (A : Ops α)

/-- The point p over 1 on the curve with a = −3t -/
def opened (p : α × α) (t : α) : Tangent α := ⟨p.1, p.2, A.one, A.triple p.1, p.1, A.add (A.add (A.add (A.mul p.2 p.2) t) t) t⟩

/-- Minus the double -/
def flip (s : Tangent α) : Tangent α :=
  let g := A.mul s.N s.N
  let L := A.add (A.sub (A.mul s.U s.V) s.F) g
  let b := A.mul g s.X
  let D := A.sub (A.mul L L) (A.triple b)
  let M := A.mul L D
  let N := A.add (A.mul g g) (A.dbl M)
  ⟨A.add D b, N, A.mul s.N s.Z, A.add D N, A.sub (A.add D L) N, M⟩

def flips : Nat → Tangent α → Tangent α
  | 0, s => s
  | k + 1, s => A.flip (flips k s)

/-- The sum with a point over 1 -/
def touch (s : Tangent α) (t : α × α) : Tangent α :=
  let zz := A.mul s.Z s.Z
  let h := A.sub (A.mul t.1 zz) s.X
  let r := A.sub (A.mul (A.mul t.2 s.Z) zz) s.N
  let hh := A.dbl (A.dbl (A.mul h h))
  let J := A.mul hh h
  let W := A.mul hh s.X
  let E := A.sub (A.sub (A.mul r r) J) (A.triple W)
  let F := A.mul E (A.sub J r)
  let N := A.dbl (A.sub (A.mul J (A.add s.N E)) F)
  ⟨A.add E W, N, A.sub (A.sub (A.mul (A.sub s.Z h) (A.sub s.Z h)) zz) (A.mul h h), A.sub E N, A.add (A.sub E r) N, F⟩

/-- The sum of the points ts[j] times 64^j, which are over the F of zz = F², and the square and cube of the factor that its denominator has more -/
def ladder (ts : List (α × α)) (zz : α) : (α × α) × (α × α) :=
  let s := ts.reverse.tail.foldl (fun s t => A.touch (A.flips 6 s) t) (A.opened (A.nth ts.reverse 0) (A.mul zz zz))
  ((s.X, s.N), A.mul s.Z s.Z, A.mul (A.mul s.Z s.Z) s.Z)

/-- sum with a key by windows: all but the lowest climb the ladder, and the lowest joins column 2. -/
def bothWindows (c : Nat) (ps : List (α × α)) (scale : α × α) (ks : List (α × α)) : (α × α) × (α × α) :=
  let t := A.cols c ps
  let r := A.ladder ks.tail scale.1
  let xs := t.1.map (A.raise · scale)
  let l := A.adds false [(A.nth xs 2, A.raise (A.nth ks 0) t.2)] [t.2]
  let z := A.nth l.2.1 0
  let dd := A.mul l.2.2 l.2.2
  let b := A.chainUp true (A.raise r.1 z) r.2 ((xs.map (A.raise · (dd, A.mul dd l.2.2))).set 2 (A.nth l.1 0))
  (b.1, A.raise (A.raise z scale) b.2)

/-- The factor that brings tooth 5 − j over the denominator of all -/
def lift (s : Tangent α) (f : α) : Nat → α
  | 0 => f
  | j + 1 => A.mul (lift s f j) (A.flips (4 - j) s).N

def scaled (q : α × α) (l : α) : α × α := (A.mul q.1 (A.mul l l), A.mul (A.mul q.2 l) (A.mul l l))
def tooth (s : Tangent α) (f : α) (v : Nat) : α × α :=
  let t := ((A.flips v s).X, (A.flips v s).N)
  A.scaled (if v % 2 = 1 then A.neg t else t) (A.lift s f (5 - v))

/-- new_comb by windows: the teeth are 2^v times the point p -/
def windowComb (p : α × α) (f : α) : List (α × α) × (α × α) × (α × α) :=
  let s := A.opened p A.one
  let r := (A.made Plan.six (sixOrder.map (A.tooth s f)) [A.tooth s f 1, A.scaled (A.one, A.one) (A.lift s f 5)]).headD ([], [])
  (r.1, A.nth r.2 0, A.nth r.2 1)

end Ops
end NistP.SmallBase
