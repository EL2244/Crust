/-!
# The computations of a comb, on lists

Over any type with the five operations.
A point is a pair `(X, N)`; `z` is the pair of the square and the cube of a denominator.
-/
namespace NistP.SmallBase

structure Ops (α : Type) where
  zero : α
  one : α
  add : α → α → α
  sub : α → α → α
  mul : α → α → α

/-- A state in the slope plane, with `w = e + t`. -/
structure Plane (α : Type) where
  e : α
  t : α
  w : α
  σ : α
  η : α

structure Shape where
  columns : Nat
  teeth : Nat
  count : Nat
  join : Nat := 0      -- sums begin at the start 2P (0) or at the top column (1), or take each column as two sums (2)
  shift : Nat := 0      -- if not zero, the last tooth is 2^shift
  deriving DecidableEq, Repr

/-- The tables for the start -/
def Shape.starts (s : Shape) : Nat := if s.join = 0 then 1 else 0
/-- Tooth v is 2 to this power. -/
def Shape.tooth (s : Shape) (v : Nat) : Nat := if s.shift ≠ 0 ∧ v + 1 = s.teeth then s.shift else s.columns * v

def Shape.first (s : Shape) (m : Nat) : Nat := m * s.teeth / s.count

/-- The bits of `u` at the bit positions `columns · v + j`, for `t` teeth `v` from `lo` on. -/
def Shape.index (s : Shape) (u j : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | lo, t + 1 => (u.testBit (s.columns * lo + j)).toNat + 2 * s.index u j (lo + 1) t

/-- Twice the number of the entry of table `m` for column `j`, plus 1 if it is negated. -/
def Shape.digit (s : Shape) (u m j : Nat) : Nat :=
  let t := s.first (m + 1) - s.first m - 1
  let low := s.index u j (s.first m) t
  let top := u.testBit (s.columns * (s.first m + t) + j)
  2 * (if top then low else 2 ^ t - 1 - low) + (top == (j + 1 == s.columns)).toNat

namespace Ops
variable {α : Type} (A : Ops α)

def cofactors (h : List α) : List α × α :=
  if 3 ≤ h.length then
    let k := h.length / 2
    let rest := h.length - k
    let lo := h.take k
    let hi := h.drop rest
    let r := cofactors (List.zipWith A.mul lo hi ++ (h.take rest).drop k)
    (List.zipWith A.mul (r.1.take k) hi ++ r.1.drop k ++ List.zipWith A.mul (r.1.take k) lo, r.2)
  else match h with
    | [a, b] => ([b, a], A.mul a b)
    | _ => ([], A.zero)
termination_by h.length
decreasing_by simp only [List.length_append, List.length_zipWith, List.length_take, List.length_drop]; omega

/-- One sum, from its slope `m` and the sums `s` of its operands' coordinates. -/
def chord (w c m : α) (s : α × α) : α × α :=
  let ws := A.mul s.1 w
  let x := A.sub (A.mul m m) ws
  (x, A.add (A.mul m (A.add (A.sub x ws) x)) (A.mul s.2 c))

/-- The slopes' numerators and the product of the differences. -/
def slopes (h e : List α) : List α × α :=
  match h with
  | [q] => (e, q)
  | _ => let r := A.cofactors h; (List.zipWith A.mul e r.1, r.2)

/-- `level` for one group: the sums, and Q. -/
def sums (p q : List (α × α)) : List (α × α) × α :=
  let r := A.slopes (List.zipWith (fun a b => A.sub b.1 a.1) p q) (List.zipWith (fun a b => A.sub b.2 a.2) p q)
  let d := A.add r.2 r.2
  let w := A.mul d d
  (List.zipWith (A.chord w (A.mul w r.2)) r.1 (List.zipWith (fun a b => (A.add a.1 b.1, A.add a.2 b.2)) p q), r.2)

/-- `level` with `z`. -/
def level (p q : List (α × α)) (z : α × α) : List (α × α) × (α × α) :=
  let r := A.sums p q
  let d := A.add r.2 r.2
  let w := A.mul d d
  (r.1, A.mul z.1 w, A.mul (A.add z.2 z.2) (A.mul w r.2))

/-- The points over the product F, and `(F², F³)`. -/
def common (ps : List (α × α)) (zs : List α) : List (α × α) × (α × α) :=
  let r := A.cofactors zs
  let qq := A.mul r.2 r.2
  (List.zipWith (fun p l => let ll := A.mul l l; (A.mul p.1 ll, A.mul p.2 (A.mul ll l))) ps r.1, qq, A.mul r.2 qq)

/-- The three parts of `teeth`; `k3` and `k216` hold 3 and 216. -/
def enter (k3 x n : α) : Plane α :=
  let l := A.mul (A.sub (A.mul x x) A.one) k3
  let g := A.mul n n
  let d := A.sub (A.mul (A.mul g x) k3) (A.mul l l)
  let m := A.add (A.mul l d) (A.mul l d)
  let r := A.sub m (A.mul g g)
  let t := A.mul r r
  let σ := A.mul (A.mul d d) d
  let w := A.sub (A.sub (A.mul m r) σ) t
  ⟨A.sub w t, t, w, σ, A.mul n r⟩

def double (p : Plane α) : Plane α :=
  let g := A.mul p.σ p.e
  let f := A.sub g (A.mul p.w p.w)
  let t := A.mul f f
  let σ := A.mul g (A.mul p.e p.e)
  let w := A.sub (A.mul (A.mul p.t p.t) f) σ
  ⟨A.sub w t, t, w, σ, A.mul p.η f⟩

def leave (k3 k216 : α) (p : Plane α) : (α × α) × α :=
  let s := A.add (A.add p.σ p.e) p.t
  let l := A.add s p.t
  let v := A.mul p.t p.σ
  let z := A.mul (A.mul (A.mul p.η p.η) (A.mul p.σ p.η)) k216
  let n := A.mul (A.mul s v) k216
  let x := A.mul (A.add (A.add (A.add v v) (A.add v v)) (A.mul l l)) k3
  ((A.mul x (A.sub (A.mul x x) (A.mul l n)), A.mul n (A.mul z z)), z)

def doubles : Nat → Plane α → Plane α
  | 0, p => p
  | k + 1, p => doubles k (A.double p)

def chain (columns : Nat) : Nat → Plane α → List (Plane α)
  | 0, _ => []
  | t + 1, p => p :: chain columns t (A.doubles columns p)

/-- A point rescaled by the square and the cube of a factor. -/
def raise (p z : α × α) : α × α := (A.mul p.1 z.1, A.mul p.2 z.2)

/-- The teeth over one denominator (the first part of `newComb`). -/
def teeth (k3 k216 : α) (s : Shape) (x y : α) : List (α × α) × (α × α) :=
  let ts := (A.chain s.columns s.teeth (A.enter k3 x (A.add y y))).map (A.leave k3 k216)
  A.common (ts.map (·.1)) (ts.map (·.2))

def neg (p : α × α) : α × α := (p.1, A.sub A.zero p.2)

/-- One turn of the loop of `newTable`. -/
def spread (st : List (α × α) × (α × α)) (t : α × α) : List (α × α) × (α × α) :=
  let p := A.raise t st.2
  let r := A.level (st.1 ++ st.1) (.replicate st.1.length (A.neg p) ++ .replicate st.1.length p) st.2
  (r.1.map A.neg, r.2)

/-- The part of `newTable` before the inversion: the points, and the whole denominator. -/
def tableOver (ts : List (α × α)) (z0 : α × α) : List (α × α) × (α × α) :=
  let r := ts.dropLast.foldl A.spread (ts.drop (ts.length - 1), A.one, A.one)
  (r.1, A.raise r.2 z0)

/-- `affine`, where `i` is the inverse of the cube. -/
def affine (r : List (α × α) × (α × α)) (i : α) : List (α × α) :=
  let a := A.mul r.2.1 i
  r.1.map (A.raise · (A.mul a a, i))

def newTable (inv : α → α) (ts : List (α × α)) (z0 : α × α) : List (α × α) :=
  A.affine (A.tableOver ts z0) (inv (A.tableOver ts z0).2.2)

def newComb (inv : α → α) (k3 k216 : α) (s : Shape) (x y : α) : List (List (α × α)) :=
  let t := A.teeth k3 k216 s x y
  (List.range s.count).map fun m => A.newTable inv ((t.1.take (s.first (m + 1))).drop (s.first m)) t.2

/-- What `pick` and `scan` give for one digit. -/
def entry (t : List (α × α)) (d : Nat) : α × α :=
  let p := t.getD (d / 2) (A.zero, A.zero)
  if d % 2 = 1 then A.neg p else p

end Ops
end NistP.SmallBase
