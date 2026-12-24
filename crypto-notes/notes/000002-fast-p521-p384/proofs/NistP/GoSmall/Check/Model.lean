import NistP.SmallBase.Check.Rows
/-!
# The computations of comb.go, on lists

Levels, trees and the final combination are those of `SmallBase/Check/Rows`.  Here is how comb.go makes combs.
A head is the start 2P and the pair of the square and the cube of the denominator.
-/
namespace NistP.GoSmall
export SmallBase (Ops Plane Shape Level Plan)
end NistP.GoSmall

namespace NistP.SmallBase

def twos : List (List Nat) → List (List Nat × List Nat)
  | v :: u :: r => (v, u) :: twos r
  | _ => []
/-- One round of `entries`: neighbours are joined, U[i] with V[j] at i·|V| + j; an odd table waits. -/
def neighbours (parts : List (List Nat)) : Level × List (List Nat) :=
  let l := twos parts
  let pairs := l.map fun x => x.2.flatMap fun a => x.1.map (a, ·)
  let k := pairs.flatten.length
  let rest := (parts.drop (2 * l.length)).flatten
  (⟨pairs.flatten, rest⟩, (pairs.zipIdx.map fun x => let a := (pairs.take x.2).flatten.length; List.range' a x.1.length ++ List.range' (k + a) x.1.length) ++
    if rest.isEmpty then [] else [List.range' (2 * k) rest.length])
def rounds : Nat → List Level → List (List Nat) → Plan
  | 0, done, _ => ⟨done, []⟩
  | d + 1, done, parts => if parts.length ≤ 2 then ⟨done, [(neighbours parts).1.pairs]⟩ else rounds d (done ++ [(neighbours parts).1]) (neighbours parts).2
/-- `entries` for t teeth. -/
def Plan.joined (t : Nat) : Plan := rounds t [] ((List.range t).map ([·]))
/-- `order`. -/
def order (t : Nat) : List Nat := ((Plan.joined t).entries (List.range t)).flatten

namespace Ops
variable {α : Type} (A : Ops α)

abbrev Head (α : Type) := (α × α) × (α × α)

/-- `enter`. -/
def entered (x n : α) : Plane α :=
  let l := A.triple (A.sub (A.mul x x) A.one)
  let g := A.mul n n
  let d := A.sub (A.mul g (A.triple x)) (A.mul l l)
  let gg := A.mul g g
  let r := A.sub (A.dbl (A.mul l d)) gg
  A.plane (A.mul (A.mul d d) d) (A.mul n r) (A.mul r r) (A.mul gg r)

/-- `teeth`: the teeth and 2P, each with its denominator. -/
def prongs (k3 k216 : α) (s : Shape) (x y : α) : List ((α × α) × α) :=
  let st := A.states s (A.entered x (A.add y y))
  (st.2 ++ [st.1]).map (A.leave k3 k216)

/-- `entries`: the points of a table by their numbers, and what was carried along. -/
def sorted (teeth more : List (α × α)) : List (α × α) × List (α × α) :=
  let r := (A.made (.joined teeth.length) teeth more).headD ([], [])
  ((List.range r.1.length).map fun e => A.nth r.1 ((order teeth.length).idxOf e), r.2)

/-- The square and the cube of a scale, if there is one. -/
def powers : Option α → α × α
  | none => (A.one, A.one)
  | some a => (A.mul a a, A.mul a (A.mul a a))

/-- The parts of `newComb` before the inversions: the teeth, and for affine teeth each table. -/
def together (k3 k216 : α) (s : Shape) (x y : α) : List (α × α) × (α × α) :=
  let p := A.prongs k3 k216 s x y
  A.common (p.map (·.1)) (p.map (·.2))
def tabled (s : Shape) (teeth : List (α × α)) (m : Nat) : List (α × α) × (α × α) :=
  let r := A.sorted ((teeth.take (s.first (m + 1))).drop (s.first m)) [(A.one, A.one)]
  (r.1, A.nth r.2 0)

/-- `newComb`. -/
def kept (inv : α → α) (k3 k216 : α) (s : Shape) (x y : α) (factor : Option α) : Head α × List (List (α × α)) :=
  let t := A.together k3 k216 s x y
  let teeth := A.affine t (inv t.2.2)
  let z := A.powers factor
  ((A.raise (A.nth teeth s.teeth) z, z), (List.range s.count).map fun m =>
    let r := A.tabled s teeth m
    (A.affine r (inv r.2.2)).map (A.raise · z))

/-- `seen`. -/
def seen (k3 k216 : α) (s : Shape) (x y factor : α) : Head α × List (α × α) :=
  let p := A.prongs k3 k216 s x y ++ [((A.zero, A.zero), factor)]
  let t := A.common (p.map (·.1)) (p.map (·.2))
  let r := A.sorted (t.1.take s.teeth) [A.nth t.1 s.teeth, t.2]
  ((A.nth r.2 0, A.nth r.2 1), r.1)

/-- `sum` after the lookups. -/
def summed (c : Nat) (h : Head α) (ps : List (α × α)) : Head α :=
  let t := if ps.length = c then (ps, A.one, A.one) else A.cols c ps
  let r := A.chainUp false (if ps.length = c then h.1 else A.raise h.1 t.2) (A.one, A.one) t.1
  (r.1, A.raise (A.raise t.2 h.2) r.2)

end Ops
end NistP.SmallBase
