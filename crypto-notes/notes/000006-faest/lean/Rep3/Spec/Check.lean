import Rep3.Spec.Listing
import Potluck.Spec.Protocol -- only for `GF.inverse`
/-!
# The arithmetic of the check (steps V1 to V5 of the paper)

With `f` folds, a check is: toss 0 (V1), reshares 0 (V2), toss 1 (V3), then reshares `j + 1` and toss `j + 2` for each fold
`j < f` (V4), and V5. `Party.lean` has the messages. A `Plan` holds the choices that the paper leaves open.
-/
namespace Faest.Rep3.Three
open List (range range')

inductive Cell where
  /-- the operands and the result of product number `t` since the last check -/
  | x (t : Nat) | y (t : Nat) | z (t : Nat)
  /-- the value at a point (step 0) or a coefficient (later steps) -/
  | reshared (step : Nat) (slot : Nat × Nat)
  /-- the entries of `u₀` and then those of `v₀` -/
  | part (l : Nat)

/-- The secret values of one check, or one share of each. -/
abbrev Memory := Cell → K
/-- A linear function of them. -/
abbrev Secret := Memory → K
/-- Two vectors `u`, `v` of one length. -/
abbrev Pairs := List (Secret × Secret)
/-- `T s n` is entry `n` of toss `s`. -/
abbrev Tosses := Nat → Nat → K

/-- The memory at the start of a check, if `get` evaluates operands and `.result` holds `z + a`. -/
def Memory.load (ps : List Product) (get : Lin → K) : Memory
  | .x t => ps[t]?.elim 0 fun p => p.field.proj (get p.x)
  | .y t => ps[t]?.elim 0 fun p => p.field.proj (get p.y)
  | .z t => ps[t]?.elim 0 fun p => get (·.val (.result p.name)) + p.field.proj (get p.a)
  | _ => 0

def cell (c : Cell) : Secret := fun M => M c
def combine (l : List (K × Secret)) : Secret := fun M => total l fun t => t.1 * t.2 M
def combinePairs (l : List (K × Secret × Secret)) : Secret × Secret :=
  (combine (l.map fun t => (t.1, t.2.1)), combine (l.map fun t => (t.1, t.2.2)))
def pairAt (uv : Pairs) (n : Nat) : Secret × Secret := uv.getD n (fun _ => 0, fun _ => 0)
def weighted (c : K) (uv : Pairs) : Pairs := uv.map fun q => (fun M => c * q.1 M, q.2)
/-- `⟨u, v⟩` -/
def inner (uv : Pairs) (M : Memory) : K := total uv fun q => q.1 M * q.2 M

def productOf {ι : Type} (l : List ι) (f : ι → K) : K := l.foldr (fun i acc => f i * acc) 1
def square (l : List Nat) : List (Nat × Nat) := l.flatMap fun i => l.map (i, ·)

/-- `Σ cⱼ zⱼ = Σ cⱼ xⱼ yⱼ`, with the right-hand side rewritten as `pairs`. Padding is the empty relation. -/
structure Relation where
  /-- the constant and the number of each product -/
  terms : List (K × Nat)
  pairs : Pairs

def Relation.lhs (ρ : Relation) : Secret := combine (ρ.terms.map fun t => (t.1, cell (.z t.2)))

/-- The exponent of each variable. -/
abbrev Monomial := Nat → Nat

structure Grid where
  weight : Monomial
  /-- the number of pairs of each relation -/
  width : Nat
  /-- for indices below 8 -/
  relation : Nat → Nat → Relation

/-- Cut a vector, padded with zeros, into `k` parts of one length. Entry `l` of part `i + 1` is entry `place i l` of the vector. -/
structure Fold where
  (k length : Nat)
  place : Nat → Nat → Nat := fun i l => i * length + l

structure Plan where
  /-- the length of the first toss -/
  vars : Nat
  /-- the first 8 points are `D` and the first 15 are `D'` -/
  point : Nat → K
  grids : List Grid
  /-- the weight and the number of each product in `K` -/
  singles : List (Monomial × Nat)
  /-- step V3 may write its inner product in any way: from tosses 0 and 1 and the obvious vectors to `u`, `v` -/
  rewrite : (Nat → K) → (Nat → K) → Pairs → Pairs := fun _ _ uv => uv
  folds : List Fold
  /-- the weight of each entry of `u₀`, given toss 0 -/
  scale : (Nat → K) → Nat → K := fun _ _ => 1
  /-- whether the reshares of a step multiply Shamir shares -/
  shamir : Nat → Bool := fun _ => true

/-- The claim that `c = ⟨u, v⟩`. -/
structure Claim where
  uv : Pairs
  c : Secret

namespace Plan
variable (p : Plan) (T : Tosses)

/-! ## Steps V1 to V3 -/

/-- An entry of the first toss is zero, or the first lies in `F_{2^64}`. -/
def stops (w : Nat → K) : Bool := (range p.vars).any fun i => w i = 0 ∨ i = 0 ∧ Nat.repeat (fun x => x * x) 64 (w i) = w i

def weightOf (w : Nat → K) (e : Monomial) : K := productOf (range p.vars) fun i => w i ^ e i

/-- The Lagrange polynomial of point `i` among the first `n`. -/
def basis (n i : Nat) (x : K) : K :=
  productOf (range n) fun o => if o = i then 1 else (x + p.point o) * (p.point i + p.point o).inverse

/-- `W(x, y)`, as an inner product. -/
def gridPairs (w : Nat → K) (x y : K) : Pairs := p.grids.flatMap fun h =>
  weighted (p.weightOf w h.weight) <| (range h.width).map fun j =>
    combinePairs <| (square (range 8)).map fun (a, b) => (p.basis 8 a x * p.basis 8 b y, pairAt (h.relation a b).pairs j)

/-- `W'(x, y)` -/
def gridClaim (w : Nat → K) (x y : K) : Secret := combine <| (square (range 15)).map fun (a, b) =>
  (p.basis 15 a x * p.basis 15 b y,
   if a < 8 ∧ b < 8 then combine (p.grids.map fun h => (p.weightOf w h.weight, (h.relation a b).lhs)) else cell (.reshared 0 (a, b)))

/-- `W(r)` plus the weighted sum of the `x y` in `K`, as the obvious inner product. -/
def plain (w r : Nat → K) : Pairs :=
  p.gridPairs w (r 0) (r 1) ++ p.singles.flatMap fun s => weighted (p.weightOf w s.1) [(cell (.x s.2), cell (.y s.2))]

def vectors (w r : Nat → K) : Pairs := p.rewrite w r (p.plain w r)

/-! ## Step V4, for fold number `j` -/

def fold (j : Nat) : Fold := p.folds.getD j { k := 1, length := 0 }
/-- The length of the vectors in step V5. -/
def length : Nat := (p.fold (p.folds.length - 1)).length

/-- The parts are numbered up to `k`, from 0 in the last fold and from 1 in the others. -/
def first (j : Nat) : Nat := if j + 1 = p.folds.length then 0 else 1
def indices (j : Nat) : List Nat := range' (p.first j) ((p.fold j).k + 1 - p.first j)

/-- Entry `l` of `uᵢ` and of `vᵢ`. -/
def part (j : Nat) (uv : Pairs) : (i l : Nat) → Secret × Secret
  | 0, l => (fun M => p.scale (T 0) l * M (.part l), cell (.part (p.length + l)))
  | i + 1, l => pairAt uv ((p.fold j).place i l)

def alpha (j i : Nat) : K := if i = p.first j then 1 else T (j + 2) (i - p.first j - 1)

/-- The length of each toss. -/
def tossed : Nat → Nat | 0 => p.vars | 1 => 2 | j + 2 => (p.fold j).k - p.first j

/-- What each step reshares: the points outside `D²`, or the coefficients of all `α_a α_b` but `α_k²`. -/
def slots : Nat → List (Nat × Nat)
  | 0 => (square (range 15)).filter fun (a, b) => ¬ (a < 8 ∧ b < 8)
  | j + 1 => (square (p.indices j)).filter fun (a, b) => a ≤ b ∧ a < (p.fold j).k

/-- The claim after `j` folds. -/
def claim : Nat → Claim
  | 0 => ⟨p.vectors (T 0) (T 1),
      combine ((1, p.gridClaim (T 0) (T 1 0) (T 1 1)) :: p.singles.map fun s => (p.weightOf (T 0) s.1, cell (.z s.2)))⟩
  | j + 1 =>
    let old := claim j
    let k := (p.fold j).k
    let α := p.alpha T j
    let omitted := combine ((1, old.c) :: (range' 1 (k - 1)).map fun i => (1, cell (.reshared (j + 1) (i, i))))
    ⟨(range (p.fold j).length).map fun l => combinePairs ((p.indices j).map fun i => (α i, p.part T j old.uv i l)),
     combine ((α k * α k, omitted) :: (p.slots (j + 1)).map fun (a, b) => (α a * α b, cell (.reshared (j + 1) (a, b))))⟩

/-- The sum of products that a step reshares in a slot. -/
def sum : (step : Nat) → (slot : Nat × Nat) → Pairs
  | 0, (a, b) => p.gridPairs (T 0) (p.point a) (p.point b)
  | j + 1, (a, b) =>
    let uv := (p.claim T j).uv
    let mixed a b := (range (p.fold j).length).map fun l => ((p.part T j uv a l).1, (p.part T j uv b l).2)
    if a = b then mixed a a else mixed a b ++ mixed b a

/-- Step V5 reveals `u`, `v` and `c`. -/
def revealed : List Secret :=
  let last := p.claim T p.folds.length
  last.uv.map (·.1) ++ last.uv.map (·.2) ++ [last.c]

def relations : List Relation := p.grids.flatMap fun h => (square (range 8)).map fun (a, b) => h.relation a b
def weights : List Monomial := p.grids.map (·.weight) ++ p.singles.map (·.1)

end Plan

/-! ## The conditions on a plan -/

/-- Linear over `F₂` in the operands of the products. -/
def Secret.OfOperands (f : Secret) : Prop := (∀ M N, f (fun c => M c + N c) = f M + f N) ∧
  ∀ M N, (∀ t, M (.x t) = N (.x t) ∧ M (.y t) = N (.y t)) → f M = f N

def Pairs.OfOperands (uv : Pairs) : Prop := ∀ q ∈ uv, q.1.OfOperands ∧ q.2.OfOperands

/-- `e t` lies in the field of product `t`. -/
def InFields (ps : List Product) (e : Nat → K) : Prop := ∀ t, e t = ps[t]?.elim 0 (·.field.proj (e t))

structure Relation.Valid (ρ : Relation) (ps : List Product) : Prop where
  /-- the constants are linearly independent over the field of the products -/
  independent : ∀ e, InFields ps e → (total ρ.terms fun t => t.1 * e t.2) = 0 → ∀ t ∈ ρ.terms, e t.2 = 0
  linear : ρ.pairs.OfOperands
  pairs : ∀ s : State, let M := Memory.load ps (· s)
    inner ρ.pairs M = total ρ.terms fun t => t.1 * (M (.x t.2) * M (.y t.2))

/-- Each fold covers its vector, which has length `n` for the first. -/
def FoldsFit : Nat → List Fold → Prop
  | _, [] => True
  | n, f :: fs => 1 ≤ f.k ∧ n ≤ f.k * f.length ∧
    ((range f.k).flatMap fun i => (range f.length).map (f.place i)).Perm (range (f.k * f.length)) ∧ FoldsFit f.length fs

structure Plan.Valid (p : Plan) (ps : List Product) : Prop where
  covers : ∀ t, t < ps.length → (∃ ρ ∈ p.relations, t ∈ ρ.terms.map (·.2)) ∨ t ∈ p.singles.map (·.2)
  relations : ∀ ρ ∈ p.relations, ρ.Valid ps
  width : ∀ h ∈ p.grids, ∀ a b, a < 8 → b < 8 → (h.relation a b).pairs.length ≤ h.width
  points : ∀ i j, i < 15 → j < 15 → p.point i = p.point j → i = j
  degree : ∀ e ∈ p.weights, ((range p.vars).map e).sum ≤ 130
  distinct : p.weights.Pairwise fun e e' => ∃ i, i < p.vars ∧ e i ≠ e' i
  linear : ∀ w r, (p.vectors w r).OfOperands
  same : ∀ w r, p.stops w = false → ∀ s : State,
    inner (p.vectors w r) (.load ps (· s)) = inner (p.plain w r) (.load ps (· s))
  folds : 1 ≤ p.folds.length ∧ p.folds.length ≤ 5
  fit : ∀ w r, p.stops w = false → FoldsFit (p.vectors w r).length p.folds
  scale : ∀ w l, p.stops w = false → l < p.length → p.scale w l ≠ 0

end Faest.Rep3.Three
