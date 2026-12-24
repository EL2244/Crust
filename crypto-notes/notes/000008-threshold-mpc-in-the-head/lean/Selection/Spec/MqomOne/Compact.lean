import Faest.Spec.Alg
import Selection.Spec.MqomOne.Statements
import Selection.Spec.Single
import Selection.Spec.MqomOne.Ideal
/-!
# The compact table for one tree (`sec:tables`)

The root and, for each height, at most `τ` weighted sums of first children. An opened node is a sum of first children
of hidden nodes, and perhaps the root. Each of them is isolated from the other hidden nodes of its height by a
Lagrange polynomial.
-/
namespace Selection.MqomOne
open Faest Scheme Selection.Mqom
open Faest.Prog hiding pure bind
variable {P : Params}

def Shape.height : Shape → Nat
  | leaf => 0
  | node _ l r => max l.height r.height + 1

structure Node where
  id : Nat
  height : Nat
  deriving DecidableEq

/-- The inner nodes of height `h` are those from `edge h` up to but excluding `edge (h - 1)`. -/
def edge (P : Params) (h : Nat) : Nat := (leafCount P + 2 ^ h - 1) / 2 ^ h

/-- The place of the node among those of its height, counted from 1. -/
def Node.point (v : Node) (P : Params) : K := ⟨.ofNat _ (v.id - edge P v.height + 1)⟩

/-- In the order of `Heap.firsts`. -/
def Shape.inner : Shape → List Node
  | leaf => []
  | node id l r => ⟨id, (node id l r).height⟩ :: (l.inner ++ r.inner)

def Heap.hiddenInner : {s : Shape} → Heap Bool s → List Node
  | _, leaf _ => []
  | .node id l r, node ml mr =>
    if ml.hidden || mr.hidden then ⟨id, (Shape.node id l r).height⟩ :: (ml.hiddenInner ++ mr.hiddenInner) else []

/-- For each opened node: whether the root is a summand, and the nodes whose first children are. -/
def Heap.terms : {s : Shape} → Heap Bool s → (self : Bool × List Node) → List (Bool × List Node)
  | _, leaf b, self => if b then [] else [self]
  | .node id l r, node ml mr, self =>
    let v : Node := ⟨id, (Shape.node id l r).height⟩
    if ml.hidden || mr.hidden then ml.terms (false, [v]) ++ mr.terms (self.1, v :: self.2) else [self]

/-- The heights from the root down, each with its number of sums. -/
def layers (P : Params) : List (Nat × Nat) :=
  (List.range' 1 (depth P)).reverse.map fun h => (h, min (edge P (h - 1) - edge P h) P.tau)

/-- The pairs of a height and an exponent. -/
def powers (P : Params) : List (Nat × Nat) := (layers P).flatMap fun (h, n) => (List.range n).map (h, ·)

abbrev entries (P : Params) : Nat := 1 + (powers P).length

/-- The sums of `u x ^ j` over the pairs `(x, u)`, for `j < n`. -/
def powerSums : (n : Nat) → List (K × K) → List K
  | 0, _ => []
  | n + 1, l => (l.map (·.2)).sum :: powerSums n (l.map fun (x, u) => (x, u * x))

def vectorOf (n : Nat) (l : List K) : Vector K n := let a := l.toArray; .ofFn fun c => a.getD c 0

def sketch (tree : Heap K (shape P)) : Vector K (entries P) :=
  let pairs := (shape P).inner.zip tree.firsts
  vectorOf _ (tree.sum :: (layers P).flatMap fun (h, n) =>
    powerSums n ((pairs.filter (·.1.height == h)).map fun (v, u) => (v.point P, u)))

/-- `a ^ (2¹²⁸ - 2)` -/
def inverse (a : K) : K := Nat.repeat (fun x => (x * a) * (x * a)) 127 1

/-- The coefficients of the polynomial that is 1 at `p` and 0 at the other hidden nodes of its height. -/
def weights (P : Params) (hidden : List Node) (p : Node) : List K :=
  let others := hidden.filter fun o => o.height == p.height && o != p
  others.foldr (fun o x => mulCoeffs [o.point P, 1] x)
    [inverse (others.foldr (fun o x => x * (o.point P + p.point P)) 1)]

def compactRows (i : Indices P) : List (Vector K (entries P)) :=
  let m := mask i
  let hidden := m.hiddenInner
  (m.terms (true, [])).map fun (root, ps) =>
    let ws := ps.map fun p => (p.height, weights P hidden p)
    vectorOf _ ((if root then 1 else 0) ::
      (powers P).map fun (h, j) => ((ws.filter (·.1 == h)).map (·.2.getD j 0)).sum)

/-- `φ_ch` -/
def release (i : Indices P) (x : Vector K (entries P)) : List K :=
  (compactRows i).map fun row => (List.finRange (entries P)).foldr (fun j acc => row[j] * x[j] + acc) 0

/-- The output of `φ_ch`, from the opened nodes. -/
def released (salt : K) (i : Indices P) (z : List K) : Prog (O P) (List K) := do
  pure (release i (sketch (fill (← expandOpen salt (mask i) z) (.replicate _ 0))))

/-- The opened nodes from the output `y` of `φ_ch`. A released value is an opened node plus first children of open
nodes of the same or greater height than its parent, so each round settles one more layer. -/
def settle (salt : K) (i : Indices P) (y : List K) : (rounds : Nat) → Prog (O P) (List K)
  | 0 => pure y
  | n + 1 => do
    let z ← settle salt i y n
    pure (List.zipWith (· + ·) y (List.zipWith (· + ·) z (← released salt i z)))

def openedNodes (salt : K) (i : Indices P) (y : List K) : Prog (O P) (List K) := settle salt i y (depth P + 1)

def compactPre (pk : PK P) (w : Vector K 2) : Prog (O P) (Pub P × Vector K 4 × Vector K (entries P)) := do
  let salt ← block
  let tree ← expand salt (shape P) (← block)
  let (pub, a, _) ← finish pk w salt tree (← leavesWith salt (tree.map some) fun _ => ⟨(0, 0), (0, 0), 0⟩)
  pure (pub, a, sketch tree)

def compactEncode (pub : Pub P) (a : Vector K 4) (id : BitVec 256) (y : List K) : Prog (O P) (Option (Signature P)) := do
  let some (_, i) ← sampleChallenge id | pure none
  encode pub a id (← openedNodes pub.salt i y)

abbrev compact (P : Params) : Scheme :=
  { scheme P with
    l := entries P
    pre := compactPre
    preOwner := compactPre
    rows ch := compactRows ch.2
    enc pub a _ R := compactEncode pub a R[0] }

def compactSim : (compact P).Simulator := fun pk ch => do
  let (pub, a, z) ← sim pk ch
  pure (pub, a, ← ch.elim (pure []) fun ch => released pub.salt ch.2 z)

/-! ## Statements -/

def CompactSize : Prop := entries .fast = 153 ∧ entries .short = 144 ∧ entries .shorterOt = 140

/-- The released values are a function of the opened nodes and determine them, whatever the hidden leaves are. -/
def CompactDetermines : Prop := ∀ P f salt (ch : (compact P).Ch) z z' seeds seeds' β β',
  z.length = (mask ch.2).cover → z'.length = (mask ch.2).cover →
  Yields (P := P) f (expandOpen salt (mask ch.2) z) seeds → Yields (P := P) f (expandOpen salt (mask ch.2) z') seeds' →
  ((compact P).phi (some ch) (sketch (fill seeds β)) = (compact P).phi (some ch) (sketch (fill seeds' β')) ↔ z = z')

/-- `openedNodes` inverts `released`. -/
def CompactRecovers : Prop := ∀ P f salt (i : Indices P) z, z.length = (mask i).cover →
  Yields (P := P) f (released salt i z >>= openedNodes salt i) z

/-- Both tables give the same signatures. -/
def SameSignatures : Prop := ∀ P (F : (scheme P).Functions) pk w μ,
  Selection.SameLaw (withFns F do (scheme P).fin (← (scheme P).others (pre pk w)) μ)
    (withFns (O := (compact P).All) (fun | .other q => F (.other q) | .g j x => F (.g j x) | .last ι μ c => F (.last ι μ c)) do
      (compact P).fin (← (compact P).others (compactPre pk w)) μ)

def CompactMinEntropy : Prop := ∀ P f, (compact P).Unpredictable f compactSim (1 / 2 ^ 256)

def advZkCompact (H : Hashes P) (qp : Nat) (D : (scheme P).Distinguisher) : Rat :=
  icm fun E => (compact P).advZk ((cipherIn H).fns E) compactSim qp D

/-- The bound of `IdealBound`, with the calls on inner nodes counted twice. -/
def CompactIdealBound : Prop := ∀ P (H : Hashes P) (ν qp q : Nat) D, Budget D qp q →
  let qE := q + genCalls P + qp * (nodeCalls P + leafCount P - 1)
  let bound : Rat := 2 * ν * qE / 2 ^ 128 +
    choose qp (ν + 1) / 2 ^ (104 * ν) + qp ^ 2 * (P.tau * (depth P + 5)) / 2 ^ 232
  advZkCompact H qp D ≤ bound ∧ -advZkCompact H qp D ≤ bound

def CompactIdealBoundFast : Prop := ∀ H (qp q : Nat) (D : (scheme .fast).Distinguisher), Budget D qp q → qp ≤ 2 ^ 64 →
  let bound : Rat := 8 * (q + 4288) / 2 ^ 128 + qp / 2 ^ 110
  advZkCompact H qp D ≤ bound ∧ -advZkCompact H qp D ≤ bound

def CompactPreBoundFast : Prop := ∀ (H : Hashes .fast) (A : (compact .fast).PreForger) (q qc qp : Nat),
  let S := compact .fast
  let q' := qc + 2 * 4288 + 26111
  S.Bounded A q qp → (∀ pk, (A pk).AtMost (PreQ.calls (Query.otherIn Call.counts)) qc) → qp ≤ 2 ^ 64 →
  icm (fun E => S.probROM ((cipherIn H).fns E) (S.preGame A)) ≤
    icm (fun E => S.probROM ((cipherIn H).fns E) (S.nmaGame (S.nmaForger compactSim A))) +
      8 * q' / 2 ^ 128 + qp / 2 ^ 110 + (q + qp) / 2 ^ 190

end Selection.MqomOne
