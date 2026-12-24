import Mathlib
/-!
Binary Merkle trees in heap order with deduplicated multi-openings. Node 1 is the root, node `i`
has children `2i` and `2i + 1`, leaf `x` is node `2 ^ logN + x`. `node i a b` hashes the
children of node `i`, in any monad.
-/
namespace Sylvanite.Merkle
variable {D : Type} {m : Type → Type*} [Monad m]

/-- All nodes, computed from node `2 ^ logN - 1` down to node 1. -/
def build (node : ℕ → D → D → m D) (logN : ℕ) (leaf : ℕ → D) : m (ℕ → D) :=
  (List.range (2 ^ logN - 1)).foldlM
    (fun t k => do
      let i := 2 ^ logN - 1 - k
      let d ← node i (t (2 * i)) (t (2 * i + 1))
      pure (Function.update t i d))
    (fun i => leaf (i - 2 ^ logN))

/-- The other child of the parent of `i`. -/
def sibling (i : ℕ) : ℕ := if i % 2 = 0 then i + 1 else i - 1

/-- For the nodes of one level: the siblings they lack, and their parents. -/
def openLevel : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | [i] => ([sibling i], [i / 2])
  | i :: j :: r =>
    if i % 2 = 0 ∧ j = i + 1 then ((openLevel r).1, i / 2 :: (openLevel r).2)
    else (sibling i :: (openLevel (j :: r)).1, i / 2 :: (openLevel (j :: r)).2)

/-- The nodes to send for `k` levels, starting from the nodes `cur`. -/
def openFrom : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | k + 1, cur => (openLevel cur).1 ++ openFrom k (openLevel cur).2

/-- The siblings that open the ascending positions `pos`: from the leaves up, left to right. -/
def siblings (logN : ℕ) (t : ℕ → D) (pos : List ℕ) : List D :=
  (openFrom logN (pos.map (2 ^ logN + ·))).map t

/-- The parent of node `i` with value `a`, whose sibling has value `c`. -/
def parent (node : ℕ → D → D → m D) (i : ℕ) (a c : D) : m D :=
  if i % 2 = 0 then node (i / 2) a c else node (i / 2) c a

/-- One level up; returns the parents and the unused siblings, or `none` if these run out. -/
def rootLevel (node : ℕ → D → D → m D) :
    List (ℕ × D) → List D → m (Option (List (ℕ × D) × List D))
  | [], s => pure (some ([], s))
  | [_], [] => pure none
  | [x], c :: s => do
    let d ← parent node x.1 x.2 c
    pure (some ([(x.1 / 2, d)], s))
  | x :: y :: r, s =>
    if x.1 % 2 = 0 ∧ y.1 = x.1 + 1 then do
      let d ← node (x.1 / 2) x.2 y.2
      let o ← rootLevel node r s
      pure (o.map fun o => ((x.1 / 2, d) :: o.1, o.2))
    else match s with
      | [] => pure none
      | c :: s => do
        let d ← parent node x.1 x.2 c
        let o ← rootLevel node (y :: r) s
        pure (o.map fun o => ((x.1 / 2, d) :: o.1, o.2))

/-- `k` levels up. -/
def climb (node : ℕ → D → D → m D) :
    ℕ → List (ℕ × D) → List D → m (Option (List (ℕ × D) × List D))
  | 0, cur, s => pure (some (cur, s))
  | k + 1, cur, s => do
    match ← rootLevel node cur s with
    | none => pure none
    | some o => climb node k o.1 o.2

/-- The root given by the opened leaves (position, value) and the siblings;
`none` unless one node remains and every sibling was used. -/
def root (node : ℕ → D → D → m D) (logN : ℕ) (opened : List (ℕ × D)) (sibs : List D) :
    m (Option D) := do
  match ← climb node logN (opened.map fun p => (2 ^ logN + p.1, p.2)) sibs with
  | some ([x], []) => pure (some x.2)
  | _ => pure none

/-- `Path node i a r`: hashing upwards from value `a` at node `i` reaches `r` at node 1. -/
inductive Path (node : ℕ → D → D → Option D) : ℕ → D → D → Prop
  | top (d) : Path node 1 d d
  | left {i a b c r} : 1 ≤ i → node i a b = some c → Path node i c r → Path node (2 * i) a r
  | right {i a b c r} : 1 ≤ i → node i a b = some c → Path node i c r → Path node (2 * i + 1) b r

end Sylvanite.Merkle
