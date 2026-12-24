import Refine.Flat203.Proof.Tape
import Aggregate.Flat3.Statement.Opening
/-! # The opening in the order of the code

Rows and siblings come as hints, and the tests on roots wait for the end, where all weights are summed at one point. -/
noncomputable section
namespace Refine.Flat203
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Flat3 Refine.Flat Refine.Flat.Tape
open Aggregate.Iop.Inner.Open (Level ringClaim ringWeight)
open Aggregate.Iop.Fields (K)
open Aggregate.Flat (cat)
open Aggregate.Iop.CompileOuter (leaf)
open Aggregate.Reader (cut)

/-! ## Trees -/

/-- The parents of rising indices, and the count of indices whose sibling is not among them. -/
def parents : List ℕ → List ℕ × ℕ
  | [] => ([], 0)
  | [a] => ([a / 2], 1)
  | a :: b :: l => if a % 2 = 0 ∧ b = a + 1 then (a / 2 :: (parents l).1, (parents l).2)
    else (a / 2 :: (parents (b :: l)).1, (parents (b :: l)).2 + 1)
/-- The count of digests that a proof sends beside rows at these indices. -/
def siblings : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | depth + 1, l => (parents l).2 + siblings depth (parents l).1

variable [F : Frame]
/-- The digest at the start of the words w. -/
def digOf (w : List Word) : Dig := fun i => w.getD i 0
/-- A digest with its sibling, the first digest of w, and the words after it. -/
def besideOf (a : ℕ × Dig) (w : List Word) : Option ((ℕ × Dig × Dig) × List Word) :=
  if F.hw ≤ w.length then
    some ((a.1 / 2, if a.1 % 2 = 0 then (a.2, digOf (w.take F.hw)) else (digOf (w.take F.hw), a.2)), w.drop F.hw)
  else none
/-- The inputs of the nodes above digests at rising indices, and the words of w that are left. -/
def pairedOf : List (ℕ × Dig) → List Word → Option (List (ℕ × Dig × Dig) × List Word)
  | [], w => some ([], w)
  | [a], w => (besideOf a w).map fun x => ([x.1], x.2)
  | a :: b :: l, w => if a.1 % 2 = 0 ∧ b.1 = a.1 + 1 then (pairedOf l w).map fun x => ((a.1 / 2, a.2, b.2) :: x.1, x.2)
    else (besideOf a w).bind fun x => (pairedOf (b :: l) x.2).map fun y => (x.1 :: y.1, y.2)

variable (g : Cell Srt → Val)
/-- The digest of a row, and of a node at height h, in the tree with this number. -/
def leafOf (tree : ℕ) (x : ℕ × List Word) : ℕ × Dig := (x.1, dig (g (.leaf (.ofNat _ tree) (leaf x.1) (cut x.2))))
@[inherit_doc leafOf]
def nodeOf (tree h : ℕ) (x : ℕ × Dig × Dig) : ℕ × Dig :=
  (x.1, dig (g (.node ⟨.ofNat _ tree, .ofNat _ h, leaf x.1⟩ x.2.1 x.2.2)))
/-- The climb through n heights from height h on. -/
def climbOf (tree : ℕ) : ℕ → ℕ → List (ℕ × Dig) → List Word → Option (List (ℕ × Dig) × List Word)
  | 0, _, known, w => some (known, w)
  | n + 1, h, known, w => (pairedOf known w).bind fun x => climbOf tree n (h + 1) (x.1.map (nodeOf g tree h)) x.2
omit F in
/-- Row j of the words, with its position. -/
def rowsAt (xs : List ℕ) (width : ℕ) (w : List Word) : List (ℕ × List Word) :=
  (List.range xs.length).map fun j => (xs.getD j 0, (w.drop (width * j)).take width)
/-- The rows at the positions xs and the siblings lead to the root, and all siblings serve. -/
def Opens (tree depth width : ℕ) (xs : List ℕ) (rows sibs : List Word) (root : Dig) : Prop :=
  climbOf g tree depth 1 ((rowsAt xs width rows).map (leafOf g tree)) sibs = some ([(0, root)], [])

/-! ## Claims and groups -/

omit F in
/-- The coordinates of slots and words, those of each that lie in a row's index or a column's number, and the count of
committed blocks of words. -/
structure Layout where
  (slotBits wordBits rowSlotBits columnWordBits blocks : ℕ)
omit F in
/-- A claim: points on slots and words, the weights of the 64 bits, and the value. -/
structure Claim (L : Type) where
  (slot word bits : ℕ → L)
  value : L
omit F in
/-- A table after the ring switch and the rounds on its columns. -/
structure Group (L : Type) where
  (rho column : ℕ → L)
  switch : L × L
  claim : L
/-- A tree that the next boundary queries. A row has count entries, which are words or elements, and one weight each. -/
structure Commit (L : Type) where
  tree : ℕ
  root : Dig
  (size rate queries count : ℕ)
  weight : ℕ → L
/-- The queries on one tree, with its rows and siblings, the boundary's coin and its power at the last query. -/
structure Asked (L : Type) where
  on : Commit L
  xs : List ℕ
  (rows sibs : List Word)
  (gamma last : L)
/-- What the boundaries have read so far. An outside point comes with its coin and its count of variables. -/
structure Opened (L : Type) where
  claim : L
  size : ℕ
  point : ℕ → L
  sets : List (Asked L)
  outside : List (L × L × ℕ)

namespace Layout
variable (y : Layout)
omit F in
def rows : ℕ := y.rowSlotBits + y.wordBits - y.columnWordBits
omit F in
def columns : ℕ := y.slotBits + y.wordBits - y.rows
omit F in
/-- The count of committed columns, and the number of the one at place c. -/
def listed (slots : ℕ) : ℕ := y.blocks * ((slots + 2 ^ y.rowSlotBits - 1) / 2 ^ y.rowSlotBits)
omit F in
@[inherit_doc listed]
def column (c : ℕ) : ℕ := c % y.blocks + c / y.blocks * 2 ^ y.columnWordBits
omit F in
/-- The row point and the column point of a claim. -/
def rowOf {L : Type} (c : Claim L) : ℕ → L := cat y.rowSlotBits c.slot c.word
omit F in
@[inherit_doc rowOf]
def columnOf {L : Type} [Field L] (c : Claim L) : ℕ → L :=
  cat y.columnWordBits (drop (y.wordBits - y.columnWordBits) c.word) (drop y.rowSlotBits c.slot)
end Layout

variable {σ L : Type} [Field L] [Algebra K L] (T : Tape σ L)

omit F [Algebra K L] in
/-- Rounds on the n variables from low on, the highest first. -/
def bindAt (low n : ℕ) (st : L × (ℕ → L)) : Soft σ (L × (ℕ → L)) := along (fun _ => T.plain) (List.range' low n).reverse st
omit F [Algebra K L] in
/-- The point on rows and columns and the 64 slices there, for one claim and for several. -/
def single (y : Layout) (c : Claim L) : Soft σ ((ℕ → L) × (ℕ → L)) := do
  let s ← T.readList 64
  Soft.need (∑ b ∈ range 64, c.bits b * s b = c.value)
  pure (cat y.rows (y.rowOf c) (y.columnOf c), s)
omit F [Algebra K L] in
@[inherit_doc single]
def aligned (y : Layout) (n : ℕ) (c : ℕ → Claim L) (u : L) : Soft σ ((ℕ → L) × (ℕ → L)) := do
  let o ← bindAt T 0 (6 + y.columns + y.rows) (∑ t ∈ range n, u ^ t * (c t).value, 0)
  let s ← T.readList 64
  let column := drop 6 o.2
  let row := drop (6 + y.columns) o.2
  Soft.need ((∑ t ∈ range n, u ^ t * (eqPt y.rows (y.rowOf (c t)) row * eqPt y.columns (y.columnOf (c t)) column *
    ext 6 (c t).bits o.2)) * ext 6 s o.2 = o.1)
  pure (cat y.rows row column, s)
omit F in
/-- The steps on n claims up to the rounds on the columns. -/
def group (y : Layout) (n : ℕ) (c : ℕ → Claim L) : Soft σ (Group L) := do
  let u ← T.drawE
  let x ← if n = 1 then single T y (c 0) else aligned T y n c u
  let a ← T.drawE
  let b ← T.drawE
  let o ← bindAt T 0 y.columns (ringClaim Fields.β (a, b) fun z => x.2 z, 0)
  pure ⟨x.1, o.2, (a, b), o.1⟩
omit F in
/-- The weight of the ring switch at a point. -/
def Group.weight (G : Group L) (y : Layout) (point : ℕ → L) : L :=
  ringWeight (y.rows + y.columns) G.switch G.rho (cat y.rows point G.column)
/-- The tree of a group. -/
def Group.commit (G : Group L) (y : Layout) (tree : ℕ) (root : Dig) (slots rate queries : ℕ) : Commit L :=
  ⟨tree, root, y.rows, rate, queries, y.listed slots, fun c => eqv y.columns G.column (y.column c)⟩

/-! ## Queries -/

omit F in
/-- The positions of n queries from number first on, two in a word, and the same without repeats, rising. -/
def positions (w : List Word) (first n depth : ℕ) : List ℕ := (List.range' first n).map fun q =>
  (if q < w.length then (w.getD q 0).val else (w.getD (q - w.length) 0).val / 2 ^ 32) % 2 ^ depth
omit F in
@[inherit_doc positions]
def distinct (xs : List ℕ) : List ℕ := xs.toFinset.sort (· ≤ ·)

namespace Commit
variable (c : Commit L)
def depth : ℕ := c.size + c.rate
/-- The trees below number 16 hold words, and the others hold elements. -/
def width : ℕ := if c.tree < 16 then c.count else T.whole * c.count
@[inherit_doc width]
def fold (row : List Word) : L := ∑ k ∈ range c.count, c.weight k *
  if c.tree < 16 then algebraMap K L (Fields.word (row.getD k 0)) else T.big (wordsAt row (T.whole * k))
end Commit

/-- Takes the rows and then the siblings. -/
def ask (c : Commit L) (xs : List ℕ) (gamma last : L) : Soft σ (Asked L) := do
  let rows ← T.hint ((distinct xs).length * c.width T)
  let sibs ← T.hint (siblings c.depth (distinct xs) * F.hw)
  pure ⟨c, xs, rows, sibs, gamma, last⟩
namespace Asked
variable (a : Asked L)
/-- The row at position x. -/
def row (x : ℕ) : List Word := (a.rows.drop (a.on.width T * (distinct a.xs).idxOf x)).take (a.on.width T)
/-- What the set adds to the claim, and to the weight at a point. -/
def value : L := (∑ q ∈ range a.xs.length, a.gamma ^ (a.xs.length - 1 - q) * a.on.fold T (a.row T (a.xs.getD q 0))) * a.last
@[inherit_doc value]
def weight (point : ℕ → L) : L := (∑ q ∈ range a.xs.length, a.gamma ^ (a.xs.length - 1 - q) *
  ∏ b ∈ range a.on.size, (1 + point b + point b * algebraMap K L (Fields.cm (a.xs.getD q 0 >>> b)))) * a.last
/-- The rows open under the root. -/
def Opens : Prop := Flat203.Opens g a.on.tree a.on.depth (a.on.width T) (distinct a.xs) a.rows a.sibs a.on.root
end Asked

namespace Opened
variable (o : Opened L)
/-- Reads the set whose queries start at number first, and adds its rows to the claim. -/
def add (c : Commit L) (w : List Word) (first : ℕ) (gamma last : L) : Soft σ (Opened L) := do
  let a ← ask T c (positions w first c.queries c.depth) gamma last
  pure { o with claim := o.claim + a.value T, sets := o.sets ++ [a] }
/-- The nonce, the positions and the coin, then the sets. -/
def query (bits : ℕ) (first : Commit L) (second : Option (Commit L)) : Soft σ (Opened L × L) := do
  T.grind bits
  let more := second.elim 0 (·.queries)
  let w ← T.bare ((first.queries + more + 1) / 2)
  let gamma ← T.drawE
  let o ← o.add T first w 0 gamma (gamma ^ 2 * gamma ^ more)
  let o ← second.elim (pure o) fun c => o.add T c w first.queries gamma (gamma ^ 2)
  pure (o, gamma)
/-- Boundary l before the last. It gives the tree of level l, a row of which lists at most listed elements. -/
def level (l : ℕ) (v : Level) (bits : ℕ) (first : Commit L) (second : Option (Commit L)) (listed : ℕ) :
    Soft σ (Opened L × Commit L) := do
  let root ← T.words F.hw
  let z ← T.drawE
  let value ← T.readE
  let q ← o.query T bits first second
  let size := o.size - v.fold
  let b ← bindAt T size v.fold (q.1.claim + q.2 * value, o.point)
  pure (⟨b.1, size, b.2, q.1.sets, o.outside ++ [(q.2, z, o.size)]⟩,
    ⟨16 + l, digOf root, size, v.rate, v.queries, min listed (2 ^ v.fold), eqv v.fold (drop size b.2)⟩)
end Opened
/-- The boundaries from number l on before the last, with their grinding values. -/
def levels : ℕ → List Level → List ℕ → Opened L × Commit L → Soft σ (Opened L × Commit L)
  | _, [], _, x => pure x
  | l, v :: vs, gs, x => do
    let x ← x.1.level T l v (gs.headD 0) x.2 none (2 ^ v.fold)
    levels (l + 1) vs gs.tail x
/-- The last boundary, which reads the table and binds all its variables. -/
def last (bits : ℕ) (x : Opened L × Commit L) : Soft σ (Opened L × (ℕ → L)) := do
  let table ← T.readList (2 ^ x.1.size)
  let q ← x.1.query T bits x.2 none
  let b ← bindAt T 0 x.1.size (q.1.claim, x.1.point)
  pure ({ q.1 with claim := b.1, point := b.2 }, table)
omit F [Algebra K L] in
/-- The weight of an outside point. -/
def outsideWeight (point : ℕ → L) (x : L × L × ℕ) : L :=
  x.1 * ∏ b ∈ range x.2.2, (1 + point b + point b * x.2.1 ^ 2 ^ (x.2.2 - 1 - b))
/-- The last tests, on a point of total variables. factor i weighs set i, and switched is the weight of the groups. -/
def Closes (o : Opened L) (total : ℕ) (factor : ℕ → L) (switched : L) (table : ℕ → L) : Prop :=
  (∀ a ∈ o.sets, a.Opens g T) ∧ factor 0 ≠ 0 ∧ (∀ b < total, o.point b ≠ 0) ∧ ext o.size table o.point ≠ 0 ∧
    (∑ i ∈ range o.sets.length, factor i * (o.sets.map (·.weight o.point)).getD i 0 + switched +
      (o.outside.map (outsideWeight o.point)).sum) * ext o.size table o.point = o.claim

/-- The opening of one table with n claims. -/
def opening (y : Layout) (slots rate queries : ℕ) (vs : List Level) (gs : List ℕ) (root : Dig) (n : ℕ)
    (c : ℕ → Claim L) : Soft σ Unit := do
  let G ← group T y n c
  let x ← levels T 0 vs gs (⟨G.claim, y.rows, 0, [], []⟩, G.commit y 1 root slots rate queries)
  let e ← last T (gs.getD vs.length 0) x
  Soft.need (Closes g T e.1 y.rows (fun _ => 1) (G.weight y e.1.point) e.2)
/-- The opening of two tables, the first with one claim and the second with three. The second joins at boundary 0. -/
def openingJoined (y y' : Layout) (slots rate queries rate' queries' listed : ℕ) (v : Level) (vs : List Level)
    (gs : List ℕ) (root root' : Dig) (c : Claim L) (c' : ℕ → Claim L) : Soft σ Unit := do
  let G ← group T y 1 fun _ => c
  let G' ← group T y' 3 c'
  let join ← T.drawE
  let x ← Opened.level T ⟨G.claim + join * G'.claim, y.rows + 1, 0, [], []⟩ 0 v (gs.headD 0)
    (G.commit y 1 root slots rate queries) (some (G'.commit y' 2 root' (2 ^ y'.slotBits) rate' queries')) listed
  let x ← levels T 1 vs gs.tail x
  let e ← last T (gs.getD (vs.length + 1) 0) x
  let p := e.1.point
  let b₁ := 1 + p y.rows
  let b₂ := p y.rows * ∏ b ∈ Ico y'.rows y.rows, (1 + p b)
  Soft.need (Closes g T e.1 (y.rows + 1) (fun i => if i = 0 then b₁ else if i = 1 then b₂ else 1)
    (b₁ * G.weight y p + b₂ * join * G'.weight y' p) e.2)

end Refine.Flat203
