import Refine.GlazeJoined.Statement.Values
import Mathlib.LinearAlgebra.Lagrange
/-! # The argument (section 5 of specs/glaze-joined.md, and the level 228 of specs/glaze-joined-forms.md)

A block commits to rows of 17 places. A law is a sum of weighed places, of weighed products of two places of one column, and of a constant,
and it must vanish. This file has what both relations share: the sizes, the verifier from the combinations on, and the prover. -/
noncomputable section
namespace Refine.GlazeJoined
open Finset Classical Rust
open Polynomial (C X)
open scoped Polynomial
open Common (Bytes)
open Fips204 (integerToBits bytesToBits)
open Fips204.Keccak (encodeString)
open Mldsa (read)
open Glaze (F Hash Flow strings eight)
open Glaze.Argument (Reads many bits element octet elements taggedF taggedN challenges sample fresh eval lagrange part)

/-! ## Sizes -/

/-- Bytes of a digest, rows, layers, points, combinations, positions and polynomials of the degree test. All layouts have rows
of 17 places, 2^14 leaves, and 8 and 14 bits of work. -/
structure Sizes where (hash rows layers points mixes positions tests : ℕ)
namespace Sizes
variable (S : Sizes)
/-- The coefficients of a column, the degree of a mask and its columns, and the rows by which its last column lies lower. -/
def layer : ℕ := 17 + S.points
def degree : ℕ := 2 * (S.layer - 1) + 16
def wide : ℕ := (S.degree + 1 - S.points + 16) / 17
def down : ℕ := 17 * S.wide + S.points - S.degree - 1
/-- All columns (the blind one, the rows, the masks), the first column of mask k, and the columns of a layer. -/
def columns : ℕ := 1 + S.rows + S.mixes * S.wide
def first (k : ℕ) : ℕ := 1 + S.rows + S.wide * k
def across : ℕ := (S.columns + S.layers - 1) / S.layers
/-- The lines of all layers, and the coefficients of a line. -/
def lines : ℕ := S.layers * S.layer
def span : ℕ := S.across + S.positions
def mostNodes : ℕ := ∑ d ∈ range 14, (2 * min (2 ^ d) S.positions - min (2 ^ (d + 1)) S.positions)
/-- The bits of root, degree test, polynomials, counters, values and opened columns. -/
def fixedBits : ℕ := 8 * S.hash + 64 + 44 * (S.tests * S.span + S.mixes * S.degree +
  S.points * (S.columns - S.mixes + S.layers * S.positions) + S.positions * S.layers * 17)
/-- The columns whose values a proof sends: all but the first of each mask. -/
def sent : List ℕ := (List.range S.columns).filter fun c => ∀ k < S.mixes, c ≠ S.first k
end Sizes

/-! ## Laws -/

/-- The weights of places, the weights of products of two places, and the constant. -/
abbrev Law := (ℕ → F) × (ℕ × ℕ → F) × F
def entry (p : ℕ) : Law := (Pi.single p 1, 0, 0)
def times (p p' : ℕ) : Law := (0, Pi.single (p, p') 1, 0)
def const (a : F) : Law := (0, 0, a)
/-- The combination of laws with the coefficients γ. -/
def mixed (laws : List Law) (γ : List F) : Law := (List.zipWith (· • ·) γ laws).sum
/-- A law less its constant, spread over the columns: a term takes the weight L of its column and reads the rows. Products are
read at the listed pairs of rows. -/
def Law.spread {A : Type} [CommRing A] [Algebra F A] (g : Law) (rows : ℕ) (pairs : List (ℕ × ℕ)) (L row : ℕ → A) : A :=
  ∑ p ∈ range (17 * rows), g.1 p • (L (p % 17) * row (p / 17)) +
  (pairs.map fun r => ∑ c ∈ range 17, g.2.1 (17 * r.1 + c, 17 * r.2 + c) • (L c * row r.1 * row r.2)).sum
/-- All terms of the law lie at places of the rows and at listed pairs, so spread drops none. -/
def Law.Placed (g : Law) (rows : ℕ) (pairs : List (ℕ × ℕ)) : Prop :=
  (∀ p, g.1 p ≠ 0 → p < 17 * rows) ∧ ∀ x, g.2.1 x ≠ 0 → x.1 % 17 = x.2 % 17 ∧ (x.1 / 17, x.2 / 17) ∈ pairs

/-! ## Hashes and challenges -/
variable (H : Hash) (S : Sizes) (ctx : Bytes)

/-- The coins of a block. -/
def coins (seed : Bytes) : Flow := H "glaze-joined/block-coins" (strings [ctx, seed])
def blockDigest (root : Bytes) (test : List F) : Bytes := short H S.hash "glaze-joined/block-digest" (encodeString ctx ++ root ++ elements test)
def testChallenge (root : Bytes) : Option (List (List F)) :=
  Glaze.Argument.matrix (H "glaze-joined/degree-test" (strings [ctx, root])) S.tests S.lines
def treeLeaf (p : ℕ) (values : List F) : Bytes := short H S.hash "glaze-joined/tree-leaf"
  (encodeString (le 1 ctx.length ++ ctx ++ zeros (136 - ctx.length)) ++ le 4 p ++ elements values)
def treeNode (l r : Bytes) : Bytes := short H S.hash "glaze-joined/tree-node" (l ++ r)
/-- The combined laws, after the transcript T under the label l. -/
def combinations (laws : List Law) (l : String) (T : Bytes) : Option (List Law) :=
  (Glaze.Argument.matrix (challenges H l T "combinations") S.mixes laws.length).map (·.map (mixed laws))
/-- The stream of a counter, and the test of its work. -/
def counted (l : String) (T : Bytes) (step : String) (n : ℕ) : Flow := H step (read (challenges H l T "work") 0 64 ++ eight n)
def Works (f : Flow) (work : ℕ) : Prop := number (read f 0 4) % 2 ^ work = 0
/-- The first n distinct values that are kept, from the fifth byte on, if the draws give that many. -/
def distinct {α : Type} (draw : Reads α) (keep : α → Prop) (n : ℕ) : Option (List α) :=
  if h : ∃ m, ∃ p ∈ many m draw 4, (fresh keep p.1).length = n then (many (Nat.find h) draw 4).map (fresh keep ·.1) else none
def points (f : Flow) : Option (List F) := distinct (sample f) (2 ^ 20 ≤ ·.val) S.points
/-- The positions, rising. -/
def positions (f : Flow) : Option (List ℕ) :=
  (distinct (fun a => some (number (read f a 4) % 2 ^ 14, a + 4)) (fun _ => True) S.positions).map fun l => (List.range (2 ^ 14)).filter (· ∈ l)
/-- The point of position p. -/
def point (p : ℕ) : F := 7 ^ 1000003 * (148483674554 ^ 8) ^ (p % 32 * 512 + p / 32)
/-- Height and index of each node that an opening sends: level by level, the siblings that the positions do not give. -/
def wanted (l : List ℕ) : List (ℕ × ℕ) := (List.range 14).flatMap fun h =>
  let known := (l.map (· / 2 ^ h)).dedup
  (known.filter (· ^^^ 1 ∉ known)).map fun i => (h, i ^^^ 1)

/-! ## The verifier -/

/-- A reader that goes on after a bad read: its place is then none, and each value is d. -/
abbrev Soft := StateM (Option ℕ)
def soft {α : Type} (p : Reads α) (d : α) : Soft α := fun s => match s.bind p with | some (x, a) => (x, some a) | none => (d, none)
def softs {α : Type} (n : ℕ) (p : Soft α) : Soft (List α) := (List.replicate n ()).mapM fun _ => p
def readF (B : Bytes) (n : ℕ) : Soft (List F) := softs n (soft (element B) 0)
def readB (B : Bytes) (n : ℕ) : Soft Bytes := softs n (soft (octet B) 0)
def readN (B : Bytes) (n : ℕ) : Soft ℕ := soft (bits B n) 0
/-- All reads were good, they end in the last byte of B, and the bits after them are zero. -/
def Ended (B : Bytes) (s : Option ℕ) : Prop := ∃ a ∈ s, (a + 7) / 8 = B.length ∧ number B / 2 ^ a = 0

section
variable (pairs : List (ℕ × ℕ)) (off : ℕ → F) (g q : List (List F)) (e : List F)
/-- The value at x of the polynomial with the coefficients 1, 2, … in q, whose values at 1 to 17 sum to t. -/
def whole (q : List F) (t x : F) : F := eval q x * x + (t - ∑ h ∈ range 17, eval q (h + 1 : ℕ) * (h + 1 : ℕ)) / 17
/-- The values of all columns at all points. Those that were sent stand in a row, and the first column of mask k is solved from
polynomial k and the combined law k. A row is its column plus the polynomial with the offsets at 1 to 17 and zeros after them. -/
def solved (laws : List Law) (sent : List F) : List F := (List.range S.points).flatMap fun i =>
  let x := e.getD i 0
  let given (c : ℕ) := sent.getD (i * S.sent.length + S.sent.idxOf c) 0
  let row (r : ℕ) := given (1 + r) + ∑ c ∈ range 17, off (17 * r + c) * lagrange S.layer c x
  (List.range S.columns).map fun c => match (List.range S.mixes).find? (S.first · = c) with
    | none => given c
    | some k => let law := laws.getD k 0
      whole (q.getD k []) (-law.2.2) x - law.spread S.rows pairs (lagrange 17 · x) row -
        ∑ j ∈ Ico 1 S.wide, given (c + j) * x ^ (if j + 1 < S.wide then 17 * j else 17 * j - S.down)
variable (test v masked : List F)
/-- The value at x of the combination of layer k that was sent for point i. -/
def combined (x : F) (i k : ℕ) : F :=
  ∑ c ∈ range S.across, (if k * S.across + c < S.columns then lagrange S.span c x * v.getD (i * S.columns + (k * S.across + c)) 0 else 0) +
  ∑ t ∈ range S.positions, lagrange S.span (S.across + t) x * masked.getD ((i * S.layers + k) * S.positions + t) 0
/-- The values in the leaf at x: for each layer the 17 opened lines and those that make each combination true, and then the
masks that make the degree test true. -/
def leafValues (opened : List F) (x : F) : List F :=
  let powers : Matrix (Fin S.points) (Fin S.points) F := fun i j => e.getD i 0 ^ (17 + j.val)
  let lines := (List.range S.layers).flatMap fun k => let top := part opened (17 * k) 17
    top ++ List.ofFn (powers⁻¹.mulVec fun i => combined S v masked x i k - eval top (e.getD i 0))
  lines ++ (List.range S.tests).map fun k =>
    eval (part test (k * S.span) S.span) x - ∑ i ∈ range S.lines, (g.getD k []).getD i 0 * lines.getD i 0
end

/-- The verifier after the combinations, on the combined laws, the transcript T under the label l, and the proof B from place s on. It
gives the count of nodes and the place after them, or none if the work or the opening fails. -/
def check (pairs : List (ℕ × ℕ)) (root : Bytes) (test : List F) (off : ℕ → F) (laws : List Law) (l : String) (T B : Bytes)
    (s : Option ℕ) : Option (Option (ℕ × Option ℕ)) := do
  let ((q, n), s) := (do pure (← softs S.mixes (readF B S.degree), ← readN B 32) : Soft _) s
  let T := T ++ q.flatMap (taggedF "polynomial")
  let f := counted H l T "glaze-joined/points" n
  if ¬ Works f 8 then pure none else
  let e ← points S f
  let ((sent, masked, n'), s) :=
    (do pure (← readF B (S.points * (S.columns - S.mixes)), ← readF B (S.points * S.layers * S.positions), ← readN B 32) : Soft _) s
  let v := solved S pairs off q e laws sent
  let T := T ++ taggedN "counter" n ++ taggedF "values" v ++ taggedF "masked values" masked
  let f := counted H l T "glaze-joined/positions" n'
  if ¬ Works f 14 then pure none else
  let places ← positions S f
  let ((opened, nodes), s) :=
    (do pure (← readF B (S.positions * (S.layers * 17)), ← softs (wanted places).length (readB B S.hash)) : Soft _) s
  let γ ← testChallenge H S ctx root
  let leaves := places.zipIdx.map fun (p, n) =>
    (p, treeLeaf H S ctx p (leafValues S γ e test v masked (part opened (n * (S.layers * 17)) (S.layers * 17)) (point p)))
  pure (if (List.range 14).foldlM (fun s _ => Glaze.Argument.climb (treeNode H S) s.1 s.2) (leaves, nodes) = some ([(0, root)], [])
    then some (nodes.length, s) else none)

/-! ## The prover -/

def poly (c : List F) : F[X] := ∑ i ∈ range c.length, C (c.getD i 0) * X ^ i
/-- The polynomial of degree below n with the values v at 1, 2, …, and zeros after them. -/
def through (n : ℕ) (v : List F) : F[X] := Lagrange.interpolate (range n) (fun i => ((i + 1 : ℕ) : F)) (v.getD · 0)
def coeffs (n : ℕ) (p : F[X]) : List F := (List.range n).map p.coeff
/-- The secrets of a block: the blind and the rows, the masks, the values that hide the cuts of a mask, the further values of each
line, and the masks of the degree test. -/
structure Sealed where
  (rows masks : List (List F))
  cuts : List (List (List F))
  (more hide : List (List F))
/-- The draws for the values w at all places, in order. -/
def sealing (w : List F) (f : Flow) : Reads Sealed := do
  let blind ← many S.layer (sample f)
  let rows ← (List.range S.rows).mapM fun r => (fun x => coeffs S.layer (through S.layer (part w (17 * r) 17 ++ x))) <$> many S.points (sample f)
  let masks ← many S.mixes ((fun m => m.set 0 (m.getD 0 0 - (∑ h ∈ range 17, eval m (h + 1 : ℕ)) / 17)) <$> many (S.degree + 1) (sample f))
  let cuts ← many S.mixes (many (S.wide - 1) (many S.points (sample f)))
  let more ← many S.lines (many S.positions (sample f))
  pure ⟨blind :: rows, masks, cuts, more, ← many S.tests (many S.span (sample f))⟩
namespace Sealed
variable (x : Sealed)
/-- Coefficient r of column g. A mask is cut into columns of 17 coefficients, and its last column lies lower. -/
def column (g r : ℕ) : F :=
  if g ≤ S.rows then (x.rows.getD g []).getD r 0 else if S.columns ≤ g then 0 else
  let k := (g - 1 - S.rows) / S.wide; let c := (g - 1 - S.rows) % S.wide
  let low := if c + 1 < S.wide then 0 else S.down
  let hidden (c i : ℕ) := ((x.cuts.getD k []).getD c []).getD i 0
  (if low ≤ r ∧ (r < 17 ∨ c + 1 = S.wide) then (x.masks.getD k []).getD (17 * c + r - low) 0 else 0) +
    (if c + 1 < S.wide ∧ 17 ≤ r then hidden c (r - 17) else 0) - if 1 ≤ c ∧ low ≤ r then hidden (c - 1) (r - low) else 0
/-- The coefficients of line i, and the polynomials whose values fill the leaves. -/
def line (i : ℕ) : List F := coeffs S.span <| through S.span <|
  (List.range S.across).map (fun c => x.column S (i / S.layer * S.across + c) (i % S.layer)) ++ x.more.getD i []
def polys : List (List F) := (List.range S.lines).map (x.line S) ++ x.hide
def leaf (p : ℕ) : Bytes := treeLeaf H S ctx p ((x.polys S).map (eval · (point p)))
def test (γ : List (List F)) : List F := (List.range S.tests).flatMap fun k => (List.range S.span).map fun t =>
  (x.hide.getD k []).getD t 0 + ∑ i ∈ range S.lines, (γ.getD k []).getD i 0 * (x.line S i).getD t 0
end Sealed
/-- The node at height h and index i over these leaves. -/
def grown (leaf : ℕ → Bytes) : ℕ → ℕ → Bytes
  | 0, i => leaf i
  | h + 1, i => treeNode H S (grown leaf h (2 * i)) (grown leaf h (2 * i + 1))
/-- A block on a cap, the 512 nodes at height 5 in a row: its secrets, its root and its degree test. -/
structure Held where
  sealed : Sealed
  (cap root : Bytes)
  test : List F
def onCap (x : Sealed) (cap : Bytes) : Option Held :=
  let root := grown H S ((cut S.hash 512 cap)[·]!) 9 0
  (testChallenge H S ctx root).map fun γ => ⟨x, cap, root, x.test S γ⟩
/-- The block on the values w and the stream f from place i on, with a cap that was kept, and with the cap of its own leaves. -/
def reopen (w : List F) (f : Flow) (i : ℕ) (cap : Bytes) : Option Held := do onCap H S ctx (← sealing S w f i).1 cap
def commit (w : List F) (f : Flow) (i : ℕ) : Option Held := do
  let x := (← sealing S w f i).1
  onCap H S ctx x ((List.range 512).flatMap (grown H S (x.leaf H S ctx) 5))
def Held.digest (c : Held) : Bytes := blockDigest H S ctx c.root c.test
def bitsF (v : List F) : List Bool := v.flatMap (integerToBits ·.val 44)
/-- The least counter below 2^24 that does the work. -/
def leastOf (good : ℕ → Prop) : Option ℕ :=
  haveI := propDecidable (∃ n, n < 2 ^ 24 ∧ good n); if h : ∃ n, n < 2 ^ 24 ∧ good n then some (Nat.find h) else none
def least (l : String) (T : Bytes) (step : String) (work : ℕ) : Option ℕ := leastOf fun n => Works (counted H l T step n) work
/-- The prover after the combinations. It gives the bits that it adds to the proof, or none if the work runs out. -/
def finish (pairs : List (ℕ × ℕ)) (c : Held) (off : ℕ → F) (laws : List Law) (l : String) (T : Bytes) : Option (Option (List Bool)) := do
  let x := c.sealed
  let row (r : ℕ) := poly (x.rows.getD (1 + r) []) + through S.layer ((List.range 17).map fun c => off (17 * r + c))
  let q := (List.range S.mixes).map fun k => (coeffs (S.degree + 1) (poly (x.masks.getD k []) +
    (laws.getD k 0).spread S.rows pairs (fun c => through 17 (.replicate c 0 ++ [1])) row)).tail
  let T := T ++ q.flatMap (taggedF "polynomial")
  let some n := least H l T "glaze-joined/points" 8 | pure none
  let e ← points S (counted H l T "glaze-joined/points" n)
  let v (y : F) (g : ℕ) := ∑ r ∈ range S.layer, y ^ r * x.column S g r
  let masked := e.flatMap fun y => (List.range S.layers).flatMap fun k => (List.range S.positions).map fun t =>
    ∑ r ∈ range S.layer, y ^ r * (x.more.getD (k * S.layer + r) []).getD t 0
  let T := T ++ taggedN "counter" n ++ taggedF "values" (e.flatMap fun y => (List.range S.columns).map (v y)) ++ taggedF "masked values" masked
  let some n' := least H l T "glaze-joined/positions" 14 | pure none
  let places ← positions S (counted H l T "glaze-joined/positions" n')
  let opened := places.flatMap fun p => (List.range S.layers).flatMap fun k => (List.range 17).map fun r =>
    eval (x.line S (k * S.layer + r)) (point p)
  let nodes := (wanted places).flatMap fun (h, i) =>
    if h < 5 then grown H S (x.leaf H S ctx) h i else grown H S ((cut S.hash 512 c.cap)[·]!) (h - 5) i
  pure (some (bitsF q.flatten ++ integerToBits n 32 ++ bitsF (e.flatMap fun y => S.sent.map (v y)) ++ bitsF masked ++
    integerToBits n' 32 ++ bitsF opened ++ bytesToBits nodes))

end Refine.GlazeJoined
