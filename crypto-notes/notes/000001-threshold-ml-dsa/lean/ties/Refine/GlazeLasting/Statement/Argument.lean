import Refine.GlazeJoined.Statement.Proofs
/-! # The argument on rows of W places and 2^L leaves (section 8 of specs/glaze-lasting.md)

The text is that of Refine.GlazeJoined.Statement.Argument, whose laws, readers and polynomials it takes, with the width and the depth as parameters.
Verifier and prover come in two parts, since the tossed proof takes coefficients and positions from outside. -/
noncomputable section
namespace Refine.GlazeLasting.Argue
open Finset Classical Rust
open Polynomial (C X)
open scoped Polynomial
open Common (Bytes)
open Fips204 (integerToBits bytesToBits)
open Fips204.Keccak (encodeString)
open Mldsa (read)
open Glaze (F Hash Flow strings eight Holds)
open Glaze.Argument (Reads many elements taggedF taggedN challenges sample eval lagrange part)
open GlazeJoined (Law mixed short zeros cut counted Works distinct softs readF readB readN poly through coeffs bitsF least Padded)

/-- Bytes of a digest, rows, layers, points, combinations, positions and polynomials of the degree test. -/
structure Sizes (W L : ℕ) where (hash rows layers points mixes positions tests : ℕ)
variable {W L : ℕ}
namespace Sizes
variable (S : Sizes W L)
/-- The coefficients of a column, the degree of a mask and its columns, and the rows by which its last column lies lower. -/
def layer : ℕ := W + S.points
def degree : ℕ := 2 * (S.layer - 1) + (W - 1)
def wide : ℕ := (S.degree + 1 - S.points + (W - 1)) / W
def down : ℕ := W * S.wide + S.points - S.degree - 1
/-- All columns (the blind one, the rows, the masks), the first column of mask k, and the columns of a layer. -/
def columns : ℕ := 1 + S.rows + S.mixes * S.wide
def first (k : ℕ) : ℕ := 1 + S.rows + S.wide * k
def across : ℕ := (S.columns + S.layers - 1) / S.layers
/-- The lines of all layers, and the coefficients of a line. -/
def lines : ℕ := S.layers * S.layer
def span : ℕ := S.across + S.positions
/-- The columns whose values a proof sends: all but the first of each mask. -/
def sent : List ℕ := (List.range S.columns).filter fun c => ∀ k < S.mixes, c ≠ S.first k
end Sizes

/-- A law less its constant, spread over the W columns: a term takes the weight u of its column and reads the rows. Products are read at the listed
pairs of rows. -/
def _root_.Refine.GlazeJoined.Law.spreadOn {A : Type} [CommRing A] [Algebra F A] (g : Law) (W rows : ℕ) (pairs : List (ℕ × ℕ)) (u row : ℕ → A) : A :=
  ∑ p ∈ range (W * rows), g.1 p • (u (p % W) * row (p / W)) +
  (pairs.map fun r => ∑ c ∈ range W, g.2.1 (W * r.1 + c, W * r.2 + c) • (u c * row r.1 * row r.2)).sum
/-- All terms of the law lie at places of the rows and at listed pairs, so spreadOn drops none. -/
def _root_.Refine.GlazeJoined.Law.PlacedOn (g : Law) (W rows : ℕ) (pairs : List (ℕ × ℕ)) : Prop :=
  (∀ p, g.1 p ≠ 0 → p < W * rows) ∧ ∀ x, g.2.1 x ≠ 0 → x.1 % W = x.2 % W ∧ (x.1 / W, x.2 / W) ∈ pairs

/-! ## Hashes and challenges -/
variable (H : Hash) (S : Sizes W L) (ctx : Bytes)

def blockDigest (root : Bytes) (test : List F) : Bytes := short H S.hash "glaze-joined/block-digest" (encodeString ctx ++ root ++ elements test)
def testChallenge (root : Bytes) : Option (List (List F)) :=
  Glaze.Argument.matrix (H "glaze-joined/degree-test" (strings [ctx, root])) S.tests S.lines
def treeLeaf (p : ℕ) (values : List F) : Bytes := short H S.hash "glaze-joined/tree-leaf"
  (encodeString (le 1 ctx.length ++ ctx ++ zeros (136 - ctx.length)) ++ le 4 p ++ elements values)
def treeNode (l r : Bytes) : Bytes := short H S.hash "glaze-joined/tree-node" (l ++ r)
/-- The combined laws, after the transcript T under the label l. -/
def combinations (laws : List Law) (l : String) (T : Bytes) : Option (List Law) :=
  (Glaze.Argument.matrix (challenges H l T "combinations") S.mixes laws.length).map (·.map (mixed laws))
def points (f : Flow) : Option (List F) := distinct (sample f) (2 ^ 20 ≤ ·.val) S.points
/-- The positions of a plain proof, rising. -/
def positions (f : Flow) : Option (List ℕ) :=
  (distinct (fun a => some (number (read f a 4) % 2 ^ L, a + 4)) (fun _ => True) S.positions).map fun l => (List.range (2 ^ L)).filter (· ∈ l)
/-- The point of position p among 2^L. -/
def point (L p : ℕ) : F := 7 ^ 1000003 * (148483674554 ^ 2 ^ (17 - L)) ^ (p % 32 * 2 ^ (L - 5) + p / 32)
/-- Height and index of each node that an opening sends: level by level, the siblings that the positions do not give. -/
def wanted (L : ℕ) (l : List ℕ) : List (ℕ × ℕ) := (List.range L).flatMap fun h =>
  let known := (l.map (· / 2 ^ h)).dedup
  (known.filter (· ^^^ 1 ∉ known)).map fun i => (h, i ^^^ 1)

/-! ## The verifier -/
section
variable (pairs : List (ℕ × ℕ)) (off : ℕ → F) (g q : List (List F)) (e : List F)
/-- The value at x of the polynomial with the coefficients 1, 2, … in q, whose values at 1 to W sum to t. -/
def whole (W : ℕ) (q : List F) (t x : F) : F := eval q x * x + (t - ∑ h ∈ range W, eval q (h + 1 : ℕ) * (h + 1 : ℕ)) / W
/-- The values of all columns at all points. Those that were sent stand in a row, and the first column of mask k is solved from
polynomial k and the combined law k. A row is its column plus the polynomial with the offsets at 1 to W and zeros after them. -/
def solved (laws : List Law) (sent : List F) : List F := (List.range S.points).flatMap fun i =>
  let x := e.getD i 0
  let given (c : ℕ) := sent.getD (i * S.sent.length + S.sent.idxOf c) 0
  let row (r : ℕ) := given (1 + r) + ∑ c ∈ range W, off (W * r + c) * lagrange S.layer c x
  (List.range S.columns).map fun c => match (List.range S.mixes).find? (S.first · = c) with
    | none => given c
    | some k => let law := laws.getD k 0
      whole W (q.getD k []) (-law.2.2) x - law.spreadOn W S.rows pairs (lagrange W · x) row -
        ∑ j ∈ Ico 1 S.wide, given (c + j) * x ^ (if j + 1 < S.wide then W * j else W * j - S.down)
variable (test v masked : List F)
/-- The value at x of the combination of layer k that was sent for point i. -/
def combined (x : F) (i k : ℕ) : F :=
  ∑ c ∈ range S.across, (if k * S.across + c < S.columns then lagrange S.span c x * v.getD (i * S.columns + (k * S.across + c)) 0 else 0) +
  ∑ t ∈ range S.positions, lagrange S.span (S.across + t) x * masked.getD ((i * S.layers + k) * S.positions + t) 0
/-- The values in the leaf at x: for each layer the W opened lines and those that make each combination true, and then the
masks that make the degree test true. -/
def leafValues (opened : List F) (x : F) : List F :=
  let powers : Matrix (Fin S.points) (Fin S.points) F := fun i j => e.getD i 0 ^ (W + j.val)
  let lines := (List.range S.layers).flatMap fun k => let top := part opened (W * k) W
    top ++ List.ofFn (powers⁻¹.mulVec fun i => combined S v masked x i k - eval top (e.getD i 0))
  lines ++ (List.range S.tests).map fun k =>
    eval (part test (k * S.span) S.span) x - ∑ i ∈ range S.lines, (g.getD k []).getD i 0 * lines.getD i 0
end

/-- The verifier from the combined laws to the values at the points, on the transcript T under the label l and the proof B from place s on. It gives
the points, the values, the masked values, the transcript and the place after them, or none if the work fails. -/
def checkFront (pairs : List (ℕ × ℕ)) (off : ℕ → F) (laws : List Law) (l : String) (T B : Bytes) (s : Option ℕ) :
    Option (Option (List F × List F × List F × Bytes × Option ℕ)) :=
  let q := softs S.mixes (readF B S.degree) s
  let n := readN B 32 q.2
  let T := T ++ q.1.flatMap (taggedF "polynomial")
  if ¬ Works (counted H l T "glaze-joined/points" n.1) 8 then some none else (points S (counted H l T "glaze-joined/points" n.1)).map fun e =>
    let sent := readF B (S.points * (S.columns - S.mixes)) n.2
    let m := readF B (S.points * S.layers * S.positions) sent.2
    let v := solved S pairs off q.1 e laws sent.1
    some (e, v, m.1, T ++ taggedN "counter" n.1 ++ taggedF "values" v ++ taggedF "masked values" m.1, m.2)
/-- The test of the opening at the positions P under the coefficients γ: the count of nodes and the place after them, or none. -/
def checkBack (root : Bytes) (test : List F) (γ : List (List F)) (e v m : List F) (P : List ℕ) (B : Bytes) (s : Option ℕ) : Option (ℕ × Option ℕ) :=
  let o := readF B (S.positions * (S.layers * W)) s
  let d := softs (wanted L P).length (readB B S.hash) o.2
  let leaves := P.zipIdx.map fun (p, n) => (p, treeLeaf H S ctx p (leafValues S γ e test v m (part o.1 (n * (S.layers * W)) (S.layers * W)) (point L p)))
  if (List.range L).foldlM (fun s _ => Glaze.Argument.climb (treeNode H S) s.1 s.2) (leaves, d.1) = some ([(0, root)], []) then some (d.1.length, d.2) else none
/-- Both parts, with positions after 14 bits of work and coefficients from the root. -/
def check (pairs : List (ℕ × ℕ)) (root : Bytes) (test : List F) (off : ℕ → F) (laws : List Law) (l : String) (T B : Bytes)
    (s : Option ℕ) : Option (Option (ℕ × Option ℕ)) := checkFront H S pairs off laws l T B s >>= fun
  | none => some none
  | some (e, v, m, T, s) =>
    let n := readN B 32 s
    if ¬ Works (counted H l T "glaze-joined/positions" n.1) 14 then some none else
    positions S (counted H l T "glaze-joined/positions" n.1) >>= fun P =>
      (testChallenge H S ctx root).map fun γ => checkBack H S ctx root test γ e v m P B n.2

/-! ## The prover -/

/-- The secrets of a block: the blind and the rows, the masks, the values that hide the cuts of a mask, the further values of each
line, and the masks of the degree test. -/
structure Sealed where
  (rows masks : List (List F))
  cuts : List (List (List F))
  (more hide : List (List F))
/-- The draws for the values w at all places, in order. -/
def sealing (w : List F) (f : Flow) : Reads Sealed := do
  let blind ← many S.layer (sample f)
  let rows ← (List.range S.rows).mapM fun r => (fun x => coeffs S.layer (through S.layer (part w (W * r) W ++ x))) <$> many S.points (sample f)
  let masks ← many S.mixes ((fun m => m.set 0 (m.getD 0 0 - (∑ h ∈ range W, eval m (h + 1 : ℕ)) / W)) <$> many (S.degree + 1) (sample f))
  let cuts ← many S.mixes (many (S.wide - 1) (many S.points (sample f)))
  let more ← many S.lines (many S.positions (sample f))
  pure ⟨blind :: rows, masks, cuts, more, ← many S.tests (many S.span (sample f))⟩
namespace Sealed
variable (x : Sealed)
/-- Coefficient r of column g. A mask is cut into columns of W coefficients, and its last column lies lower. -/
def column (g r : ℕ) : F :=
  if g ≤ S.rows then (x.rows.getD g []).getD r 0 else if S.columns ≤ g then 0 else
  let k := (g - 1 - S.rows) / S.wide; let c := (g - 1 - S.rows) % S.wide
  let low := if c + 1 < S.wide then 0 else S.down
  let hidden (c i : ℕ) := ((x.cuts.getD k []).getD c []).getD i 0
  (if low ≤ r ∧ (r < W ∨ c + 1 = S.wide) then (x.masks.getD k []).getD (W * c + r - low) 0 else 0) +
    (if c + 1 < S.wide ∧ W ≤ r then hidden c (r - W) else 0) - if 1 ≤ c ∧ low ≤ r then hidden (c - 1) (r - low) else 0
/-- The coefficients of line i, and the polynomials whose values fill the leaves. -/
def line (i : ℕ) : List F := coeffs S.span <| through S.span <|
  (List.range S.across).map (fun c => x.column S (i / S.layer * S.across + c) (i % S.layer)) ++ x.more.getD i []
def polys : List (List F) := (List.range S.lines).map (x.line S) ++ x.hide
def leaf (p : ℕ) : Bytes := treeLeaf H S ctx p ((x.polys S).map (eval · (point L p)))
def test (γ : List (List F)) : List F := (List.range S.tests).flatMap fun k => (List.range S.span).map fun t =>
  (x.hide.getD k []).getD t 0 + ∑ i ∈ range S.lines, (γ.getD k []).getD i 0 * (x.line S i).getD t 0
end Sealed
/-- The node at height h and index i over these leaves. -/
def grown (leaf : ℕ → Bytes) : ℕ → ℕ → Bytes
  | 0, i => leaf i
  | h + 1, i => treeNode H S (grown leaf h (2 * i)) (grown leaf h (2 * i + 1))
/-- A block on a cap, the nodes at height 5 in a row: its secrets, its root and its degree test. -/
structure Held where
  sealed : Sealed
  (cap root : Bytes)
  test : List F
/-- The cap over the leaves of a block, and the root over a cap. -/
def capOf (x : Sealed) : Bytes := (List.range (2 ^ (L - 5))).flatMap (grown H S (x.leaf H S ctx) 5)
def rootOf (cap : Bytes) : Bytes := grown H S ((cut S.hash (2 ^ (L - 5)) cap)[·]!) (L - 5) 0
/-- The block on a cap, under given coefficients and under those of its root. -/
def under (x : Sealed) (cap : Bytes) (γ : List (List F)) : Held := ⟨x, cap, rootOf H S cap, x.test S γ⟩
def onCap (x : Sealed) (cap : Bytes) : Option Held := (testChallenge H S ctx (rootOf H S cap)).map (under H S x cap)
def Held.digest (c : Held) : Bytes := blockDigest H S ctx c.root c.test

section
variable (pairs : List (ℕ × ℕ)) (c : Held) (off : ℕ → F) (laws : List Law) (l : String) (T : Bytes)
/-- Row r of the witness, and the sent polynomial of combination k. -/
def rowPoly (x : Sealed) (off : ℕ → F) (r : ℕ) : F[X] :=
  poly (x.rows.getD (1 + r) []) + through S.layer ((List.range W).map fun c => off (W * r + c))
def mixAt (k : ℕ) : List F := (coeffs (S.degree + 1) (poly (c.sealed.masks.getD k []) +
  (laws.getD k 0).spreadOn W S.rows pairs (fun c => through W (.replicate c 0 ++ [1])) (rowPoly S c.sealed off))).tail
/-- The value of column g at y, and the masked values there. -/
def sumAt (y : F) (g : ℕ) : F := ∑ r ∈ range S.layer, y ^ r * c.sealed.column S g r
def maskedAt (y : F) : List F := (List.range S.layers).flatMap fun k => (List.range S.positions).map fun t =>
  ∑ r ∈ range S.layer, y ^ r * (c.sealed.more.getD (k * S.layer + r) []).getD t 0
/-- The prover up to the values at the points: its bits and the transcript, or none if the work runs out. -/
def front : Option (Option (List Bool × Bytes)) :=
  let q := (List.range S.mixes).map (mixAt S pairs c off laws)
  let T := T ++ q.flatMap (taggedF "polynomial")
  match least H l T "glaze-joined/points" 8 with
  | none => some none
  | some n => (points S (counted H l T "glaze-joined/points" n)).map fun e => some
    (bitsF q.flatten ++ integerToBits n 32 ++ bitsF (e.flatMap fun y => S.sent.map (sumAt S c y)) ++ bitsF (e.flatMap (maskedAt S c)),
      T ++ taggedN "counter" n ++ taggedF "values" (e.flatMap fun y => (List.range S.columns).map (sumAt S c y)) ++
        taggedF "masked values" (e.flatMap (maskedAt S c)))
def openedAt (p : ℕ) : List F := (List.range S.layers).flatMap fun k => (List.range W).map fun r => eval (c.sealed.line S (k * S.layer + r)) (point L p)
def sentNode : ℕ × ℕ → Bytes := fun (h, i) =>
  if h < 5 then grown H S (c.sealed.leaf H S ctx) h i else grown H S ((cut S.hash (2 ^ (L - 5)) c.cap)[·]!) (h - 5) i
/-- The opening at the positions P. -/
def back (P : List ℕ) : List Bool := bitsF (P.flatMap (openedAt S c)) ++ bytesToBits ((wanted L P).flatMap (sentNode H S ctx c))
/-- Both parts, with positions after 14 bits of work. -/
def finish : Option (Option (List Bool)) := front H S pairs c off laws l T >>= fun
  | none => some none
  | some (b, T) => match least H l T "glaze-joined/positions" 14 with
    | none => some none
    | some n => (positions S (counted H l T "glaze-joined/positions" n)).map fun P => some (b ++ integerToBits n 32 ++ back H S ctx c P)
end

/-! ## How a prover's block reads -/

/-- Vectors of words hold these lists, and a table has so many rows of n values. -/
abbrev HoldRows (v : List (Aeneas.Std.alloc.vec.Vec glaze_proof.field.Fp)) (x : List (List F)) : Prop := List.Forall₂ (fun a b => Holds a.val b) v x
abbrev Shaped (x : List (List F)) (rows n : ℕ) : Prop := x.length = rows ∧ ∀ r ∈ x, r.length = n
/-- The lists of the secrets have their lengths. -/
structure Sealed.Sized (x : Sealed) (S : Sizes W L) : Prop where
  (rows : Shaped x.rows (S.rows + 1) S.layer) (masks : Shaped x.masks S.mixes (S.degree + 1))
  (cuts : x.cuts.length = S.mixes ∧ ∀ y ∈ x.cuts, Shaped y (S.wide - 1) S.points)
  (more : Shaped x.more S.lines S.positions) (hide : Shaped x.hide S.tests S.span)
/-- The prover's block c holds y. -/
structure HeldIs (c : glaze_joined.argument.Committed) (S : Sizes W L) (y : Held) : Prop where
  (sized : y.sealed.Sized S) (polys : HoldRows c.polys.val.val (y.sealed.rows ++ y.sealed.masks))
  (matrix : HoldRows c.batch.matrix.val ((List.range S.lines).map fun i => (List.range S.across).map fun k =>
    y.sealed.column S (i / S.layer * S.across + k) (i % S.layer)))
  (more : HoldRows c.batch.extra.val y.sealed.more) (lines : HoldRows c.batch.polys.val (y.sealed.polys S))
  (table : c.batch.table.val = [] ∧ c.batch.salts.val = [])
  (cap : y.cap.length = 2 ^ (L - 5) * S.hash ∧ ∃ v, c.batch.tree = .Cap v ∧ List.Forall₂ Padded v.val (cut S.hash (2 ^ (L - 5)) y.cap))
  (root : Padded c.batch.root y.root ∧ y.root.length = S.hash) (test : Holds c.batch.test.val y.test ∧ y.test.length = S.tests * S.span)

/-- The two layouts of a merged block. -/
def plain : Sizes 25 14 := ⟨48, 84, 3, 5, 5, 21, 17⟩
def tossed : Sizes 26 13 := ⟨48, 81, 3, 5, 5, 11, 12⟩

end Refine.GlazeLasting.Argue
