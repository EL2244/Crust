import Refine.LargeEngine.Statement.Rows
/-! # The check in one ring

The paragraphs on the vectors X and Y, levels, the test of form and the end in section 5 of specs/large-engine.md, at the holder with rank me. -/
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.program
open large_engine.check.rows (Read)
open Common (Bytes)
open Rust (le)

/-- The state in one ring: the weights of coordinates, the rows, S and Y of the whole entries, the two parts of X that are kept apart (each with
the place of its entry and its factor), the weights of the blocks of level 0, the weighted masks of a level and the weighted point of Z. -/
structure Sided (ρ : Ring) where
  values : List (Chk ρ)
  rows : Rowed ρ
  s : List (Ten ρ)
  y : List (Ten ρ)
  extra : List (Ten ρ × ℕ × Chk ρ)
  first : List (Chk ρ) := []
  kept : List (Chk ρ) := []
  claim : Chk ρ := 0

section
variable {ρ : Ring}
/-- The product of a functional with an element, as a functional. -/
def dual (τ x : Ten ρ) : Ten ρ := fun d => ∑ c ∈ range (coords ρ), x c * applied ρ τ (coord ρ (zed ρ ^ (c + d)))
/-- Elements of the check ring in turn, on one plane. -/
def laidOut (l : List (Chk ρ)) : Grid :=
  ⟨1, degreeOf ρ * l.length, fun _ j => coef ρ (l.getD (j / degreeOf ρ) 0) (j % degreeOf ρ)⟩
/-- The sum over the blocks m under b of f on entry r of block m, among n entries with each to a block. -/
def overBlocks {M : Type} [AddCommMonoid M] (n each b r : ℕ) (f : ℕ → ℕ → M) : M :=
  ∑ m ∈ range b, if m * each + r < n then f m (m * each + r) else 0
/-- The sum of f on the pairs of entries at one place of the blocks m and m'. -/
def crossing {M : Type} [AddCommMonoid M] (n each m m' : ℕ) (f : ℕ → ℕ → M) : M :=
  ∑ r ∈ range each, if m * each + r < n ∧ m' * each + r < n then f (m * each + r) (m' * each + r) else 0
end
/-- The stream of coins with this label. -/
def coinsOf (ρ : Ring) (label : String) (g : Bytes) : Source := (oracle label (g ++ le 1 (numberOf ρ)), 0)
/-- The wires that the check draws for test number i. -/
def testAt (P : Plan) (i : ℕ) : Test := P.tests.val.getD i ⟨.Bit, 0#usize, none⟩
def wiresAt (P : Plan) (i : ℕ) : Rows :=
  (testAt P i).rows.getD ⟨.new _, 0#usize, 0#usize, .new _, 0#usize, 0#usize, ⟨0#usize, 0#usize⟩⟩
/-- The test of form of a ring with this blind reads vector i. -/
def Tested (P : Plan) (ρ : Ring) (blind : Wire) (i : ℕ) : Prop := (nodeAt P i).ring = ρ ∧ Sliced (nodeAt P i).op ∧ i ≠ blind.val

section
variable (P : Plan) (pts : List Vector) (me : ℕ) {ρ : Ring}
/-- The weight of the holder at slot s, over all holders. -/
def ownWeight (ρ : Ring) (s : ℕ) : Pt ρ := weightAt ((List.range P.terms.n.val).map (pointAt P.terms ρ)) (slotAt ρ s) me
/-- A way to read slot s, and its sum over the slots at the holder. -/
def readAt (val : List (Chk ρ)) (r : Read) (s : ℕ) : Ten ρ := functional ρ (val.getD · 0) P.terms.slots.val s r
def atMe (val : List (Chk ρ)) (r : Read) : Ten ρ := fun c =>
  ∑ s ∈ range P.terms.slots.val, applied ρ (readAt P val r s) (coord ρ (ownWeight P me ρ s * zed ρ ^ c))
/-- The entries of the stars: a weight, a run turned by the place of the entry, and the coordinates of the right factor. -/
def starEntries (sets : List (Star × ℕ × Chk ρ)) : List (Chk ρ × Grid × (ℕ → ℤ)) := sets.flatMap fun x =>
  let (p, size) := (x.1.period.val, x.1.period.val * x.1.runs.val)
  (List.range size).map fun k => (x.2.2, (twice (gridAt pts x.1.x.val) (size * x.2.1 + k / p * p) p).part (k % p) p,
    ((gridAt pts x.1.s.val).val · (if countAt P x.1.s = size then k else size * x.2.1 + k)))

/-- The state after the notes, whose digest is g. -/
def Sided.start (ρ : Ring) (test : ℕ) (g : Bytes) : Option (Sided ρ) :=
  (rowsOf ρ P pts (coinsOf ρ "large-engine/weights" g)).map fun x =>
    let (val, rows, W) := (x.1.1, x.1.2, wiresAt P test)
    { values := val, rows, s := [0, 0, 0], y := [fun c => if c = 0 then 1 else 0, 0, tensor ρ (gridAt pts W.y0.val)]
      extra := [((rows.terms.map fun t => dual (atMe P me val t.1) t.2).sum, 0, 1),
        (dual (atMe P me val .Unit) (tensor ρ (gridAt pts W.x0.val)), 1, 1)] }

variable (S : Sided ρ)
def Sided.group (i : ℕ) : Grid × Grid × Chk ρ := S.rows.groups.getD i (.zero 0 0, .zero 0 0, 0)
def Sided.star (i : ℕ) : Chk ρ × Grid × (ℕ → ℤ) := (starEntries P pts S.rows.sets).getD i (0, .zero 0 0, 0)
/-- The groups of a block of level 0, and those of a block of level l. -/
def farIn (L : Lay) : ℕ := (if L.stay = 2 then L.blocks[1]! else 1) * L.each
def runIn (L : Lay) (l : ℕ) : ℕ := if l = 0 then farIn L else L.each
/-- The cross term of groups for the blocks m and m' of level l. In level 1 both sides run over the blocks of level 0. -/
def Sided.crossGroups (l m m' : ℕ) : Ten ρ :=
  let L := layout P.steps.val ρ; let before := if l = 0 then 1 else L.blocks[0]!; let n := S.rows.groups.length
  ∑ e' ∈ range before, (if l = 0 then 1 else S.first.getD e' 0) • ∑ r ∈ range (runIn L l), ∑ e ∈ range before,
    let (x, y) := (e * farIn L + m * runIn L l + r, e' * farIn L + m' * runIn L l + r)
    if x < n ∧ y < n then (S.group x).2.2 • tensor ρ ((S.group x).1.mul ρ (S.group y).2.1) else 0
def Sided.crossStars (m m' : ℕ) : Ten ρ := let L := layout P.steps.val ρ
  crossing L.stars (upTo L.stars L.blocks[0]!) m m' fun x y =>
    (S.star P pts x).1 • tensor ρ ((S.star P pts x).2.1.times ρ (elem ρ (S.star P pts y).2.2))
/-- X of whole entry a. -/
def Sided.left (a : ℕ) : Ten ρ :=
  dual (atMe P me S.values .Out) (S.s.getD a 0) + (S.extra.map fun x => if x.2.1 = a then x.1 else 0).sum
def Sided.cross (l m m' : ℕ) : Chk ρ := let L := layout P.steps.val ρ
  pairing ρ (atMe P me S.values .Out) ((if l < L.stay then S.crossGroups P l m m' else 0) + if l = 0 then S.crossStars P pts m m' else 0) +
    crossing S.s.length (upTo S.s.length L.blocks[l]!) m m' fun x y => pairing ρ (S.left P me x) (S.y.getD y 0)
/-- The value at node i of the polynomial of level l. -/
def Sided.valueAt (l i : ℕ) : Chk ρ := let b := (layout P.steps.val ρ).blocks[l]!; let w := basisAt ρ b (knot ρ i)
  if i < b then S.cross P pts me l i i else ∑ m ∈ range b, w.getD m 0 * ∑ m' ∈ range b, w.getD m' 0 * S.cross P pts me l m m'
/-- The terms of level l at the nodes 1 to 2 b - 2, less their weighted masks. -/
def Sided.level (test l : ℕ) : Grid × Sided ρ :=
  let (b, slots, low) := ((layout P.steps.val ρ).blocks[l]!, P.terms.slots.val, degreeOf ρ / coords ρ)
  let masks := gridAt pts ((wiresAt P test).masks.val[l]!).val
  let kept := (List.range (2 * b - 2)).map fun i =>
    joinOf ρ (scaled ρ (tensor ρ (masks.part (low * (i / slots)) low)) (ownWeight P me ρ (i % slots)))
  (laidOut ((List.range (2 * b - 2)).map fun i => S.valueAt P pts me l (i + 1) - kept.getD i 0), { S with kept })

/-- Z at the coin, from the sums of the terms and the weights of the 2 b - 1 nodes. -/
def Sided.moved (b : ℕ) (sums : Grid) (wide : List (Chk ρ)) : Chk ρ :=
  let full := fun i => S.kept.getD i 0 + applied ρ (rootOf ρ ^ ·) (coord ρ (ownWeight P me ρ 0)) * ofCoefs ρ fun k => sums.val 0 (degreeOf ρ * i + k)
  ∑ i ∈ range (2 * b - 2), wide.getD (i + 1) 0 * full i + wide.getD 0 0 * (S.claim - ∑ i ∈ range (b - 1), full i)
/-- The whole entries, folded under the weights of the blocks. -/
def Sided.fold (w : List (Chk ρ)) : Sided ρ :=
  let each := upTo S.s.length w.length
  let folded := fun l : List (Ten ρ) => (List.range each).map fun r => overBlocks l.length each w.length r fun m i => w.getD m 0 • l.getD i 0
  { S with s := folded S.s, y := folded S.y
           extra := S.extra.map fun x => (w.getD (x.2.1 / each) 0 • x.1, x.2.1 % each, x.2.2 * w.getD (x.2.1 / each) 0) }
/-- The folded entries of the stars join the whole ones. -/
def Sided.spreadStars (w : List (Chk ρ)) : Sided ρ :=
  let n := (layout P.steps.val ρ).stars; let each := upTo n w.length
  { S with
    first := w
    s := S.s ++ (List.range each).map fun r => overBlocks n each w.length r fun m i =>
      ((S.star P pts i).1 * w.getD m 0) • tensor ρ (S.star P pts i).2.1
    y := S.y ++ (List.range each).map fun r => overBlocks n each w.length r fun m i c => w.getD m 0 * (S.star P pts i).2.2 c }
/-- Each group takes the weight of its block in level l. -/
def Sided.weigh (l : ℕ) (w : List (Chk ρ)) : Sided ρ :=
  { S with rows.groups := S.rows.groups.mapIdx fun i x =>
      (x.1, x.2.1, x.2.2 * w.getD (i / runIn (layout P.steps.val ρ) l % w.length) 0) }
/-- One entry for each lane of each folded group joins the whole ones, under the weights w of the right factors. -/
def Sided.spreadGroups (w : List (Chk ρ)) : Sided ρ :=
  let L := layout P.steps.val ρ; let n := S.rows.groups.length
  let each := fun f : ℕ → ℕ → Ten ρ => (List.range L.each).flatMap fun r => (List.range L.width).map (f r)
  { S with
    rows.groups := []
    s := S.s ++ each fun r t c => overBlocks n L.each w.length r (fun _ i => (S.group i).2.2 * (S.group i).1.val c t) * ex ρ ^ t
    y := S.y ++ each fun r t c => overBlocks n L.each w.length r fun m i => w.getD m 0 * (S.group i).2.1.val c t }
/-- The sums of level l and the digest after them: whether the coin misses all nodes, and the folded state. -/
def Sided.takeLevel (l : ℕ) (sums : Grid) (g : Bytes) : Option (Bool × Sided ρ) :=
  (drawChk ρ (coinsOf ρ "large-engine/coin" g)).map fun x =>
    let L := layout P.steps.val ρ; let b := L.blocks[l]!; let w := basisAt ρ b x.1
    let S := Sided.fold { S with claim := S.moved P me b sums (basisAt ρ (2 * b - 1) x.1) } w
    let S := if l = 0 then S.spreadStars P pts w else S
    let S := if l < L.stay then S.weigh P l w else S
    let S := if l + 1 = L.stay then S.spreadGroups P (if l = 1 then S.first.flatMap fun a => w.map (a * ·) else w) else S
    (decide (¬ MeetsNode ρ x.1), S)

/-- The runs of vector i under their weights, and for single wires under second weights. -/
def formTerms (ρ : Ring) (i : ℕ) : Coins (List (Ten ρ × Ten ρ)) :=
  let (low, x) := (degreeOf ρ / coords ρ, gridAt pts i)
  (List.range (upTo x.count low)).mapM fun k => do
    let t := tensor ρ (x.part (low * k) (min low (x.count - low * k)))
    let a ← drawChk ρ
    if Single (nodeAt P i).shape then (fun b => (a • t, b • t)) <$> (drawChk ρ : Coins _) else pure (a • t, 0)
/-- The points of the test of form in a ring with rows. -/
def formOf (ρ : Ring) (test : ℕ) (g : Bytes) : Option Grid :=
  let blind := (testAt P test).form
  ((((List.range P.nodes.val.length).filter (Tested P ρ blind)).mapM (formTerms P pts ρ) : Coins _) (coinsOf ρ "large-engine/form" g)).map fun x =>
    let t := x.1.flatten
    (splitOf ρ (joinOf ρ (scaled ρ (t.map (·.2)).sum (pointAt P.terms ρ me ^ (P.terms.slots.val - 1)) + (t.map (·.1)).sum))).addScaled
      (gridAt pts blind.val) 1
/-- The points of Y. -/
def Sided.opened : Grid := ⟨coords ρ, degreeOf ρ, fun c => coef ρ (S.y.getD 0 0 c)⟩
/-- The term of E, from the slots of Y. -/
def Sided.blind (test : ℕ) (slots : Grid) : Grid :=
  let W := wiresAt P test; let β := tensor ρ (gridAt pts W.beta.val)
  let shown := fun s => scaled ρ (fun c => ofCoefs ρ (slots.val (coords ρ * s + c))) (ownWeight P me ρ s)
  let onY := fun r x => dual (∑ s ∈ range P.terms.slots.val, dual (readAt P S.values r s) (shown s)) x
  let factor := fun i => (S.extra.getD i (0, 0, 0)).2.2
  let x := (S.rows.terms.map fun t => onY t.1 (factor 0 • t.2)).sum + onY .Unit (factor 1 • tensor ρ (gridAt pts W.x0.val)) + onY .Out (S.s.getD 0 0)
  laidOut [pairing ρ x β - (joinOf ρ β * S.claim + joinOf ρ (scaled ρ (tensor ρ (gridAt pts W.last.val)) (ownWeight P me ρ 0)))]
end
/-- E and the value of its mask add up to zero. -/
def Passes (ρ : Ring) (value e : Grid) : Prop := Vanishes ρ (joinOf ρ (tensor ρ value) + ofCoefs ρ (e.val 0))

/-- A set of a star lies in its wires. -/
def SetOk (P : Plan) (ρ : Ring) (x : Star) (g : ℕ) : Prop := ρ ≠ .Q ∧ (x.period.val = 128 ∨ x.period.val = 256) ∧ 1 ≤ x.runs.val ∧
  (∃ s, Has P x.x ρ (countAt P x.x) s) ∧ (∃ s, Has P x.s ρ (countAt P x.s) s) ∧ x.period.val * x.runs.val * (g + 1) ≤ countAt P x.x ∧
  (countAt P x.s = x.period.val * x.runs.val ∨ countAt P x.s = countAt P x.x)
/-- The sizes of a state in which l levels are folded. If sent holds, the terms of level l are formed. -/
structure Staged (P : Plan) {ρ : Ring} (S : Sided ρ) (l : ℕ) (sent : Prop) : Prop where
  values : S.values.length = P.terms.slots.val * coords ρ
  entries : S.y.length = S.s.length ∧ 1 ≤ S.s.length ∧ let L := layout P.steps.val ρ
    S.s.length ≤ 3 + (if l = 0 then 0 else L.stars) + if l < L.stay then 0 else L.each * L.width
  extra : S.extra.length = 2 ∧ ∀ x ∈ S.extra, x.2.1 < S.s.length
  groups : S.rows.groups.length = (if l < (layout P.steps.val ρ).stay then groupsIn ρ P.steps.val else 0) ∧
    ∀ x ∈ S.rows.groups, x.1.count = (layout P.steps.val ρ).width ∧ x.2.1.count = x.1.count
  sets : (∀ x ∈ S.rows.sets, SetOk P ρ x.1 x.2.1) ∧
    (S.rows.sets.map fun x => x.1.period.val * x.1.runs.val).sum = (layout P.steps.val ρ).stars
  first : l ≠ 0 → S.first.length = (layout P.steps.val ρ).blocks[0]!
  kept : sent → l < (layout P.steps.val ρ).blocks.length → S.kept.length = 2 * (layout P.steps.val ρ).blocks[l]! - 2

/-- The code holds the layout of the specification. -/
def IsLay (x : check.layout.Layout) (L : Lay) : Prop :=
  x.width.val = L.width ∧ x.stars.val = L.stars ∧ x.stay.val = L.stay ∧ x.each.val = L.each ∧ nats x.blocks.val = L.blocks
/-- The state of the code in one ring. Linear terms with one way to read are kept as one sum. -/
structure IsSide {Self L T U G V R W : Type} {ρ : Ring} (I : Sight ρ L T U G V R) (P : Plan) (me test : ℕ)
    (x : check.side.Side Self L T U G V R W) (S : Sided ρ) : Prop where
  names : x.test.val = test ∧ x.me.val = me ∧ IsLay x.layout (layout P.steps.val ρ)
  values : List.Forall₂ I.one x.rows.values.val S.values
  left : List.Forall₂ I.group x.rows.left.val (S.rows.groups.map (·.1))
  right : List.Forall₂ I.group x.rows.right.val (S.rows.groups.map (·.2.1))
  weights : List.Forall₂ I.one x.rows.weights.val (S.rows.groups.map (·.2.2))
  sets : List.Forall₂ (fun a b => a.1 = b.1 ∧ a.2.1.val = b.2.1 ∧ I.one a.2.2 b.2.2) x.rows.sets.val S.rows.sets
  reads : x.rows.reads.val.Nodup ∧ (∀ r ∈ x.rows.reads.val, ReadOk ρ r) ∧ ∀ t ∈ S.rows.terms, t.1 ∈ x.rows.reads.val
  linear : List.Forall₂ (fun a r => I.ten a (S.rows.terms.map fun t => if t.1 = r then t.2 else 0).sum) x.linear.val x.rows.reads.val
  own : AreElems ρ x.weights.val ((List.range P.terms.slots.val).map (ownWeight P me ρ))
  z : I.ten x.z (rootOf ρ ^ ·)
  theta : List.Forall₂ I.ten x.theta.val
    ((List.range (coords ρ)).map fun c d => applied ρ (atMe P me S.values .Out) (coord ρ (zed ρ ^ (c + d))))
  s : List.Forall₂ I.ten x.s.val S.s
  y : List.Forall₂ I.ten x.y.val S.y
  extra : List.Forall₂ (fun a b => I.ten a.1 b.1 ∧ a.2.1.val = b.2.1 ∧ I.one a.2.2 b.2.2) x.extra.val S.extra
  first : List.Forall₂ I.one x.first.val S.first
  kept : List.Forall₂ I.one x.kept.val S.kept
  claim : I.one x.claim S.claim
  room : I.room x.room

end Refine.LargeEngine
