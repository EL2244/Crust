import Refine.SeedEngine.Statement.Dots
/-! # The check

Algorithm 4 of specs/seed-engine.md in K, F and the check rings over P, p and the large prime, with the parts in slots of section 9, the dots of
section 10, the checks of section 11 and, for the large prime, section 1 of specs/frazil.md. The levels, the kept values and the tested wires are those of SeedEngine.Triple. The lanes of groups are read from the wires as they stand, so a claim is a function of the points. -/
noncomputable section
namespace Refine.SeedEngine.Batch.Check
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine _root_.SeedEngine Classical
open seed_engine.program hiding Ring Unit
open Refine.Mldsa (Gives read)

/-- n over b, rounded up. -/
def upto (n b : ℕ) : ℕ := (n + b - 1) / b

/-- A check ring: the rings of its small and whole values, the lanes of a group, the element whose powers are the basis, the nodes,
the readings of small and of whole vectors, and n draws from a place of a stream on. -/
structure Checks (R : Type) where
  (small whole : Ring)
  pack : ℕ
  basis : R
  nodes : ℕ → R
  (lanes values : Vec → List R)
  wrap : List R → Vec
  draw : Tape → ℕ → ℕ → Option (List R × ℕ)
def checkK : Checks K := ⟨.Bit, .K, 256, gen, nodeK, Vec.ks, Vec.ks, .k,
  fun t n i => some ((List.range n).map fun a => kOf (read t (i + 32 * a) 32), i + 32 * n)⟩
def checkF : Checks F := ⟨.Residue, .F, 11, genF, nodeF, fun v => v.qs.map inF, Vec.fs, .f,
  fun t n i => (manyBelowQ t (11 * n) i).map fun a => ((List.range n).map fun c => fOf ((a.1.drop (11 * c)).take 11), a.2)⟩
def checkSix : Checks Six := ⟨.P, .Six, 6, genS, nodeSix, fun v => v.ps.map inSix, Vec.sixes, .six,
  fun t n i => (manyBelowWide t (6 * n) i).map fun a => ((List.range n).map fun c => sixFrom (a.1.drop (6 * c)), a.2)⟩
def checkP : Checks P26 := ⟨.Short, .P26, 26, genP, nodeP, fun v => v.ss.map inP, Vec.ts, .p26,
  fun t n i => (manyBelowP t (26 * n) i).map fun a => (pList n a.1, a.2)⟩
/-- Over the large prime each row has its own weight. -/
def checkLarge : Checks Large.Six := ⟨.Large, .Large6, 1, 1, Large.nodeSix, fun v => v.larges.map Large.inSix, Vec.large6s, .large6,
  fun t n i => (Large.manyBelowP t (6 * n) i).map fun a => ((List.range n).map fun c => Large.sixFrom (a.1.drop (6 * c)), a.2)⟩

section Ring
variable {R : Type} [CommRing R] (C : Checks R) (P : Plan) (f : Folds)

/-! ## Levels -/
/-- A claim in one slot: the lanes of groups in X and Y, the other entries, and Z. -/
structure Parts (R : Type) where
  (xs ys xw yw : List R)
  z : R
/-- Block m holds s entries of a from m s on, and then s' entries of b from m s' on, with zeros where a list ends. -/
def lay (s s' : ℕ) (a b : List R) (k : ℕ) : R :=
  if k % (s + s') < s then a.getD (k / (s + s') * s + k % (s + s')) 0 else b.getD (k / (s + s') * s' + (k % (s + s') - s)) 0
namespace Parts
variable (p : Parts R) (b : ℕ)
/-- The entries of each part in one of b blocks. Groups stay whole. -/
def near : ℕ := C.pack * upto (p.xs.length / C.pack) b
def far : ℕ := upto p.xw.length b
def size : ℕ := p.near C b + p.far b
/-- The claim in b blocks. -/
def laid : Triple Unit R := ⟨fun _ => lay (p.near C b) (p.far b) p.xs p.xw, fun _ => lay (p.near C b) (p.far b) p.ys p.yw, fun _ => p.z⟩
/-- G at the nodes 1 to 2b - 2. -/
def values : List R := (List.range' 1 (2 * b - 2)).map fun m => (p.laid C b).part C.nodes b (p.size C b) (C.nodes m) ()
/-- The claim after a level with these kept values and the coin z. The two parts stay apart, or join. -/
def next (apart : Bool) (kept : List R) (z : R) : Parts R :=
  let c := (p.laid C b).next C.nodes b (p.size C b) () (fun m => kept.getD (m - 1) 0) z
  let s := if apart then p.near C b else 0
  let rest := List.range' s (p.size C b - s)
  ⟨(List.range s).map (c.X ()), (List.range s).map (c.Y ()), rest.map (c.X ()), rest.map (c.Y ()), c.Z ()⟩
/-- The inner product of X and Y, less Z. -/
def error : R := (p.laid C 1).error (p.size C 1)
end Parts

/-! ## Rows -/
/-- The small lines and then the whole lines. -/
def order : List ℕ := nats f.small.val ++ nats f.whole.val
/-- A small line takes one weight for each group, a whole line one for each row, and a dot one for each row and lane as read. -/
def takes (i : ℕ) : ℕ := (line P i).dot.elim (if (line P i).ring = C.small then upto (line P i).count.val C.pack else (line P i).count.val)
  fun d => (asRead d C.pack).rows.val * d.outer.val
/-- Line number k of the ring, with the weights from its first one on. -/
def weighed (w : List R) (k : ℕ) : Line × List R := (line P (order f)[k]!, w.drop (((order f).take k).map (takes C P)).sum)
def smalls (w : List R) : List (Line × List R) := (List.range f.small.val.length).map (weighed C P f w)
def wholes (w : List R) : List (Line × List R) := (List.range' f.small.val.length f.whole.val.length).map (weighed C P f w)
/-- Lane i of a vector of a line, or zero. -/
def entry (L : Line) (v : Vec) (i : ℕ) : R := (if L.ring = C.small then C.lanes v else C.values v).getD i 0
/-- The weight of row i. -/
def rowWeight (l : Line × List R) (i : ℕ) : R :=
  if l.1.ring = C.small then l.2.getD (i / C.pack) 0 * C.basis ^ (i % C.pack) else l.2.getD i 0
/-- The lanes of a line, with its last group filled. -/
def width (L : Line) : ℕ := if L.ring = C.small then C.pack * upto L.count.val C.pack else L.count.val
/-- The left factors times weights and the right factors, product by product. -/
def lefts (x : ℕ → Vec) (l : Line × List R) : List R :=
  l.1.form.products.val.flatMap fun p => (List.range (width C l.1)).map fun i => rowWeight C l i * entry C l.1 (x p.1.val) i
def rights (x : ℕ → Vec) (l : Line × List R) : List R :=
  l.1.form.products.val.flatMap fun p => (List.range (width C l.1)).map fun i => entry C l.1 (x p.2.val) i
/-- A star gives one whole product for each lane b of its second wire. The left factor sums the weights times the lanes that b meets. -/
def starLefts (x : ℕ → Vec) (l : Line × List R) : List R := l.1.form.star.toList.flatMap fun a =>
  (List.range (C.lanes (x a.2.val)).length).map fun b => ∑ i ∈ Finset.range l.1.count.val, rowWeight C l i *
    ((if b % 256 + i < 256 then 1 else -1) * entry C l.1 (x a.1.val) (b - b % 256 + (b % 256 + i) % 256))
def starRights (x : ℕ → Vec) (l : Line × List R) : List R := l.1.form.star.toList.flatMap fun a => C.lanes (x a.2.val)
/-- The whole products of a dot. -/
def dotLefts (x : ℕ → Vec) (l : Line × List R) : List R := l.1.dot.toList.flatMap fun d =>
  joinedLeft (asRead d C.pack) l.2 (C.lanes (x (asRead d C.pack).left.wire.val))
def dotRights (x : ℕ → Vec) (l : Line × List R) : List R := l.1.dot.toList.flatMap fun d =>
  joinedRight C.basis (asRead d C.pack) (C.lanes (x (asRead d C.pack).right.wire.val))
/-- The linear part of row i: that of the form, less the wire and the reply. -/
def plain (x : Mem) (L : Line) (i : ℕ) : R := L.form.linear.elim 0 (fun a => entry C L (x.points a.val) i) -
  L.wire.elim 0 (fun a => entry C L (x.points a.val) i) - L.public.elim 0 fun u => entry C L (x.publics u.val) i
/-- The weighted linear parts of a line in slot s. A line with no slot is one row with lane s in slot s. -/
def linearIn (x : Mem) (s : ℕ) (l : Line × List R) : R := match l.1.slot with
  | some a => if a.val = s then ∑ i ∈ Finset.range l.1.count.val, rowWeight C l i * plain C x l.1 i else 0
  | none => rowWeight C l 0 * plain C x l.1 s
def inSlot (s : ℕ) (l : Line × List R) : Bool := l.1.slot.elim 0 (·.val) == s
/-- The further parts of a line in slot s, under the weights of its rows. -/
def partsIn (x : Mem) (s : ℕ) (l : Line × List R) : R := (l.1.parts.val.map fun a =>
  if (node P a.val).slot.val = s then ∑ i ∈ Finset.range l.1.count.val, rowWeight C l i * entry C l.1 (x.points a.val) i else 0).sum
/-- The weighted linear parts of a small line, which may have parts or a dot. -/
def smallIn (x : Mem) (s : ℕ) (l : Line × List R) : R := partsIn C P x s l + l.1.dot.elim (linearIn C x s l) fun d =>
  if inSlot s l then overLanes C.basis d C.pack l.2 (plain C x l.1) else 0
/-- The claim of slot s under the weights w, whose groups read the points now. The last mask ends X. -/
def claimIn (x : Mem) (w : List R) (s : ℕ) (now : ℕ → Vec) : Parts R where
  xs := ((smalls C P f w).filter (inSlot s)).flatMap (lefts C now)
  ys := ((smalls C P f w).filter (inSlot s)).flatMap (rights C now)
  xw := ((smalls C P f w).filter (inSlot s)).flatMap (starLefts C x.points) ++
    (((wholes C P f w).filter (inSlot s)).flatMap (lefts C x.points) ++ (((smalls C P f w).filter (inSlot s)).flatMap (dotLefts C x.points) ++
      f.last.toList.map fun a => (C.values (x.points a.1.val)).getD 0 0))
  yw := ((smalls C P f w).filter (inSlot s)).flatMap (starRights C x.points) ++
    (((wholes C P f w).filter (inSlot s)).flatMap (rights C x.points) ++ (((smalls C P f w).filter (inSlot s)).flatMap (dotRights C x.points) ++
      f.last.toList.map fun _ => 0))
  z := -((smalls C P f w).map (smallIn C P x s) ++ (wholes C P f w).map (linearIn C x s)).sum
/-- Over the large prime no group waits. A line gives the entries of its products and then those of its star. -/
def wholeClaim (x : Mem) (w : List R) : Parts R where
  xs := []
  ys := []
  xw := (smalls C P f w).flatMap (fun l => lefts C x.points l ++ starLefts C x.points l) ++
    f.last.toList.map fun a => (C.values (x.points a.1.val)).getD 0 0
  yw := (smalls C P f w).flatMap (fun l => rights C x.points l ++ starRights C x.points l) ++ f.last.toList.map fun _ => 0
  z := -((smalls C P f w).map (linearIn C x 0)).sum

/-! ## The steps in one ring -/
/-- The claim of slot 0 as a function of the points, and the claims of the further slots. -/
structure Side (R : Type) where
  main : (ℕ → Vec) → Parts R
  others : List (Parts R)
/-- The blocks of level l, from 0. -/
def blocks (l : ℕ) : ℕ := (nats f.blocks.val)[l]!
/-- The public vector or the wire of a place. -/
def shownAt (x : Mem) (p : ℕ) : Vec := (step P p).public.elim .none fun u => x.publics u.val
def keptAt (x : Mem) (p : ℕ) : Vec := (step P p).out.elim .none fun o => x.points o.val
namespace Side
/-- Steps 1 and 2. With no level all rows are read at once. -/
def batch (x : Mem) (t : Tape) (i : ℕ) : Option (Side R × ℕ) := (C.draw t ((order f).map (takes C P)).sum i).map fun a =>
  (⟨fun now => claimIn C P f x a.1 0 (if f.blocks.val = [] then x.points else now),
    (List.range' 1 f.further.val.length).map fun s => claimIn C P f x a.1 s x.points⟩, a.2)
def batchWhole (x : Mem) (t : Tape) (i : ℕ) : Option (Side R × ℕ) := (C.draw t ((order f).map (takes C P)).sum i).map fun a =>
  (⟨fun _ => wholeClaim C P f x a.1, []⟩, a.2)
variable (σ : Side R) (x : Mem)
def values (l : ℕ) : Vec := C.wrap ((σ.main x.points).values C (blocks f l))
/-- Step 4: the coin, and the claim after level l unless the coin is a node. -/
def fold (l : ℕ) (t : Tape) (i : ℕ) : Option (Option (Side R) × ℕ) := (C.draw t 1 i).map fun a =>
  let apart := f.split && l == 0
  (if Meets C.nodes (a.1.getD 0 0) then none else some ⟨fun now => (σ.main (if apart then now else x.points)).next C (blocks f l) apart
    (C.values (keptAt P x (nats f.levels.val)[l]!)) (a.1.getD 0 0), σ.others⟩, a.2)
def left : Vec := C.wrap [((σ.main x.points).laid C 1).X () 0]
/-- Step 5, or the error of each slot if the ring has lines and no level. -/
def tested : Vec := C.wrap <| match f.last with
  | some a => [some (), none].map fun i => ((σ.main x.points).laid C 1).tested (fun _ => (C.values (shownAt P x a.2.val)).getD 0 0) i ()
  | none => if order f = [] then [] else (σ.main x.points :: σ.others).map (·.error C)
end Side

/-! ## Rules on the plan -/
/-- The lanes of the second wire of the star of line i. -/
def starLanes (i : ℕ) : ℕ := (line P i).form.star.elim 0 fun a => (node P a.2.val).count.val
/-- The whole products of the dot of line i. -/
def joined (i : ℕ) : ℕ := (line P i).dot.elim 0 fun d => d.inner.val * d.outer.val
/-- The groups of products and the whole products. Over the large prime all products are whole. -/
def smallProducts : ℕ := ((nats f.small.val).map fun i => takes C P i * (line P i).form.products.val.length).sum
def groups : ℕ := if C.small = .Large then 0 else smallProducts C P f
def singles : ℕ := ((nats f.whole.val).map fun i => takes C P i * (line P i).form.products.val.length).sum +
  ((nats f.small.val).map (starLanes P)).sum + ((nats f.small.val).map (joined P)).sum +
  if C.small = .Large then smallProducts C P f else 0
/-- The counts of the levels on a vector of length n. -/
def Later : ℕ → List ℕ → Prop
  | n, [] => n ≤ 1
  | n, b :: l => 1 < n ∧ b = min 8 n ∧ Later (upto n b) l
/-- Step 3. In a run, whole products alone take counts from 2 to 8 whose product exceeds their number. -/
def Counts : Prop :=
  let n := groups C P f
  let w := singles C P f
  let b := if n = 0 ∧ w < 8 then w + 1 else 8
  (f.split = true ↔ P.parties.folds = true ∧ C.whole = .K ∧ 64 ≤ upto n 8) ∧
  if P.parties.folds = true ∧ 0 < n + w then
    if P.run = true ∧ n = 0 then (∀ b ∈ nats f.blocks.val, 2 ≤ b ∧ b ≤ 8) ∧ w < (nats f.blocks.val).prod
    else ∃ l, if f.split then nats f.blocks.val = b :: 8 :: l ∧ Later (C.pack * upto (upto n b) 8 + upto (upto (w + 1) b) 8) l
      else nats f.blocks.val = b :: l ∧ Later (C.pack * upto n b + upto (w + 1) b) l
  else f.blocks.val = []
def RowOk (L : Line) : Prop := match L.slot with
  | some s => s.val < P.terms.slots.val ∧ (L.ring = C.whole ∨ L.ring = .P ∨ L.ring = .Large → s.val = 0) ∧ FormOk P L.form L.ring L.count.val ∧
      (∀ a ∈ L.wire, IsWire P a.val L.ring L.count.val) ∧ ∀ u ∈ L.public, IsShown P u.val L.ring L.count.val
  | none => L.ring = C.whole ∧ L.count.val = 1 ∧ L.form.products.val = [] ∧ L.form.star = none ∧ L.wire = none ∧ L.public = none ∧
      ∃ a ∈ L.form.linear, IsWire P a.val L.ring P.terms.slots.val
/-- Only small lines have dots and parts. A dot is all that its line multiplies. -/
def LineOk (i : ℕ) : Prop :=
  let L := line P i
  (∀ d ∈ L.dot, L.ring = C.small ∧ DotFits P L.ring d ∧ SideOk P L.ring d d.right ∧ L.count.val = d.rows.val * d.cols.val * d.outer.val ∧
    L.form.products.val = [] ∧ L.form.star = none ∧ L.parts.val = [] ∧ (L.wire = none ∨ L.public = none)) ∧
  (∀ a ∈ L.parts.val, L.ring = C.small ∧ LaneRing L.ring ∧ IsWire P a.val L.ring L.count.val) ∧ RowOk C P L
/-- A place of the check, whose points the engine hands in. -/
def Handed (p : ℕ) (kind : Kind) (count : ℕ) (senders : U32) : Prop := p < P.steps.val.length ∧ (step P p).kind = kind ∧
  (step P p).ring = C.whole ∧ (step P p).count.val = count ∧ (step P p).senders = senders ∧ (step P p).form = none
/-- The lines of a ring. -/
def linesIn (r : Ring) : List ℕ := (List.range P.lines.val.length).filter fun i => (line P i).ring = r
/-- A batch checks all lines at once, and a check of a run some of them. -/
structure FoldsOk : Prop where
  small : (nats f.small.val).Sublist (linesIn P C.small)
  whole : (nats f.whole.val).Sublist (linesIn P C.whole)
  all : P.run = false → nats f.small.val = linesIn P C.small ∧ nats f.whole.val = linesIn P C.whole
  lines : ∀ i ∈ order f, LineOk C P i
  size : ((order f).map fun i => (line P i).count.val * ((line P i).form.products.val.length + 1) + starLanes P i + joined P i).sum < cap
  counts : Counts C P f
  levels : f.levels.val.length = f.blocks.val.length ∧ (P.run = false → f.weighed = P.weighed) ∧ ∀ l < f.blocks.val.length,
    Handed C P (nats f.levels.val)[l]! .Kept (2 * blocks f l - 2) (if P.run then P.parties.preparers else P.parties.wide) ∧
      (step P (nats f.levels.val)[l]!).round.val = f.weighed.val + 1 + l
  last : match f.last with
    | none => f.blocks.val = []
    | some a => f.blocks.val ≠ [] ∧ IsWire P a.1.val C.whole 1 ∧ 
      Handed C P a.2.val .Open 1 (if P.run then P.parties.preparers else P.parties.narrow) ∧
      f.weighed.val + f.blocks.val.length < (step P a.2.val).round.val
  further : f.further.val.length < P.terms.slots.val ∧ (order f ≠ [] → C.whole ≠ .Six → C.whole ≠ .Large6 →
    f.further.val.length + 1 = P.terms.slots.val)

/-! ## How the code holds a claim -/
/-- The groups wait before the first level, and before the second one if it keeps them whole. -/
def Waits (l : ℕ) : Prop := f.blocks.val ≠ [] ∧ (l = 0 ∨ (l = 1 ∧ f.split = true))
/-- The wires in the products of small lines. -/
def Factor (w : ℕ) : Prop := ∃ i ∈ nats f.small.val, ∃ p ∈ (line P i).form.products.val, w = p.1.val ∨ w = p.2.val
/-- The sum of the blocks of B entries, each times its weight. -/
def blend (w : List R) (B : ℕ) (v : List R) : List R :=
  (List.range B).map fun k => ∑ m ∈ Finset.range w.length, w.getD m 0 * v.getD (m * B + k) 0
variable {T : Type} (good : T → Prop) (el : T → R)
/-- The lanes of the groups that the entries name, with and without their weights. -/
def leftLanes (g : check.Groups T) (x : ℕ → Vec) : List R := g.entries.val.flatMap fun e => (List.range C.pack).map fun a =>
  (g.weights.val.map el).getD e.weight.val 0 * C.basis ^ a * (C.lanes (x e.left.val)).getD (C.pack * e.group.val + a) 0
def rightLanes (g : check.Groups T) (x : ℕ → Vec) : List R := g.entries.val.flatMap fun e => (List.range C.pack).map fun a =>
  (C.lanes (x e.right.val)).getD (C.pack * e.group.val + a) 0
/-- The wire holds small values and has this group. -/
def HasGroup (w group : ℕ) : Prop := w < P.nodes.val.length ∧ (node P w).ring = C.small ∧ C.pack * group < (node P w).count.val
/-- Each entry names two groups and a weight, and a block of the first level takes an eighth of them. -/
structure Grouped (g : check.Groups T) : Prop where
  weights : ∀ a ∈ g.weights.val, good a
  size : g.size.val = upto g.entries.val.length 8 ∧ g.entries.val.length < cap
  entries : ∀ e ∈ g.entries.val, HasGroup C P e.left.val e.group.val ∧ HasGroup C P e.right.val e.group.val ∧
    e.weight.val < g.weights.val.length
/-- c holds σ after l levels. good says which words are elements, and el reads them. -/
structure Sides (l : ℕ) (c : check.Side T) (σ : Side R) : Prop where
  fine : ∀ a ∈ c.z :: c.x.val ++ c.y.val ++ c.others.val ++ c.first.val, good a
  lengths : c.x.val.length = c.y.val.length ∧ c.x.val.length + C.pack * c.groups.entries.val.length < 2 ^ 48
  grouped : Grouped C P good c.groups ∧ c.groups.entries.val.length = (if Waits f l then groups C P f else 0) ∧
    ∀ e ∈ c.groups.entries.val, Factor P f e.left.val ∧ Factor P f e.right.val
  first : c.first.val.length = if Waits f l ∧ l = 1 then 8 else 0
  others : c.others.val.map el = σ.others.map (·.error C) ∧ σ.others.length = f.further.val.length
  main : ∀ x, let p := σ.main x
    if f.blocks.val = [] then dot (c.x.val.map el) (c.y.val.map el) - el c.z = p.error C
    else c.x.val ≠ [] ∧ p.xw = c.x.val.map el ∧ p.yw = c.y.val.map el ∧ p.z = el c.z ∧
      let once (v : List R) := if c.first.val = [] then v else blend (c.first.val.map el) (C.pack * c.groups.size.val) v
      p.xs = once (leftLanes C el c.groups x) ∧ p.ys = once (rightLanes C c.groups x)
end Ring

end Refine.SeedEngine.Batch.Check
