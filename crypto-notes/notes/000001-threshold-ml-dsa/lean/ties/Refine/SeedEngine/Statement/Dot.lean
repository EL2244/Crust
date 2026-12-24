import Refine.SeedEngine.Statement.Sides
/-! # The calls on dots, picks, terms modulo p and further parts

Section 10 of specs/seed-engine.md: what a party computes by itself. -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical
open seed_engine.program hiding Ring Unit

/-- entry finds an entry of a side. checked gives the dot as the check reads it, and the side whose entry (c, r) holds the lanes of
column c and row r of this dot. -/
def Entries : Prop := Words64 →
  (∀ (v : View) (i b count : Usize), ViewOk v → i.val ≤ 2 ^ 20 → b.val ≤ 2 ^ 20 → count.val < 2 ^ 62 →
    View.entry v i b count ⦃ r => r.map (·.val) = entryOf v count.val i.val b.val ⦄) ∧
  ∀ (d : Dot) (g : Usize), d.cols.val ≤ 2 ^ 20 → Dot.checked d g ⦃ d' own => own.wire = d'.left.wire ∧ own.start.val = 0 ∧
    if Swaps d g.val then d' = swapped d ∧ own.row.val = d.cols.val ∧ own.step.val = 1
    else d' = d ∧ own.row.val = 1 ∧ own.step.val = d.cols.val ⦄

/-- take reads a run of bits, and side lays out the rows of a side. -/
def LaysOut : Prop := Words64 →
  (∀ (plane : Slice U64) (a len : Usize), 1 ≤ len.val → len.val ≤ 64 → a.val + len.val ≤ 64 * plane.val.length →
    terms.dot.take plane a len ⦃ r => ∀ i, r.val.testBit i = (i < len.val && bit plane.val (a.val + i)) ⦄) ∧
  ∀ (values : Slice U32) (v : View) (count : Usize) (d : Dot), values.val.length < 2 ^ 62 → ViewOk v → count.val ≤ 2 ^ 20 →
    Size d.inner → Size d.outer → terms.dot.side values v count d ⦃ r =>
      nats r.val.val = laid (nats values.val) v count.val d.inner.val d.outer.val ⦄

/-- The points of a dot modulo p. At an early place those of the inner dot stand for its right wire. -/
def DotsShort : Prop := Words64 → ∀ s d x, DotOk d → HasShort s d.left.wire x →
  (∀ y, HasShort s d.right.wire y → terms.dot.shorts s d none ⦃ r => RedS r.val ∧ r.val.map resS = dotLanes d x y ⦄) ∧
  ∀ e u v, DotOk e → HasShort s e.left.wire u → HasShort s e.right.wire v →
    terms.dot.shorts s d (some e) ⦃ r => RedS r.val ∧ r.val.map resS = dotLanes d x (dotLanes e u v) ⦄

/-- Bit k of h is pr(L z^k) for an element L of E. -/
def IsRow (m : ℕ) (h : U32) (L : K) : Prop := (∃ a < 2 ^ m, inE m a = L) ∧ ∀ k < 2 * m - 1, h.val.testBit k = pr m (L * zeta m ^ k)
/-- n words of zeros. -/
def Zeros (l : List U64) (n : ℕ) : Prop := l = List.replicate n 0#u64

/-- The points of a dot on bits, and their images pr(L y) for a list of one to eight weights L, one plane for each. -/
def DotsBits : Prop := Words64 → ∀ e m s d x y, IsSmall e m → DotOk d → HasBits m s d.left.wire x → HasBits m s d.right.wire y →
  d.outer.val ∣ x.length → d.outer.val ∣ y.length → let z := dotLanes d x y; let w := (z.length + 63) / 64
  (∀ out : Slice U64, Zeros out.val (m * w) → terms.dot.points s d e out ⦃ r => Planes m m z.length r.val z ⦄) ∧
  ∀ (maps : Slice U32) (L : List K) (out : Slice U64), List.Forall₂ (IsRow m) maps.val L → L ≠ [] → L.length ≤ 8 →
    Zeros out.val (L.length * w) → terms.dot.bits s d e.m maps out ⦃ r => r.val.length = L.length * w ∧
      ∀ k < L.length, ∀ i < 64 * w, bit r.val (64 * (k * w) + i) = pr m (L.getD k 0 * z.getD i 0) ⦄

/-- The lanes that a public list names among some wires of bits, joined, with zero for a number past the last lane. The vectors
have one plane for values and m for points. -/
def PicksLanes : Prop := Words64 → ∀ (P : Plan) (of : Slice store.Data) (wires : Slice Wire) (list : Slice U32) (planes : Usize) m
  (x : ℕ → List K), 1 ≤ planes.val → planes.val ≤ 8 → list.val.length < cap → (wires.val.flatMap fun a => x a.val).length < cap →
  (∀ a ∈ wires.val, a.val < P.nodes.val.length ∧ ∃ l, of.val[a.val]? = some (.Words l) ∧
    Planes m planes.val (node P a.val).count.val l.val (x a.val)) →
  pick.lanes P of wires list planes ⦃ r => Planes m planes.val list.val.length r.val
    (list.val.map fun n => (wires.val.flatMap fun a => x a.val).getD n.val 0) ⦄

/-- A mask on c lanes, modulo p or over the check ring. An absent one counts as zero. -/
def MaskShort (c : ℕ) : store.Data → List Fs → Prop
  | .None, y => y = List.replicate c 0
  | .Residues l, y => l.val.length = c ∧ RedS l.val ∧ l.val.map resS = y
  | _, _ => False
def MaskWhole (c : ℕ) : store.Data → List P26 → Prop
  | .None, y => y = List.replicate c 0
  | .P l, y => l.val.length = c ∧ RedPs l.val ∧ elsP l.val = y
  | _, _ => False

/-- Points less a mask, times a weight modulo p. Elements give their coefficients in turn. -/
def WeighsShort : Prop := Words64 → ∀ mask w L, IsS w L →
  (∀ (x : alloc.vec.Vec U32) y, x.val.length < cap → RedS x.val → MaskShort x.val.length mask y →
    terms.weigh_short (.Residues x) mask w ⦃ r => ∃ v, r = .Short v ∧ RedS v.val ∧
      v.val.map resS = List.zipWith (fun a b => L * (a - b)) (x.val.map resS) y ⦄) ∧
  ∀ (x : alloc.vec.Vec fp.P) y, x.val.length < cap → RedPs x.val → MaskWhole x.val.length mask y →
    terms.weigh_short (.P x) mask w ⦃ r => ∃ v, r = .Short v ∧ RedS v.val ∧ v.val.length = 26 * x.val.length ∧
      pList x.val.length (nats v.val) = List.zipWith (fun a b => inP L * (a - b)) (elsP x.val) y ⦄

/-- The term of a further part of a place: its points times the weight at its slot, with pr for bits. -/
def Furthers : Prop := Words64 → ∀ s (t : Step) (a : Wire) w, t.count.val < cap →
  (∀ T panel j slot d y, IsWeight T panel j slot w → s.points.val[a.val]? = some d →
    t.ring = .Bit ∨ t.ring = .Residue → IsVec (degreeOf T) (degreeOf T) t.ring t.count.val d y → y.There →
    let z := y.scale (weightsAt T panel j slot)
    terms.further s t a w ⦃ r => IsPart t.ring t.count.val r (if t.ring = .Bit then z.low (degreeOf T) else z) ⦄) ∧
  ∀ x L, t.ring = .Short → HasShort s a x → IsS w.short L →
    terms.further s t a w ⦃ r => ∃ v, r = .Short v ∧ RedS v.val ∧ v.val.map resS = x.map (L * ·) ⦄

end Refine.SeedEngine.Batch
