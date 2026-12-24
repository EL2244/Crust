import Refine.SeedEngineFirm.Statement.Slots
import Refine.SeedEngine.Proof.Check.Fold
import Refine.SeedEngine.Proof.Check.BatchDots
/-! # The laws of the trait Big in a firm check, over which check/slots.rs is proved once -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Slots
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] (C : Field R T) (P : Plan)

/-- Valid terms, and counts from 1 up to the cap. -/
structure Base : Prop where
  terms : Valid P.terms
  nodes : ∀ w < P.nodes.val.length, 0 < (node P w).count.val ∧ (node P w).count.val < cap
/-- A small line whose vectors are there. -/
structure Narrow (x : Mem) (L : Line) : Prop where
  ring : C.narrow L.ring
  count : 0 < L.count.val ∧ L.count.val < cap ∧ L.form.products.val.length < cap
  form : FormOk P L.form L.ring L.count.val ∧ (L.form.star ≠ none → ∃ n, L.ring = .Z n) ∧ ∀ w ∈ reads L.form, (x.points w).There
  wire : ∀ a ∈ L.wire, IsWire P a.val L.ring L.count.val ∧ (x.points a.val).There
  reply : ∀ u ∈ L.public, Replied P u.val L.ring L.count.val ∧ (x.publics u.val).There ∧ ∀ l, x.publics u.val ≠ .lanes l
  fresh : Fresh x L
/-- The groups are named well, there are some, and their wires are there. -/
structure Ready (x : Mem) (g : check.Groups T) : Prop where
  size : g.size.val = upto g.entries.val.length 8 ∧ g.entries.val.length < cap
  some : g.entries.val ≠ []
  fine : ∀ a ∈ g.weights.val, C.good a
  named : ∀ e ∈ g.entries.val, e.weight.val < g.weights.val.length ∧ (node P e.left.val).count = (node P e.right.val).count ∧
    ∀ w ∈ [e.left.val, e.right.val], w < P.nodes.val.length ∧ C.narrow (node P w).ring ∧
      C.pack * e.group.val < (node P w).count.val ∧ (x.points w).There
/-- The weights of the groups of a line are multiples of its factor. -/
def Lowered (L : Line) (w : List R) : Prop := ∀ g < upto L.count.val C.pack, C.shift L.ring ∣ w.getD g 0

/-- The laws of the levels. -/
structure Levels (B : check.Big T) : Prop where
  whole : WholeLaws C.toChecks C.good C.el B.WholeInst
  pack : (∃ n : Usize, B.PACK = ok n ∧ n.val = C.pack) ∧ 0 < C.pack ∧ C.pack ≤ 256
  wrap : ∀ v, B.WholeInst.wrap v = ok (C.data v)
  read : (∀ v, B.WholeInst.of (C.data v) ⦃ r => r.val = v.val ⦄) ∧ B.WholeInst.of .None ⦃ r => r.val = [] ⦄
  pairs : ∀ (x y sums : Slice T) (b size : Usize), (∀ a ∈ x.val, C.good a) → (∀ a ∈ y.val, C.good a) → x.val.length = y.val.length →
    1 ≤ b.val → b.val ≤ 8 → x.val.length < 2 ^ 56 → size.val = upto x.val.length b.val → sums.val.length = b.val * b.val →
    (∀ a ∈ sums.val, C.good a) →
    B.pairs x y b size sums ⦃ r => Paired C.good C.el sums.val r.val (x.val.map C.el) (y.val.map C.el) b.val size.val ⦄
/-- The laws on a plan. -/
structure Laws (B : check.Big T) : Prop extends Levels C B where
  apart : ∀ r, C.narrow r → r ≠ C.whole
  unshifted : C.small ≠ C.whole ∧ C.shift C.whole = 1
  cross : ∀ s x, Base P → Stands P s x → ∀ g, Ready C P x g → B.cross P s g ⦃ r => r.val.length = 64 ∧ (∀ a ∈ r.val, C.good a) ∧
    Forms 8 (fun m n => (r.val.map C.el).getD (m * 8 + n) 0)
      (cross (leftLanes C.toChecks C.el g x.points) (rightLanes C.toChecks g x.points) (C.pack * g.size.val)) ⦄
  fold : ∀ s x, Base P → Stands P s x → ∀ g, Ready C P x g → ∀ (first next : Slice T) (u v : alloc.vec.Vec T),
    first.val.length = 8 → (∀ a ∈ first.val, C.good a) → (∀ a ∈ next.val, C.good a) →
    (next.val.map C.el = [1] ∨ (C.whole = .K ∧ next.val.length = 8)) → u.val = [] → v.val = [] →
    B.fold P s g first next u v ⦃ u' v' =>
      let twice (l : List R) := blend (next.val.map C.el) (C.pack * upto g.size.val next.val.length)
        (blend (first.val.map C.el) (C.pack * g.size.val) l)
      Are C.good C.el u'.val (twice (leftLanes C.toChecks C.el g x.points)) ∧ Are C.good C.el v'.val (twice (rightLanes C.toChecks g x.points)) ⦄
  second : ∀ s x, Base P → Stands P s x → ∀ g, Ready C P x g → C.whole = .K → ∀ first sums : Slice T,
    first.val.length = 8 → (∀ a ∈ first.val, C.good a) → sums.val.length = 64 → (∀ a ∈ sums.val, C.good a) →
    B.second P s g first sums ⦃ r => Paired C.good C.el sums.val r.val
      (blend (first.val.map C.el) (C.pack * g.size.val) (leftLanes C.toChecks C.el g x.points))
      (blend (first.val.map C.el) (C.pack * g.size.val) (rightLanes C.toChecks g x.points)) 8 (C.pack * upto g.size.val 8) ⦄
  lower : ∀ (w : Slice T) r, C.narrow r ∨ r = C.whole → (∀ a ∈ w.val, C.good a) → w.val.length < cap →
    B.lower w r C.whole ⦃ u => Are C.good C.el u.val ((w.val.map C.el).map (· * C.shift r)) ⦄
  rows : ∀ s x, Base P → Stands P s x → ∀ L (w : Slice T) (all : Bool), Narrow C P x L → (∀ a ∈ w.val, C.good a) →
    upto L.count.val C.pack ≤ w.val.length → Lowered C L (w.val.map C.el) → B.rows P s L w all ⦃ r => Is C.good C.el r
      (∑ i ∈ range L.count.val, rowWeight (C.on L) (L, w.val.map C.el) i * if all then row (C.on L) x L i else plain (C.on L) x L i) ⦄
  starred : ∀ s x, Base P → Stands P s x → ∀ L (w : Slice T) (u v : alloc.vec.Vec T), Narrow C P x L → (∀ a ∈ w.val, C.good a) →
    (L.form.star ≠ none → upto L.count.val C.pack ≤ w.val.length) → u.val.length < 2 ^ 48 → v.val.length < 2 ^ 48 → B.starred P s L w u v ⦃ u' v' =>
      Grows C.good C.el u.val u'.val (starLefts C x.points (L, w.val.map C.el)) ∧
      Grows C.good C.el v.val v'.val (starRights C.toChecks x.points (L, w.val.map C.el)) ∧
      u'.val.length = u.val.length + L.form.star.elim 0 fun a => (node P a.2.val).count.val ⦄
  joined : ∀ s x, Base P → Stands P s x → ∀ L d (w : Slice T) (u v : alloc.vec.Vec T), Narrow C P x L → LineOk P L → L.dot = some d →
    (x.points d.left.wire.val).There → (x.points d.right.wire.val).There → (∀ a ∈ w.val, C.good a) →
    (asRead d C.pack).rows.val * d.outer.val ≤ w.val.length → u.val.length < 2 ^ 48 → v.val.length < 2 ^ 48 → B.joined P s L w u v ⦃ r u' v' =>
      Is C.good C.el r (overLanes C.basis d C.pack (w.val.map C.el) (plain (C.on L) x L)) ∧
      Grows C.good C.el u.val u'.val (dotLefts C.toChecks x.points (L, w.val.map C.el)) ∧
      Grows C.good C.el v.val v'.val (dotRights C.toChecks x.points (L, w.val.map C.el)) ⦄
  dots : ∀ (L : Line) d, C.narrow L.ring → DotFits P L.ring d → d.cols.val ≤ C.pack
/-- The same with the weights of senders. -/
structure Weighs (I : check.slots.Weighed T) : Prop extends Laws C P I.BigInst where
  weight : ∀ (U : U32) (j s : Usize), Valid P.terms → U.val < 2 ^ P.terms.n.val → j.val < P.terms.n.val → s.val < P.terms.slots.val →
    I.weight P.terms U j s ⦃ r => Is C.good C.el r (C.weight P.terms U.val j.val s.val) ⦄

variable {C P} {t : Test}
theorem Replied.shown {u ring count} (h : Replied P u ring count) (ne : ring ≠ .Residue) : IsShown P u ring count :=
  ⟨h.1, h.2.1, h.2.2, not_picks (h.2.1 ▸ ne)⟩
theorem Narrow.shown {x L} (h : Narrow C P x L) (ne : L.ring ≠ .Residue) :
    ∀ u ∈ L.public, IsShown P u.val L.ring L.count.val ∧ (x.publics u.val).There := fun u m => ⟨(h.reply u m).1.shown ne, (h.reply u m).2.1⟩
/-- A reply that holds no lane numbers holds values. -/
theorem Replied.vec {u ring count} (h : Replied P u ring count) {a y} (hs : Shows P a y) (ne : ∀ l, y u ≠ .lanes l) :
    IsVec (deg P) 1 ring count a[u]! (y u) :=
  h.2.1 ▸ h.2.2 ▸ (hs.any h.1).resolve_right fun ⟨_, _, _, _, e⟩ => ne _ e
theorem TestOk.base (h : TestOk C P t) : Base P := ⟨h.plan.1, h.plan.2.2.2⟩
theorem TestOk.at (h : TestOk C P t) {l : ℕ} (hl : l < t.blocks.val.length) : 2 ≤ blocks t l ∧ blocks t l ≤ 8 := by
  have : l < (nats t.blocks.val).length := by rwa [nats_length]
  exact h.counts.2.1 _ (by rw [blocks, getElem!_pos (nats t.blocks.val) l this]; exact List.getElem_mem _)
variable {l : ℕ} {c : check.Side T} {p : (ℕ → Vec) → Parts R}
theorem Side.goods (h : Side C P t l c p) : C.good c.z ∧ (∀ a ∈ c.x.val, C.good a) ∧ (∀ a ∈ c.y.val, C.good a) ∧
    (∀ a ∈ c.first.val, C.good a) ∧ ∀ a ∈ c.groups.weights.val, C.good a :=
  ⟨h.fine _ (by simp), fun a m => h.fine a (by simp [m]), fun a m => h.fine a (by simp [m]), fun a m => h.fine a (by simp [m]),
    fun a m => h.fine a (by simp [m])⟩
/-- The three states of a claim at a level: no groups, groups at the first level, and groups after the first coin. -/
theorem Side.cases (h : Side C P t l c p) (ht : TestOk C P t) :
    (c.groups.entries.val = [] ∧ c.first.val = []) ∨
    (c.groups.entries.val ≠ [] ∧ c.first.val = [] ∧ l = 0 ∧ blocks t l = 8 ∧ Waits t l) ∨
    (c.groups.entries.val ≠ [] ∧ c.first.val.length = 8 ∧ l = 1 ∧ blocks t l = 8 ∧ Waits t l ∧ C.whole = .K) := by
  have e := h.first
  by_cases k : c.groups.entries.val = []
  · exact .inl ⟨k, List.eq_nil_of_length_eq_zero (by simpa [k] using e)⟩
  have w := (h.grouped.2.2.1 k).1
  obtain ⟨a, m⟩ := List.exists_mem_of_ne_nil _ k
  obtain ⟨i, hi, q, hq, -⟩ := (h.grouped.2.2.2 a m).1.1
  rcases w.2 with rfl | ⟨rfl, s⟩
  · exact .inr (.inl ⟨k, List.eq_nil_of_length_eq_zero (by simpa using e), rfl,
      ht.counts.2.2.1 w.1 ⟨i, hi, List.ne_nil_of_mem hq⟩, w⟩)
  · exact .inr (.inr ⟨k, by simpa [k] using e, rfl, (ht.counts.2.2.2 s).2.2, w, (ht.counts.2.2.2 s).1⟩)
theorem Side.ready {x} (h : Side C P t l c p) (hg : GroupsThere P t x l) (he : c.groups.entries.val ≠ []) : Ready C P x c.groups := by
  have w := (h.grouped.2.2.1 he).1
  refine ⟨⟨h.grouped.1, h.grouped.2.1⟩, he, h.goods.2.2.2.2, fun e m => ?_⟩
  obtain ⟨a, b, k, v⟩ := h.grouped.2.2.2 e m
  refine ⟨v, k, fun u hu => ?_⟩
  rcases List.mem_pair.1 hu with rfl | rfl
  exacts [⟨a.2.1, a.2.2.1, a.2.2.2, hg w _ a.1⟩, ⟨b.2.1, b.2.2.1, b.2.2.2, hg w _ b.1⟩]
theorem Side.parts (h : Side C P t l c p) (x) :
    (c.first.val = [] → (p x).xs = leftLanes C.toChecks C.el c.groups x ∧ (p x).ys = rightLanes C.toChecks c.groups x) ∧
    (c.first.val ≠ [] → (p x).xs = blend (c.first.val.map C.el) (C.pack * c.groups.size.val) (leftLanes C.toChecks C.el c.groups x) ∧
      (p x).ys = blend (c.first.val.map C.el) (C.pack * c.groups.size.val) (rightLanes C.toChecks c.groups x)) := by
  obtain ⟨-, -, -, e⟩ := h.main x
  exact ⟨fun k => by simpa [k] using e, fun k => by simpa [k] using e⟩
theorem Side.near (h : Side C P t l c p) (hp : 0 < C.pack) (x b) :
    (p x).near C.toChecks b = C.pack * upto (if c.first.val = [] then c.groups.entries.val.length else c.groups.size.val) b := by
  obtain ⟨e1, e2⟩ := h.parts x
  rw [Parts.near]
  split
  · next k => rw [(e1 k).1, leftLanes_length, Nat.mul_div_cancel_left _ hp]
  · next k => rw [(e2 k).1, blend_length, Nat.mul_div_cancel_left _ hp]

end Refine.SeedEngineFirm.Slots
