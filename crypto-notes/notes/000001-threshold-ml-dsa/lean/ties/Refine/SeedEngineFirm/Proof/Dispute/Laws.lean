import Refine.SeedEngineFirm.Statement.Disputes
import Refine.SeedEngineFirm.Proof.Slots.Laws
/-! # The laws of small values and of the trait Whole, over which the search is proved once -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] (C : Dead R T) (P : Plan)

/-- b is the ring of small values of C on this plan. -/
def IsBase (b : field.Base) : Prop := b.«class» = classAt C.whole ∧ IsSmall b.e (deg P)
/-- Eight words that read y. Over 2^22 their higher bits, and the words past the degree, are free. -/
def Loose (a : Array U64 8#usize) (y : R) : Prop := if C.Wide then C.ofCoords (nats a.val) = y else C.IsPt a y
/-- The same with zeros past the degree. -/
def Near (a : Array U64 8#usize) (y : R) : Prop := Loose C a y ∧ ∀ c, C.parts ≤ c → (nats a.val)[c]! = 0
theorem Near.loose {C : Dead R T} {a y} (h : Near C a y) : Loose C a y := h.1
/-- The same for a value. -/
def NearValue (whole : Prop) (v : sums.Value T) (y : R) : Prop :=
  C.Is v.whole y ∧ if whole then nats v.small.val = List.replicate 8 0 else Near C v.small y
/-- A ring of small values of this class, as wires, lines and public vectors have it. -/
def Lanes (ring : Ring) : Prop := C.narrow ring

/-- Facts on coordinates, points and weights. -/
structure Algebra : Prop where
  shape : 1 ≤ C.parts ∧ C.parts ≤ 8 ∧ 1 ≤ C.width ∧ C.width ≤ 3 ∧ C.top ≤ 256 ^ C.width ∧ C.cls = classOf C.small ∧ C.cls < 4 ∧
    IsWhole C.whole ∧ CheckRing C.whole
  coords : ∀ l y, C.Coords l y → C.coords y = l
  zero : C.Coords (List.replicate C.parts 0) 0 ∧ small C 0 = 0 ∧ small C 1 = 1 ∧ C.nodes 0 = 0
  classes : ∀ r, FirmRing (firmBits P) r → classOf r = C.cls → (IsWhole r → r = C.whole) ∧ (¬ IsWhole r → C.narrow r)
  weight : ∀ U j s, C.weight P.terms U j s = C.at' U j (C.slot P.terms s)
  picks : (∀ j, C.pick (holderAt (deg P) j) = C.point j) ∧ (∀ s, C.pick (slotAt P.terms s) = C.slot P.terms s) ∧ C.slot P.terms 0 = 0
  units : ∀ j < P.terms.n.val, ∀ l < P.terms.n.val, j ≠ l → IsUnit (C.point j - C.point l)
  numbers : C.Wide → ∀ a, small C a = a
  narrow : ∀ r, C.narrow r → ¬ IsWhole r ∧ classOf r = C.cls
  sizes : C.pack = [256, 11, 26, 256].getD C.cls 0 ∧ C.top = [2 ^ deg P, q, 1021, 2 ^ 22].getD C.cls 0 ∧ C.parts = (if C.Wide then deg P else 1) ∧
    ∀ l l' : List ℕ, (∀ i : ℕ, l[i]! = l'[i]!) → C.ofCoords l = C.ofCoords l'
  bits : C.Wide → firmBits P = 22

/-- The calls on small values. -/
structure Smalls (b : field.Base) : Prop where
  near : ∀ a y, C.IsPt a y → Near C a y
  pt : ∀ a : U32, C.Wide ∨ a.val < C.top → field.pt a ⦃ r => Near C r (small C a.val) ∧ (a.val < C.top → C.IsPt r (small C a.val)) ⦄
  sub : ∀ a a' x y, Near C a x → Near C a' y → field.Base.sub b a a' ⦃ r => C.IsPt r (x - y) ⦄
  add : ∀ a a' x y, Near C a x → Near C a' y → field.Base.add b a a' ⦃ r => C.IsPt r (x + y) ⦄
  mul : ∀ a a' x y, Near C a x → Near C a' y → field.Base.mul b a a' ⦃ r => C.IsPt r (x * y) ⦄
  inverse : ∀ a x, Near C a x → field.Base.inverse b a ⦃ r => C.IsPt r (Ring.inverse x) ⦄
  holder : ∀ j : Usize, j.val < P.terms.n.val → field.Base.holder b j ⦃ r => C.IsPt r (C.point j.val) ⦄
  slot : ∀ s : Usize, s.val < P.terms.slots.val → field.Base.slot b P.terms s ⦃ r => C.IsPt r (C.slot P.terms s.val) ⦄
  power : ∀ k : Usize, k.val < (if C.cls = 0 ∨ C.Wide then deg P else 1) → field.Base.power b k ⦃ r => C.IsPt r (C.z ^ k.val) ⦄
  coordinate : ∀ a x (k n : Usize), C.IsPt a x → k.val < 8 → n.val ≤ 22 →
    field.Base.coordinate b a k n ⦃ r => r.val = C.coordinate x k.val n.val ∧ r.val < C.top ⦄
  agree : ∀ a x (n : Usize), C.IsPt a x → n.val ≤ 22 → field.Base.cut b a n ⦃ r => (nats r.val = List.replicate 8 0 ↔ C.Agree n.val x 0) ⦄
  weight : ∀ (U : U32) (j : Usize) a x, U.val < 2 ^ P.terms.n.val → j.val < P.terms.n.val → Near C a x →
    field.Base.weight b U j a ⦃ r => C.IsPt r (C.at' U.val j.val x) ⦄
  size : field.Base.bytes b ⦃ r => r.val = C.size False ⦄
  put : ∀ a x (out : alloc.vec.Vec U8), Loose C a x → out.val.length < 2 ^ 60 →
    field.Base.put b a out ⦃ r => bytes r.val = bytes out.val ++ C.put False x ∧ (C.put False x).length = C.size False ⦄
  take : ∀ x : Slice U8, x.val.length = C.size False ∨ x.val = [] → field.Base.take b x ⦃ r => (x.val = [] → r.isSome) ∧
    (x.val ≠ [] → Option.Rel C.IsPt r (C.take False (bytes x.val))) ∧ ∀ a ∈ r, ∃ y, C.IsPt a y ⦄
  lane : ∀ ring planes (count i : Usize) d v, C.narrow ring → planes = 1 ∨ planes = deg P → IsVec (deg P) planes ring count.val d v → v.There →
    (∀ h l, v = .two h l → h ≤ 22) → i.val < count.val → field.Base.lane b d count i ⦃ r => C.IsPt r ((C.lanes v).getD i.val 0) ⦄
  factor : ∀ a w, ¬ C.Wide → IsFactor (deg P) (classAt C.whole) a w → a.val < C.top ∧ small C a.val = C.pick w
  wideFactor : ∀ a w, C.Wide → IsWideFactor (deg P) a w → Near C a (C.pick w)

/-- The four rings of the search. -/
inductive Known (P : Plan) : ∀ {R T : Type} [CommRing R], Dead R T → Prop
  | k : Known P (deadK (deg P))
  | f : Known P deadF
  | p : Known P deadP
  | l : firmBits P = 22 → Known P (deadL (deg P))

/-- The calls of the trait. -/
structure Laws (I : field.Whole T) : Prop extends Slots.Laws C.toField P I.checkBigInst, Algebra C P where
  known : Known P C
  rings : I.RING = ok C.whole ∧ I.SMALL = ok C.small
  base : Valid P.terms → ∀ r, classOf r = C.cls → field.Base.of P.terms r ⦃ b => IsBase C P b ⦄
  smalls : Valid P.terms → ∀ b, IsBase C P b → Smalls C P b
  small : ∀ b a y, IsBase C P b → Loose C a y → I.small b a ⦃ r => C.Is r y ⦄
  same : ∀ a b, C.good a → C.good b → I.same a b ⦃ r => (r = true ↔ C.el a = C.el b) ⦄
  is_zero : ∀ a, C.good a → I.is_zero a ⦃ r => (r = true ↔ C.el a = 0) ⦄
  power : ∀ i : Usize, i.val < C.pack → I.power i ⦃ r => C.Is r (C.basis ^ i.val) ⦄
  along : ∀ x : Slice U32, x.val.length ≤ C.pack → (¬ C.Wide → ∀ a ∈ x.val, a.val < C.top) → I.along x ⦃ r => C.Is r (C.join (nats x.val)) ⦄
  coin : ∀ st t i z j, Gives st t i → C.draw t 1 i = some ([z], j) → I.coin st ⦃ r st' => C.Is r z ∧ Gives st' t j ⦄
  put : ∀ a (out : alloc.vec.Vec U8), C.good a → out.val.length < 2 ^ 60 →
    I.put a out ⦃ r => bytes r.val = bytes out.val ++ C.put True (C.el a) ∧ (C.put True (C.el a)).length = C.size True ⦄
  take : ∀ x : Slice U8, x.val.length = C.size True → I.take x ⦃ r => Option.Rel C.Is r (C.take True (bytes x.val)) ⦄
  lanes : ∀ b ring planes (count first : Usize) d v (f : Slice T), IsBase C P b → C.narrow ring → planes = 1 ∨ planes = deg P →
    IsVec (deg P) planes ring count.val d v → v.There → 0 < count.val → count.val < cap → first.val + f.val.length ≤ count.val →
    (∀ a ∈ f.val, C.good a) → I.lanes b d count first f ⦃ r =>
      C.Is r (∑ i ∈ range f.val.length, (f.val.map C.el).getD i 0 * (C.lanes v).getD (first.val + i) 0) ⦄
  group : ∀ b ring planes (count a z : Usize) d v, IsBase C P b → C.narrow ring → planes = 1 ∨ planes = deg P →
    IsVec (deg P) planes ring count.val d v → v.There → count.val < cap → a.val < z.val → z.val ≤ count.val →
    z.val ≤ (a.val / C.pack + 1) * C.pack → I.group b d count a z ⦃ r =>
      C.Is r (∑ i ∈ Ico a.val z.val, C.basis ^ (i % C.pack) * (C.lanes v).getD i 0) ⦄
  groupWide : ∀ b (count a z : Usize) d v, IsBase C P b → C.Wide → IsPoints (deg P) (zRing 22) count.val d v → count.val < cap → a.val < z.val →
    z.val ≤ count.val → z.val ≤ (a.val / C.pack + 1) * C.pack → I.group b d count a z ⦃ r =>
      C.Is r (∑ i ∈ Ico a.val z.val, C.basis ^ (i % C.pack) * (C.lanes v).getD i 0) ⦄

/-- What the rules of a firm batch give to the search. -/
structure Facts (b : Seen) (len : ℕ) : Prop where
  plan : Laid b.P ∧ b.P.run = false ∧ Staffed b.P.terms (preparers b.P) ∧ revealIn b.P (rounds b.P) = some 0 ∧ rounds b.P ≤ len ∧ FirmOk b.P
  wires : firmBits b.P ≤ 22 ∧ (b.P.nodes.val.map (·.count.val)).sum < 2 ^ 56 ∧ b.P.folds.val = [] ∧
    ∀ n ∈ b.P.nodes.val, FirmRing (firmBits b.P) n.ring
  lines : ∀ i < b.P.lines.val.length, let L := line b.P i
    Slots.LineOk b.P L ∧ FirmRing (firmBits b.P) L.ring ∧ L.form.star = none ∧ (L.slot = none → IsWhole L.ring) ∧
    (∀ n, L.ring = .Z n → L.wire = none ∧ L.parts.val = []) ∧ ∀ p ∈ placeOf b.P i, (step b.P p).ring = L.ring ∧ (step b.P p).count = L.count
  shown : ∀ u < b.P.publics.val.length, (b.x.publics u).There
  values : ∀ L ∈ b.P.lines.val, ∀ u ∈ L.public, ∀ l, b.x.publics u.val ≠ .lanes l
  link : match b.P.link with
    | none => b.link = none ∧ b.P.ties.val = [] ∧ b.P.numbers.val = [] ∧ summed b.P = []
    | some L => Trace.Reads b.P b.x ∧ b.link.isSome ∧ Trace.drawn b.P b.x b.rid = b.link ∧ L.after.val + 3 < len
  ties : ∀ i < b.P.ties.val.length, sides b.P i ≠ [] ∧ ∀ ring, Direct b.P i ring → ∃ a < b.P.terms.n.val, owners b.P i = 2 ^ a
  sums : (summed b.P).length < cap ∧ ∀ a ∈ summed b.P, let s := step b.P a.place.val
    a.tie.val < b.P.ties.val.length ∧ a.place.val < b.P.steps.val.length ∧ s.kind = .Sum ∧ ¬ IsBare b.P a.place.val ∧
    IsWire b.P a.mu.val .Residue s.count.val ∧ ∃ w, sides b.P a.tie.val = [w] ∧ IsWire b.P w .Residue s.count.val
  owners : ∀ F ∈ b.P.firm, ∀ a ∈ F.owners.val, a.2.val < b.P.terms.n.val
  numbers : ∀ x ∈ b.P.numbers.val, x.owner.val < b.P.terms.n.val
  parts : ∀ i < b.P.lines.val.length, (line b.P i).parts.val.length < cap
  rings : ∀ p < b.P.steps.val.length, FirmRing (firmBits b.P) (step b.P p).ring
  sites : ∀ p i B, Padded b.P p i → ∀ c ∈ carrier b.P p, Bounded (siteOf b.P b.rid b.views p c i B)
  reads : ∀ w < b.P.own_wires.val, ∀ i < (node b.P w).count.val, (node b.P w).op = .Given → ¬ IsWhole (node b.P w).ring →
    (b.reads w i).1.length < cap ∧ ∀ a ∈ (.carried 0, (b.reads w i).2) :: (b.reads w i).1, ReadOk b.P (node b.P w).ring a
/-- The same for one test. -/
structure TestFacts (v : View R) (len : ℕ) : Prop where
  test : v.test < (tallies v.P)[0]!.tests.val.length ∧ Slots.TestOk C.toField v.P v.t ∧ v.t.weighed.val + v.t.levels.val.length < len
  drawn : (∃ j, Slots.weights C.toField v.P v.t (coinsOf (v.views v.t.weighed.val) 0 C.whole) 0 = some (v.w, j)) ∧
    ∀ l < v.t.levels.val.length, ∃ j, C.draw (coinsOf (v.views (v.t.weighed.val + (l + 1))) 0 C.whole) 1 0 = some ([v.z l], j)
  parts : (v.t.rows.val ≠ [] → Slots.order v.t ≠ []) ∧ (v.t.levels.val ≠ [] → v.t.rows.val ≠ []) ∧ (v.t.gap.val ≠ [] → v.link.isSome)
  size : (C.Wide → firmBits v.P = 22) ∧ ((Slots.order v.t).map fun i => (line v.P i).dot.elim 0 fun d =>
    max d.rows.val d.cols.val * d.inner.val * d.outer.val).sum < cap
  places : (∀ l < v.t.levels.val.length, let p := (nats v.t.levels.val)[l]!; let n := 2 * Slots.blocks v.t l - 2
      IsPlace v.P p .Kept C.whole n ∧ (step v.P p).senders.val = preparers v.P ∧ (step v.P p).packed = none ∧
      (∃ a ∈ (step v.P p).mask, IsWire v.P a.val C.whole n) ∧ ∃ u ∈ (step v.P p).public, IsShown v.P u.val C.whole n) ∧
    ∀ a ∈ v.t.lasts.val, IsPlace v.P a.place.val .Open C.whole 1 ∧ (step v.P a.place.val).packed = none

end Refine.SeedEngineFirm.Dispute
