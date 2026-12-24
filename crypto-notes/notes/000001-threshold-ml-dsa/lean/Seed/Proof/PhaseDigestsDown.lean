import Seed.Proof.PhaseDigestsStay
/-! # Members, deliveries and posts on digests, and the inputs that a round hashes -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Real
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {K G Col I V Dg Tl Root Bs Sd Cn EK DK Ct Hs α β : Type} {k f : ℕ}
  [Fintype Bs] [Fintype EK] [Fintype Ct] {w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f}

/-- The hosts on objects and on digests. -/
abbrev gO (kem : Kem Sd Cn EK DK Ct K) (x : Secrets F Bs Sd Cn EK f) (z : Oracles w.toCore) : Host F w.τ :=
  host w x.1 (addressed kem x) z
abbrev gD (kem : Kem Sd Cn EK DK Ct K) (x : Secrets F Bs Sd Cn EK f) (z : Oracles w.toCore) (e : Hashes w.toCore Hs) :
    Host F (τ w.toCore Hs) := dHost kem x z.1 e

section Maps
variable (h : In w.toCore Hs → Hs) (c : Code w.toCore Hs)
def dgM (m : Member F w.τ) : Member F (τ w.toCore Hs) where
  batch := m.batch
  out := m.out
  last := m.last
  joins := m.joins
  held i := (m.held i).map (dgD h c)
  shares := m.shares
  values := m.values
  squares := m.squares
  went := m.went
  digits := m.digits
  opened := m.opened
  seen s i := (m.seen s i).map (.map (dgCtx h c) (dgB h c))
  twice := m.twice
  found := m.found
def dgX (y : Inbox F w.τ) : Inbox F (τ w.toCore Hs) :=
  (fun s i => (y.1 s i).map fun a => (dgCtx h c a.1, dgB h c a.2.1, a.2.2),
    fun s i => (y.2 s i).map (.map (dgCtx h c) (dgB h c)))
def dgPost (o : Post F w.τ) : Post F (τ w.toCore Hs) := (dgCtx h c o.1, dgB h c o.2.1, o.2.2)
def dgOut (o : Out F w.τ) : Out F (τ w.toCore Hs) := o.map fun a => (dgM h c a.1, a.2.map (dgPost h c))

/-- The parts and slices that came with a delivery. -/
def attached {τ' : Types} (y : Inbox F τ') (p : Option (Part F τ') → In w.toCore Hs) (s : Option (Slice F τ') → In w.toCore Hs) :
    Finset (In w.toCore Hs) := w.base.committee.biUnion fun i => ((y.1 .deal i).map (p ·.2.2.1)).toFinset ∪
  ((y.1 .spread i).map (s ·.2.2.2)).toFinset ∪ ((y.1 .spreadKeys i).map (s ·.2.2.2)).toFinset
/-- The member that replays. -/
def mid {τ' : Types} (q : Plan F τ') (m : Member F τ') (y : Inbox F τ') : Member F τ' :=
  if m.last = some .reveal then catchUp q m y else m
variable (g : Host F w.τ) (m : Member F w.τ) (y : Inbox F w.τ)
/-- The inputs that a round of m on the delivery y may hash and not show, in four layers. Each layer reads the digests
of the layers before it. -/
def hidden (n : ℕ) : Finset (In w.toCore Hs) :=
  let q := g.plan; let H := g.tablesOf m y; let m' := mid q m y; let sd := seedsIn q m (view q m y).1
  match n with
  | 0 => {.run (nameOf q m, g.listed m y), .run (runOf q m)} ∪ attached y .part .slice ∪
      w.base.committee.biUnion fun i => w.base.committee.biUnion fun l => insert (.slice (trueSlices q H m' sd i l))
        ((sd i).map fun s => In.part (parts q H (frameOf q m') i s l)).toFinset
  | 1 => w.base.committee.biUnion fun i =>
      ((trueId q H m' sd i).map (inId h c)).toFinset ∪ (((recorded q m').2 i).map (inId h c)).toFinset
  | 2 => {inCounted h c (countedOf q m), inCounted h c (recorded q m')}
  | 3 => {inGo h c (countedOf q m, m.squares.getD 0),
      inGo h c (countedOf q m, (m.squares <|> decoded q m (view q m y).1).getD 0), inRead h c (trueRead q H m' sd)}
  | _ => ∅
end Maps

variable (c : Code w.toCore Hs) (L : Finset (In w.toCore Hs)) in
/-- At the runs of L the oracles on digests are those on objects. -/
structure Agrees (z : Oracles w.toCore) (e : Hashes w.toCore Hs) : Prop where
  stream : ∀ r, .run r ∈ L → e.2.1 (e.1 (.run r)) = z.2.1 r
  weigh : ∀ r, .run r ∈ L → ∀ κ i d, BackP e.1 c L d →
    e.2.2 (e.1 (.run r)) κ i (cut (w := w.toCore) (dgList e.1 c .part c.read d)) = z.2.2 r κ i d
variable (h : In w.toCore Hs → Hs) (c : Code w.toCore Hs) (L : Finset (In w.toCore Hs)) in
/-- The posts that a member keeps are read back from their digests. -/
structure Keeps (q : Plan F w.τ) (m : Member F w.τ) : Prop where
  held : ∀ i d, m.held i = some d → i ∈ w.base.committee ∧ BackP h c L d.1 ∧ inId h c (runOf q m, i, d) ∈ L
  seen : ∀ s i a, m.seen s i = some a → BackC h c L a.1 ∧ BackB h c L a.2
variable (h : In w.toCore Hs → Hs) (c : Code w.toCore Hs) (L : Finset (In w.toCore Hs)) in
/-- So are the posts of a delivery to j, and something came wherever a label stands for j's digest. -/
structure Heard (j : F) (y : Inbox F w.τ) : Prop where
  first : ∀ s i a, y.1 s i = some a → a.2.1.step = s ∧ BackC h c L a.1 ∧ BackB h c L a.2.1 ∧
    (∀ d, a.2.1 = .deal d → a.2.2.1 = none → d.1 (c.free j) = none) ∧
    ∀ d, a.2.1 = .spread d → a.2.2.2 = none → d (c.free j) = none
  second : ∀ s i a, y.2 s i = some a → BackC h c L a.1 ∧ BackB h c L a.2
end Seed.Phase.Real
