import Refine.Yedoma.Statement.Profile
import Refine.Yedoma.Statement.Sorting
/-! # Items and the body of a request for a batch

Section 7 of specs/yedoma.md: names, parts, gates, and the order of a batch with its one byte form. -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Rust yedoma Classical
open _root_.seed_engine (Abort)
open Refine.SeedEngine (Matches Words64 orOrder)
open Common (Bytes q)
open profile (Kind)

/-- A digest of 64 bytes. -/
abbrev Tag := Array U8 64#usize
/-- The name of an item: the last digest of the batch that made it, and its index there. -/
structure Name where (batch : Tag) (index : ℕ)
/-- What an item keeps for life: the name of its batch, its index, the preparers and the online set that the batch named, or 0. -/
structure Origin where (rid : Tag) (index : ℕ) (preparers online : U32)
/-- What all know of a part of a nonce: the turn of its leaders and the slot of its residues. -/
structure New where (turn slot : ℕ)
/-- A part that an attempt names: a new one by its number among those of its kind, or a carried one. -/
inductive Named | new (i : ℕ) | carried (x : Name)
/-- The slot of the bits, the vectors a and b, the masks, the marks and the tables A and B of the slots of a part. -/
structure Near where (slot : ℕ) (a b zeta : List ℕ) (lambda high low : List U64)
structure Part where (origin : Origin) (kind : Kind) (new : New) (y : List ℕ) (summands : List (List ℕ)) (own : List ℕ) (near : Near)
structure Low where (origin : Origin) (w1 : List (List U64)) (near : Near)
structure Gate where (origin : Origin) (m : List ℕ)
/-- The online set or 0, the new parts K and F, the parts of each attempt, and the number of new gates. -/
structure Order where (online : U32) (kept fresh : List New) (attempts : List (Named × Named)) (gates : ℕ)
/-- What a preparer holds when a batch passes, and what the coordinator sees. -/
structure Outputs where (digest : Tag) (kept fresh : List (Option Part)) (attempts : List (Option Low)) (gates : List Gate)
structure Outcomes where (rid digest : Tag) (kept fresh attempts : List Bool)
instance : Inhabited New := ⟨⟨0, 0⟩⟩
instance : Inhabited Named := ⟨.new 0⟩
instance : Inhabited items.Named := ⟨.New 0#usize⟩

/-! ## Readings of the code's values -/
def Name.of (x : items.Name) : Name := ⟨x.batch, x.index.val⟩
def Origin.of (x : items.Origin) : Origin := ⟨x.rid, x.index.val, x.preparers, x.online⟩
def New.of (x : items.New) : New := ⟨x.turn.val, x.slot.val⟩
def Named.of : items.Named → Named
  | .New i => .new i.val
  | .Carried x => .carried (.of x)
def Near.of (x : items.Near) : Near := ⟨x.slot.val, nats x.a.val, nats x.b.val, nats x.zeta.val, x.lambda.val, x.high.val, x.low.val⟩
def Part.of (x : items.Part) : Part :=
  ⟨.of x.origin, x.kind, .of x.new, nats x.y.val, x.summands.val.map (nats ·.val), nats x.own.val, .of x.near⟩
def Low.of (x : items.Low) : Low := ⟨.of x.origin, x.w1.val.map (·.val), .of x.near⟩
def Gate.of (x : items.Gate) : Gate := ⟨.of x.origin, nats x.m.val⟩
def Order.of (x : items.Order) : Order := ⟨x.online, x.kept.val.map .of, x.fresh.val.map .of,
  x.attempts.val.map fun a => (.of a.val[0]!, .of a.val[1]!), x.gates.val⟩
def Outputs.of (x : items.Made) : Outputs := ⟨x.digest, x.kept.val.map (·.map .of), x.fresh.val.map (·.map .of),
  x.attempts.val.map (·.map .of), x.gates.val.map .of⟩
def Outcomes.of (x : items.Seen) : Outcomes := ⟨x.rid, x.digest, x.kept.val, x.fresh.val, x.attempts.val⟩

/-! ## The shapes of items -/
/-- n residues under the modulus m. -/
def Residues (m n : ℕ) (l : List ℕ) : Prop := l.length = n ∧ ∀ x ∈ l, x < m
section Shapes
variable (p : Profile)
/-- The points of n bits, in as many planes as the field has degrees. -/
def Profile.Planes (n : ℕ) (l : List U64) : Prop := l.length = p.degree * upTo n 64
def Origin.Fits (x : Origin) : Prop :=
  x.index < 256 ∧ x.preparers.val < 2 ^ p.n ∧ card x.preparers = p.m ∧ x.online &&& x.preparers = x.online
def Near.Fits (k : Kind) (x : Near) : Prop :=
  let s := shape k
  x.slot < p.slots ∧ Residues 1021 (s.slots * (s.places / 2 ^ s.inner)) x.a ∧ Residues 1021 (s.slots * 2 ^ s.inner) x.b ∧
    Residues 1021 s.slots x.zeta ∧ p.Planes s.slots x.lambda ∧ p.Planes (s.slots * 34) x.high ∧ p.Planes (s.slots * 32) x.low
def Part.Fits (x : Part) : Prop :=
  let n := (shape x.kind).places
  x.kind ≠ .Low ∧ x.origin.Fits p ∧ x.new.turn < p.m ∧ x.new.slot < p.slots ∧ Residues q n x.y ∧ x.summands.length = p.leaders ∧
    (∀ l ∈ x.summands, Residues q n l) ∧ Residues q (if 0 < p.leaders then n else 0) x.own ∧ x.near.Fits p x.kind
def Low.Fits (x : Low) : Prop := x.origin.Fits p ∧ x.w1.length = p.slots ∧
  (∀ s < p.slots, p.Planes (4 * (p.top s).2) x.w1[s]!) ∧ x.near.Fits p .Low
def Gate.Fits (x : Gate) : Prop := x.origin.Fits p ∧ Residues q 1536 x.m
end Shapes

/-! ## Orders -/
namespace Order
variable (o : Order)
/-- The index of new part i of a kind or of attempt i, and of gate i. -/
def index : Kind → ℕ → ℕ
  | .Kept, i => i
  | .Fresh, i => o.kept.length + i
  | .Low, i => o.kept.length + o.fresh.length + i
def gate (i : ℕ) : ℕ := o.index .Low (o.attempts.length + i)
/-- The named parts with their kinds, K before F. -/
def named : List (Named × Kind) := o.attempts.flatMap fun a => [(a.1, .Kept), (a.2, .Fresh)]
/-- The name of a part in the batch with the last digest g. -/
def nameOf (g : Tag) : Named × Kind → Name
  | (.new i, k) => ⟨g, o.index k i⟩
  | (.carried x, _) => x
/-- The carried parts in the order of the request, and their batches in the order in which they are first named. -/
def carried : List (Name × Kind) := o.named.filterMap fun | (.carried x, k) => some (x, k) | _ => none
def batches : List Tag := o.carried.foldl (fun l x => if x.1.batch ∈ l then l else l ++ [x.1.batch]) []
/-- The three bytes of a named part. -/
def entry : Named → Bytes
  | .new i => le 1 0 ++ le 2 i
  | .carried x => le 1 (o.batches.idxOf x.batch + 1) ++ le 2 x.index
def bytes : Bytes :=
  le 4 o.online.val ++ [o.kept.length, o.fresh.length, o.attempts.length, o.gates, o.batches.length].map (.ofNat 256) ++
    o.batches.flatMap (Rust.bytes ·.val) ++ (o.kept ++ o.fresh).flatMap (fun x => le 1 x.turn ++ le 1 x.slot) ++
    o.named.flatMap (o.entry ·.1)
/-- The new parts of a kind. -/
def news (k : Kind) : List New := if k = .Kept then o.kept else o.fresh
/-- Counts and numbers lie in range, and no part is named twice. A new part is known by its kind and number, and a carried part by its
name alone. -/
structure Formed : Prop where
  counts : o.kept.length ≤ 64 ∧ o.fresh.length ≤ 64 ∧ o.attempts.length ≤ 64 ∧ o.gates ≤ 64 ∧
    0 < o.kept.length + o.fresh.length + o.attempts.length + o.gates
  small : ∀ x ∈ o.kept ++ o.fresh, x.turn < 256 ∧ x.slot < 256
  range : ∀ x ∈ o.named, match x.1 with | .new i => i < (o.news x.2).length | .carried y => y.index < 256
  once : o.named.Nodup ∧ (o.carried.map (·.1)).Nodup
/-- There are M preparers, and T of them are named as online if the profile asks for it, and else none. -/
def Sets (p : Profile) (preparers online : U32) : Prop :=
  card preparers = p.m ∧ online &&& preparers = online ∧ card online = if p.fixed ∧ p.t < p.m then p.t else 0
/-- The formed order that has these bytes, if it names such sets. -/
def decode (p : Profile) (preparers : U32) (b : Bytes) : Except Abort Order :=
  if h : ∃ o : Order, o.Formed ∧ o.bytes = b then (if Sets p preparers h.choose.online then .ok h.choose else .error .Order)
  else .error .Malformed
/-- What all know of these named parts, if they are there and use up the list for carried parts. -/
def known : List (Named × Kind) → List New → Option (List New)
  | [], c => if c = [] then some [] else none
  | (.new i, k) :: rest, c => do pure ((← (o.news k)[i]?) :: (← known rest c))
  | (.carried _, _) :: rest, c => do pure ((← c.head?) :: (← known rest c.tail))
/-- The turns and slots of new parts lie in range, and both parts of an attempt have one turn and, unless there are leaders, the slot
of its bits. -/
def Fits (p : Profile) (carried : List New) : Prop :=
  (∀ x ∈ o.kept ++ o.fresh, if 0 < p.leaders then x.turn < p.m ∧ x.slot = 0 else x.turn = 0 ∧ x.slot < p.slots) ∧
  ∃ all ∈ o.known o.named carried, ∀ k < o.attempts.length, all[2 * k]!.turn = all[2 * k + 1]!.turn ∧
    (0 < p.leaders ∨ all[2 * k]!.slot = p.bitSlot k o.attempts.length ∧ all[2 * k + 1]!.slot = p.bitSlot k o.attempts.length)
/-- What the parties take from memory for the name of the batch. -/
def held (carried : List (Origin × New)) : Bytes := carried.flatMap fun x => Rust.bytes x.1.rid.val ++ le 1 x.2.turn ++ le 1 x.2.slot
/-- All lists are under the cap. -/
def Small : Prop := o.kept.length < lanes ∧ o.fresh.length < lanes ∧ o.attempts.length < lanes
end Order

/-- **The calls on orders.** decode returns on all bytes. -/
def OnOrders : Prop := Words64 →
  (∀ (c : profile.Profile) (U : U32) (b : Slice U8),
    items.Order.decode c U b ⦃ r => Matches (Order.of · = ·) r (Order.decode (.of c) U (bytes b.val)) ⦄) ∧
  (∀ o : Order, o.Formed → ∀ p U, Order.Sets p U o.online → Order.decode p U o.bytes = .ok o) ∧
  ∀ x : items.Order, let o := Order.of x
    o.Small → items.Order.encode x ⦃ r => bytes r.val = o.bytes ⦄ ∧
      items.Order.carried x ⦃ r => r.val.map (fun a => (Name.of a.1, a.2)) = o.carried ⦄ ∧ items.Order.batches x ⦃ r => r.val = o.batches ⦄ ∧
      (∀ i : Usize, i.val < 2 ^ 32 → (∀ k, items.Order.index x k i ⦃ r => r.val = o.index k i.val ⦄) ∧
        items.Order.gate x i ⦃ r => r.val = o.gate i.val ⦄) ∧
      (∀ g (k side : Usize) y, side.val < 2 → o.named[2 * k.val + side.val]? = some y → (∀ i, y.1 = .new i → i < 2 ^ 32) →
        items.Order.name x g k side ⦃ r => Name.of r = o.nameOf g y ⦄) ∧
      (∀ (c : profile.Profile) (l : Slice items.New), (Profile.of c).Valid →
        items.Order.fits x c l ⦃ r => r = orOrder (o.Fits (.of c) (l.val.map .of)) ⦄) ∧
      ∀ l : Slice (items.Origin × items.New), l.val.length < lanes →
        items.Order.held x l ⦃ r => bytes r.val = Order.held (l.val.map fun a => (.of a.1, .of a.2)) ⦄

end Refine.Yedoma
