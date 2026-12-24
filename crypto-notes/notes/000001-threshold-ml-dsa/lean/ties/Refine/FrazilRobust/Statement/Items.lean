import Refine.FrazilRobust.Statement.Profile
import Refine.Frazil.Statement.Stock
import Refine.Frazil.Statement.Forms
import Refine.Frazil.Statement.Script
import Refine.SeedEngineFirm.Statement.Tally
import Rust.FrazilRobust.Funs.Items
import Rust.FrazilRobust.Funs.Stock
/-! # The body of a request, sources, and items in memory

The body in section 5 and the sources in section 7 of specs/frazil-robust.md, and the marks of section 8 of
specs/frazil.md. -/
noncomputable section
namespace Refine.FrazilRobust
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P)
open seed_engine.firm.tally (Birth)
open Refine.SeedEngineFirm (birthName birthBytes)
open frazil_robust.items (Order Told)
open frazil_robust.stock (Held Ready Mark)

/-! ## Bodies and sources -/
def bodyOf (o : Order) : Bytes := le 2 o.attempts.val ++ le 2 o.kits.val ++ le 2 o.coins.val ++ le 1 o.short.toNat ++ bytes o.late.val
def InBounds (o : Order) : Prop := o.attempts.val ≤ 128 ∧ o.kits.val ≤ 512 ∧ o.coins.val ≤ 128 ∧ 0 < o.attempts.val + o.kits.val
/-- The counts that a body names. -/
def orderIn (b : Bytes) : Except Abort Order :=
  if b.length ≠ 39 ∨ 1 < (b.getD 6 0).val then .error .Malformed
  else if h : ∃ o, InBounds o ∧ bodyOf o = b then .ok h.choose else .error .Order
/-- The preparers, the slot of item y, and the panel of part a of attempt y. -/
def crew (s : items.Source) : ℕ := s.birth.preparers.val
def slotOf (s : items.Source) (y : ℕ) : ℕ := y % s.slots.val
def panelOf (p : Profile) (s : items.Source) (a y : ℕ) : ℕ := arcIn (crew s) y (panelSize p a)
/-- T or more holders prepare under the key of g, on M - 2f slots. -/
structure IsSource (g : Group) (s : items.Source) : Prop where
  key : s.birth.kid = g.kid ∧ s.birth.setup = g.setup
  body : InBounds s.order ∧ bodyOf s.order = bytes s.birth.body.val
  crew : crew s < 2 ^ g.profile.n.val ∧ g.profile.t.val ≤ card (crew s)
  made : bytes s.rid.val = birthName s.birth ∧ s.slots.val = card (FrazilRobust.crew s) - 2 * g.profile.f.val
/-- The source of a birth, and that with these 171 bytes. -/
def sourceOf (g : Group) (b : Birth) : Except Abort items.Source := do
  let _ ← orderIn (bytes b.body.val)
  if h : ∃ s, IsSource g s ∧ s.birth = b then .ok h.choose else .error .Order
def sourceIn (g : Group) (b : Bytes) : Except Abort items.Source := do
  let _ ← orderIn (b.drop 132)
  if h : ∃ s, IsSource g s ∧ birthBytes s.birth = b then .ok h.choose else .error .Order
/-- The blocks of the noise key of j and of the term key of j < l. -/
def noiseKey (y j : ℕ) : ℕ := attemptAt y + 576 + 2 * j
def termKey (y j l : ℕ) : ℕ := attemptAt y + 640 + 2 * (32 * j + l)

/-! ## Memory -/
/-- A batch after a new mark on attempt or kit i. No mark spends the item. -/
def attemptTo (k : Option Mark) (i : ℕ) (h : Held) : Held :=
  { h with attempts := alter h.attempts i (·.bind fun a => k.map fun k => { a with mark := k }) }
def kitTo (k : Option Mark) (i : ℕ) (h : Held) : Held := { h with kits := alter h.kits i (·.bind fun a => k.map fun k => (a.1, k)) }
def coinSpent (i : ℕ) (h : Held) : Held := { h with coins := alter h.coins i fun _ => false }
/-- The attempts that have no commitment are spent. -/
def unsentSpent (h : Held) : Held := { h with attempts := Script.vec (h.attempts.val.map (·.filter (·.mark ≠ .Sent))) }
/-- The held attempts, kits and coins of a batch. -/
def left (h : Held) : List ℕ := [h.attempts.val.countP (·.isSome), h.kits.val.countP (·.isSome), h.coins.val.count true]

abbrev Shelf := List Held
namespace Shelf
variable (m : Shelf)
/-- The first batch whose last digest begins with these bytes. -/
def batch (first : Bytes) : Option ℕ := m.findIdx? fun h => first <+: bytes h.digest.val
def held (first : Bytes) : Option Held := (m.batch first).bind (m[·]?)
/-- A held attempt or kit with its batch, and its mark. -/
def attempt (x : Ident) : Option (Ready × Held) := (m.held x.1).bind fun h => h.attempts.val[x.2]?.join.map (·, h)
def kit (x : Ident) : Option ((items.Kit × Mark) × Held) := (m.held x.1).bind fun h => h.kits.val[x.2]?.join.map (·, h)
def attemptMark (x : Ident) : Option Mark := (m.attempt x).map (·.1.mark)
def kitMark (x : Ident) : Option Mark := (m.kit x).map (·.1.2)
def FreeCoin (x : Ident) : Prop := ∃ h ∈ m.held x.1, h.coins.val[x.2]? = some true
/-- Changes the batch that these bytes name. -/
def change (first : Bytes) (f : Held → Held) : Shelf := (m.batch first).elim m (m.modify · f)
def markAttempt (x : Ident) (k : Option Mark) : Shelf := m.change x.1 (attemptTo k x.2)
def markKit (x : Ident) (k : Option Mark) : Shelf := m.change x.1 (kitTo k x.2)
/-- Spends an attempt (kind 0), a kit (1), a coin (2) or all items (3) of batch number b. -/
def spend (b kind i : ℕ) : Shelf := match kind with
  | 0 => m.modify b (attemptTo none i)
  | 1 => m.modify b (kitTo none i)
  | 2 => m.modify b (coinSpent i)
  | _ => m.eraseIdx b
/-- Drops the batches that hold nothing and wait for nothing. -/
def sweep : Shelf := m.filter fun h => left h ≠ [0, 0, 0] ∨ h.waits
end Shelf

/-- The lengths and ranges of an attempt, a kit and a batch. An attempt has its commitment unless it waits for it. -/
structure FitReady (a : Ready) : Prop where
  data : Sized 1280 q a.data.lanes.val ∧ Sized 256 P a.data.u.val ∧ Sized 256 (2 ^ 17) a.data.shown.val
  w : if a.mark = .Sent then a.w.val = [] else Sized 1536 (2 ^ 14) a.w.val
def FitKit (p : Profile) (k : items.Kit) : Prop := k.mask.val < P ∧ Sized 128 (2 ^ deg p) k.bits.val ∧ k.told.shown.val < 2 ^ 22
structure FitHeld (g : Group) (h : Held) : Prop where
  source : IsSource g h.source
  attempts : h.attempts.val.length = h.source.order.attempts.val ∧ ∀ a, some a ∈ h.attempts.val → FitReady a
  kits : h.kits.val.length ≤ h.source.order.kits.val ∧ ∀ k, some k ∈ h.kits.val → FitKit g.profile k.1
  coins : h.coins.val.length = h.source.order.coins.val
/-- Up to 64 batches, whose last digests differ in the first eight bytes. Batches with one name have one source. -/
def FitShelf (g : Group) (m : Shelf) : Prop := m.length ≤ 64 ∧ (∀ h ∈ m, FitHeld g h) ∧ (m.map fun h => (bytes h.digest.val).take 8).Nodup ∧
  ∀ a ∈ m, ∀ b ∈ m, a.source.rid = b.source.rid → a.source = b.source

/-! ## Claims -/
/-- **The body of a request.** decode returns on all bytes. -/
def Orders : Prop := Words64 →
  (∀ b : Slice U8, Order.decode b ⦃ r => Matches (· = ·) r (orderIn (bytes b.val)) ⦄) ∧
  (∀ o o', InBounds o → InBounds o' → bodyOf o = bodyOf o' → o = o') ∧
  ∀ o : Order, Order.encode o ⦃ r => bytes r.val = bodyOf o ⦄ ∧ Order.fits o ⦃ r => (r = true ↔ InBounds o) ⦄

/-- **Sources.** new returns on all births whose body has under 2^60 bytes, and the panel of part 2 holds that of part 1. -/
def Sources : Prop := Words64 → items.Source.BYTES ⦃ r => r.val = 171 ⦄ ∧
  (∀ n : Usize, n.val ≤ 2 ^ 16 → items.upto n ⦃ r => nats r.val = List.range n.val ⦄) ∧
  (∀ y j l : Usize, y.val < 2 ^ 32 → j.val < 32 → l.val < 32 →
    items.noise_key y j ⦃ r => r.val = noiseKey y.val j.val ⦄ ∧ items.term_key y j l ⦃ r => r.val = termKey y.val j.val l.val ⦄) ∧
  ∀ g : Group, Robust g.profile →
    (∀ b : Birth, b.body.val.length < 2 ^ 60 → items.Source.new g b ⦃ r => Matches (· = ·) r (sourceOf g b) ⦄) ∧
    (∀ s s', IsSource g s → IsSource g s' → birthBytes s.birth = birthBytes s'.birth → s = s') ∧
    ∀ s, IsSource g s → (birthBytes s.birth).length = 171 ∧ 0 < s.slots.val ∧ s.slots.val ≤ g.profile.slots.val ∧
      items.Source.preparers s ⦃ r => r.val = crew s ⦄ ∧ ∀ y : Usize, y.val < 2 ^ 32 → items.Source.slot s y ⦃ r => r.val = slotOf s y.val ⦄ ∧
        (∀ a : Usize, a.val < 2 → items.Source.panel s g.profile a y ⦃ r => r.val = panelOf g.profile s a.val y.val ⦄ ∧
          card (panelOf g.profile s a.val y.val) = panelSize g.profile a.val ∧ panelOf g.profile s a.val y.val &&& crew s = panelOf g.profile s a.val y.val) ∧
        panelOf g.profile s 0 y.val &&& panelOf g.profile s 1 y.val = panelOf g.profile s 0 y.val

/-- **The calls of stock.rs compute these steps,** on all memory. -/
def Stocks : Prop := stock.Stock.Insts.CoreDefaultDefault.default ⦃ s => s.val = [] ⦄ ∧
  (∀ x k, stock.marked x k ⦃ r => (r = true ↔ x = some k) ⦄) ∧ (∀ h, Held.spend_sent h ⦃ r => r = unsentSpent h ⦄) ∧
  (∀ h i, Held.spend_coin h i ⦃ r => r = coinSpent i.val h ⦄) ∧
  (∀ (d : Digest) (first : Slice U8), first.val.length ≤ 64 → stock.begins d first ⦃ r => (r = true ↔ bytes first.val <+: bytes d.val) ⦄) ∧
  ∀ s : stock.Stock, let m : Shelf := s.val
  (∀ first : Slice U8, first.val.length ≤ 64 → stock.Stock.batch s first ⦃ r => r.map (·.val) = m.batch (bytes first.val) ⦄) ∧
  (∀ x, stock.Stock.attempt s x ⦃ r => r = m.attempt (ident x) ⦄ ∧ stock.Stock.kit s x ⦃ r => r = m.kit (ident x) ⦄ ∧
    stock.Stock.kit_mark s x ⦃ r => r = m.kitMark (ident x) ⦄ ∧ ∀ k,
    stock.Stock.mark_attempt s x k ⦃ r => r.val = m.markAttempt (ident x) k ⦄ ∧ stock.Stock.mark_kit s x k ⦃ r => r.val = m.markKit (ident x) k ⦄) ∧
  (∀ b : Usize, ∀ h ∈ m[b.val]?, stock.Stock.count s b ⦃ r => nats r.val = left h ⦄ ∧
    ∀ (kind : U8) (i : Usize), stock.Stock.spend s b kind i ⦃ r => r.val = m.spend b.val kind.val i.val ⦄) ∧
  stock.Stock.sweep s ⦃ r => r.val = m.sweep ⦄

end Refine.FrazilRobust
