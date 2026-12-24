import Refine.LargeEngine.Statement.Plan
import Rust.FrazilLarge.Funs.Items
/-! # Profiles, sets of holders and the body of a request

Sections 1, 3, 4 and 7 of specs/frazil-large.md, and the crate's form for few signers (signers inside, section 1 of proofs/tables-large-alone.md), which takes
any T from f + 1 to N. The specification
reads the fields of a profile as numbers. -/
noncomputable section
namespace Refine.FrazilLarge
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat)
open large_engine.points (Terms)
open seed_engine (Abort)
open Common (Bytes)

/-! ## Rows and parts -/
/-- The table, by N and f: T, T₁, T₂ and r_w. -/
def table : ℕ → ℕ → Option (ℕ × List ℕ)
  | 7, 2 => some (5, [4, 5, 12])
  | 13, 4 => some (9, [7, 9, 12])
  | 25, 8 => some (17, [13, 19, 12])
  | 50, 16 => some (34, [25, 36, 13])
  | 100, 33 => some (67, [50, 68, 13])
  | _, _ => none
/-- The profile of a key: a row in any form, or with few signers any T from f + 1 to N. -/
structure Listed (p : Profile) : Prop where
  terms : IsList p.terms p.terms.n.val p.terms.f.val ((p.terms.n.val + 1 - 2 * p.terms.f.val) / 2)
  row : ∃ x ∈ table p.terms.n.val p.terms.f.val, nats p.panels.val ++ [p.digits.val] = x.2 ∧
    if p.few then p.absent ∧ p.terms.f.val < p.t.val ∧ p.t.val ≤ p.terms.n.val else p.t.val = x.1
/-- The five bytes. -/
def profileBytes (p : Profile) : Bytes := le 1 p.t.val ++ le 1 p.terms.n.val ++ le 1 p.terms.f.val ++
  le 1 (p.chain.toNat + 2 * p.groups.toNat + 4 * p.absent.toNat + 8 * p.few.toNat) ++ le 1 1
def panelSize (p : Profile) (a : ℕ) : ℕ := (nats p.panels.val).getD a 0
/-- The terms of the members m of a list, on these slots. All holders on all slots give the list itself. -/
def termsAmong (t : Terms) (m : List ℕ) (slots : ℕ) : Terms :=
  if m.length = t.n.val ∧ slots = t.slots.val then t else
    { t with n := word m.length, slots := word slots, numbers := arr 256#usize fun j => .ofNat 256 (m.getD j 0) }
/-- The profile of a batch among the members m, and whether the key admits it. -/
def partOf (k : Profile) (m : List ℕ) (slots : ℕ) : Profile :=
  { k with terms := termsAmong k.terms m slots
           panels := .from [word (min (panelSize k 0) m.length), word (min (panelSize k 1) m.length)] (by simp) }
def Admitted (k : Profile) (m : List ℕ) (slots : ℕ) : Prop := Rising k.terms.n.val m ∧ (k.few ∨ k.t.val ≤ m.length) ∧
  1 ≤ slots ∧ slots ≤ k.terms.slots.val ∧ 2 * (k.terms.f.val + slots - 1) < m.length
def among (k : Profile) (m : List ℕ) (slots : ℕ) : Option Profile := if Admitted k m slots then some (partOf k m slots) else none
/-- p is a part of the key k. Batches run on parts only with absent holders, and else on k itself, which seatOf tests. -/
def Part (k p : Profile) : Prop := ∃ m slots, among k m slots = some p
def Seated (p : Profile) : Prop := ∃ k, Listed k ∧ Part k p
/-- All holders on other slots. -/
def onSlots (k : Profile) (slots : ℕ) : Profile := { k with terms := termsAmong k.terms (List.range k.terms.n.val) slots }
/-- The numbers of the preparers, and the rank of a number. -/
def membersOf (p : Profile) : List ℕ := (List.range p.terms.n.val).map (numberAt p.terms)
def rankOf (p : Profile) (j : ℕ) : Option ℕ := (membersOf p).findIdx? (· = j)
/-- V, κ_z, the bundles of 1,280 residues, and the places of both parts. -/
def valuesOf (p : Profile) : ℕ := 4 * p.terms.slots.val
def turnsOf (p : Profile) : ℕ := 2 ^ Nat.log 2 p.terms.slots.val
def bundles (p : Profile) : ℕ := 1280 / turnsOf p
def places (a : ℕ) : ℕ := if a = 0 then 1280 else 1536
/-- Where piece k of part a starts, and the panel of part a from holder first on. -/
def cut (p : Profile) (a k : ℕ) : ℕ := places a * k / p.terms.n.val
def panel (p : Profile) (a first : ℕ) : List ℕ := (List.range (panelSize p a)).map fun i => (first + i) % p.terms.n.val
/-- j₀ for the number D. -/
def firstCell (D : ℕ) : ℕ := upTo (D + 6588621948905050795) (2 ^ 57) % 128

/-! ## Sets -/
def setLength (p : Profile) : ℕ := upTo p.terms.n.val 8
/-- One bit for each member. A number past the bytes is read modulo their bits. -/
def setBytes (p : Profile) (m : List ℕ) : Bytes := le (setLength p) (∑ j ∈ (m.map (· % (8 * setLength p))).toFinset, 2 ^ j)
def setOf (b : Bytes) : List ℕ := (List.range (8 * b.length)).filter (number b).testBit
/-- The signers, if the bytes name T holders. -/
def signersOf (p : Profile) (b : Bytes) : Option (List ℕ) :=
  if b.length = setLength p ∧ (setOf b).length = p.t.val ∧ ∀ j ∈ setOf b, j < p.terms.n.val then some (setOf b) else none

/-! ## Orders -/
def Loads (o : Order) : Prop := o.kits = false ∧ o.count.val = 0 ∧ o.short = false
def Attempts (o : Order) : Prop := o.kits = false ∧ 0 < o.count.val
def Bounded (o : Order) : Prop := (1 ≤ o.count.val ∨ Loads o) ∧ o.count.val ≤ (if o.kits then 576 else 144) ∧ ¬ (o.kits ∧ o.short)
def orderBytes (o : Order) : Bytes := le 1 o.kits.toNat ++ le 2 o.count.val ++ le 1 o.short.toNat
def byteAt (b : Bytes) (i : ℕ) : ℕ := (b.getD i 0).val
def test (c : Prop) (e : Abort) : Except Abort Unit := if c then .ok () else .error e
def orderOf (b : Bytes) : Except Abort Order := do
  test (b.length = 4 ∧ byteAt b 0 ≤ 1 ∧ byteAt b 3 ≤ 1) .Malformed
  let o : Order := ⟨byteAt b 0 = 1, word (byteAt b 1 + 256 * byteAt b 2), byteAt b 3 = 1⟩
  test (Bounded o) .Order
  pure o
/-- The fold, and the sets. -/
def foldOf (p : Profile) (o : Order) : ℕ := if Attempts o then 2 ^ Nat.log 2 (max 1 (min 16 (valuesOf p / o.count.val))) else 1
def setsOf (p : Profile) (o : Order) : ℕ := upTo o.count.val (valuesOf p)
/-- The body of a request under the key k. -/
def bodyOf (k : Profile) (o : Order) (s : Seat) : Bytes := orderBytes o ++ if k.absent then
  setBytes k (membersOf s.profile) ++ le 1 s.profile.terms.slots.val ++ (if Attempts o then bytes s.load.val else []) else []
/-- The order and the seat in a body. -/
def seatOf (k : Profile) (b : Bytes) : Except Abort (Order × Seat) := do
  let head := if k.absent then 5 + setLength k else 4
  test (head ≤ b.length) .Malformed
  let o ← orderOf (b.take 4)
  test (b.length = head + if k.absent ∧ Attempts o then 64 else 0) .Malformed
  let load := arr 64#usize (fix _ (b.drop head))
  if k.absent then
    let p ← orElse .Order (among k (setOf ((b.drop 4).take (setLength k))) (byteAt b (head - 1)))
    pure (o, ⟨p, load⟩)
  else
    test (¬ Loads o) .Order
    pure (o, ⟨k, load⟩)

/-! ## Claims -/
/-- **Rows.** decode returns on all bytes, and five bytes name one profile. A key is the part of all its holders. -/
def Rows : Prop := Words64 →
  (∀ t n f : Usize, Profile.row t n f ⦃ r => match r with
    | some p => Listed p ∧ p.t = t ∧ p.terms.n = n ∧ p.terms.f = f ∧ [p.chain, p.groups, p.absent, p.few] = [false, false, false, false]
    | none => ∀ x ∈ table n.val f.val, x.1 ≠ t.val ⦄ ∧
    (f.val < 2 ^ 62 → Profile.impl.few t n f ⦃ r => match r with
    | some p => Listed p ∧ p.t = t ∧ p.terms.n = n ∧ p.terms.f = f ∧ [p.chain, p.groups, p.absent, p.few] = [false, false, true, true]
    | none => table n.val f.val = none ∨ t.val ≤ f.val ∨ n.val < t.val ⦄)) ∧
  (∀ p : Profile, Profile.chained p = .ok { p with chain := true } ∧ Profile.on_groups p = .ok { p with groups := true } ∧
    Profile.with_absent p = .ok { p with absent := true } ∧ (p.terms.f.val < 2 ^ 62 → Profile.valid p ⦃ r => (r = true ↔ Listed p) ⦄) ∧
    Profile.encode p ⦃ r => bytes r.val = profileBytes p ⦄) ∧
  (∀ b : Slice U8, Profile.decode b ⦃ r => match r with
    | some p => Listed p ∧ profileBytes p = bytes b.val
    | none => ¬ ∃ p, Listed p ∧ profileBytes p = bytes b.val ⦄) ∧
  (∀ p p', Listed p → Listed p' → profileBytes p = profileBytes p' → p = p') ∧
  ∀ k, Listed k → among k (List.range k.terms.n.val) k.terms.slots.val = some k ∧ ∀ p, Part k p → Valid p.terms

/-- **Parts, ranks, pieces and panels.** -/
def Parts : Prop := Words64 → (∀ k, Listed k → ∀ slots : Usize,
    (∀ m : Slice Usize, Profile.among k m slots ⦃ r => r = among k (nats m.val) slots.val ⦄) ∧
    (1 ≤ slots.val → slots.val ≤ k.terms.slots.val → Profile.on k slots ⦃ r => r = onSlots k slots.val ∧ Part k r ⦄)) ∧
  (∀ d : U64, profile.first_cell d ⦃ r => r.val = firstCell d.val ⦄) ∧
  ∀ p, Seated p → Profile.members p ⦃ r => nats r.val = membersOf p ⦄ ∧
    (∀ j : Usize, Profile.rank p j ⦃ r => r.map (·.val) = rankOf p j.val ⦄) ∧
    (∀ m : Slice Usize, Profile.holds p m ⦃ r => (r = true ↔ ∀ j ∈ nats m.val, j ∈ membersOf p) ⦄) ∧
    Profile.values p ⦃ r => r.val = valuesOf p ⦄ ∧ Profile.turns p ⦃ r => r.val = turnsOf p ⦄ ∧ Profile.bundles p ⦃ r => r.val = bundles p ⦄ ∧
    ∀ a : Usize, a.val < 2 → (∀ k : Usize, k.val < p.terms.n.val →
      Profile.piece p a k ⦃ x y => x.val = cut p a.val k.val ∧ y.val = cut p a.val (k.val + 1) ⦄) ∧
      ∀ first j : Usize, j.val < p.terms.n.val → Profile.sends p a first j ⦃ r => (r = true ↔ j.val ∈ panel p a.val first.val) ⦄

/-- **Sets,** on all lists of numbers and all bytes under the cap. -/
def Sets : Prop := Words64 → (∀ b : Slice U8, b.val.length < 2 ^ 60 → Profile.take_set b ⦃ r => nats r.val = setOf (bytes b.val) ⦄) ∧
  ∀ p, Seated p → Profile.set_bytes p ⦃ r => r.val = setLength p ⦄ ∧
    (∀ m : Slice Usize, Profile.put_set p m ⦃ r => bytes r.val = setBytes p (nats m.val) ⦄) ∧
    (∀ b : Slice U8, b.val.length < 2 ^ 60 → Profile.signers p b ⦃ r => r.map (nats ·.val) = signersOf p (bytes b.val) ⦄) ∧
    ∀ m, Rising p.terms.n.val m → setOf (setBytes p m) = m

/-- **Orders and bodies.** The readers return on all bytes, and what they read is written as the same bytes. -/
def Bodies : Prop := Words64 → (∀ b : Slice U8, Order.decode b ⦃ r => Matches (· = ·) r (orderOf (bytes b.val)) ⦄) ∧
  (∀ o : Order, Order.encode o ⦃ r => bytes r.val = orderBytes o ⦄ ∧ Order.fits o ⦃ r => (r = true ↔ Bounded o) ⦄ ∧
    Order.loads o ⦃ r => (r = true ↔ Loads o) ⦄ ∧ Order.attempts o ⦃ r => (r = true ↔ Attempts o) ⦄ ∧
    ∀ p, Seated p → Order.fold o p ⦃ r => r.val = foldOf p o ⦄ ∧ Order.sets o p ⦃ r => r.val = setsOf p o ⦄) ∧
  ∀ k, Listed k → (∀ b : Slice U8, Seat.read k b ⦃ r => Matches (· = ·) r (seatOf k (bytes b.val)) ⦄) ∧
    (∀ b x, seatOf k b = .ok x → Bounded x.1 ∧ Part k x.2.profile ∧ bodyOf k x.1 x.2 = b) ∧
    ∀ o (s : Seat), Part k s.profile → Seat.body s k o ⦃ r => bytes r.val = bodyOf k o s ⦄

end Refine.FrazilLarge
