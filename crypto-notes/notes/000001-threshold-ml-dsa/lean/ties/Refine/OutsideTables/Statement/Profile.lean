import Refine.Frazil.Statement.Profile
import Rust.OutsideTables.Funs.Order
/-! # Profiles, arcs and the body of a request

Sections 1 and 4 of specs/outside-tables.md. The base is the profile of Frazil among the helpers. A list of helpers is an arc, and a set
of holders is a number with one bit for each member. -/
noncomputable section
namespace Refine.OutsideTables
open Aeneas Aeneas.Std Aeneas.Std.WP Rust outside_tables Refine.SeedEngine Classical
open outside_tables.profile (Profile)
open outside_tables.order (Order)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Frazil (Listed Serves Three ceilDiv)

/-! ## Rows -/
/-- T₁, T₂ and r_w, by M and h. -/
def table : ℕ → ℕ → Option (List ℕ)
  | 3, 1 | 4, 1 => some [2, 3, 11]
  | 5, 2 => some [3, 5, 12]
  | 7, 2 => some [3, 4, 11]
  | 10, 3 => some [5, 6, 11]
  | 13, 4 => some [6, 9, 11]
  | 13, 6 | 19, 6 => some [9, 13, 12]
  | 17, 8 => some [12, 17, 13]
  | 25, 8 => some [11, 17, 12]
  | _, _ => none
/-- The profiles that a party accepts. The base has three rounds, 2h + 1 of M holders and no late approval. -/
structure Row (p : Profile) : Prop where
  sizes : table p.m.val p.h.val = some (nats p.makers.val ++ [p.digits.val])
  holders : 2 ≤ p.t.val ∧ p.t.val ≤ p.n.val ∧ p.n.val ≤ 64
  base : Listed p.inner ∧ Three p.inner ∧ p.inner.late = false ∧ nats [p.inner.t, p.inner.n, p.inner.f] = [2 * p.h.val + 1, p.m.val, p.h.val]
def profileBytes (p : Profile) : Bytes := le 1 p.m.val ++ le 1 p.h.val ++ le 1 p.n.val ++ le 1 p.t.val ++ le 1 1

/-! ## Numbers and arcs -/
/-- The numbers of residues modulo P and of elements of K in a vector. -/
abbrev Lens := ℕ × ℕ
def IsLens (a : Array Usize 2#usize) (l : Lens) : Prop := nats a.val = [l.1, l.2]
section
variable (p : Profile)
def parties : ℕ := p.m.val + p.n.val
/-- κ, the keepers n, the rows of û, and T₁ (part 0) or T₂ (part 1). -/
def slots : ℕ := p.m.val - 2 * p.h.val
def keepers : ℕ := p.h.val + 1
def rows : ℕ := ceilDiv 256 (slots p)
def makers (part : ℕ) : ℕ := (nats p.makers.val)[part]!
/-- The wires and the products of a kit. -/
def wireLens : Lens := (5 + 8 * keepers p, 1 + 2 * keepers p)
def productLens : Lens := (4 + 6 * keepers p, 2 * keepers p + 128)
/-- The arc of c helpers from x on. -/
def arc (x c : ℕ) : List ℕ := (List.range c).map fun i => (x + i) % p.m.val
def everyone : List ℕ := List.range p.m.val
/-- R₁ or R₂, the keepers and the senders, for the turn τ and the index y. -/
def makersOf (part τ y : ℕ) : List ℕ := arc p (τ + y) (makers p part)
def keepersOf (τ y : ℕ) : List ℕ := arc p (τ + y) (keepers p)
def sendersOf (τ y : ℕ) : List ℕ := arc p (τ + y + keepers p) (p.m.val - p.h.val)
/-- The senders of the enrolment of S. -/
def enrollers (S : ℕ) : List ℕ := arc p (S % p.m.val) (2 * p.h.val + 1)
/-- The numbers among all parties of the holders in S. -/
def numbers (S : ℕ) : List ℕ := ((List.range p.n.val).filter S.testBit).map (p.m.val + ·)
def Admitted (S : ℕ) : Prop := S < 2 ^ p.n.val ∧ (numbers p S).length = p.t.val
end
/-- The set of a list of helpers. -/
def setOf (l : List ℕ) : ℕ := ∑ a ∈ l.toFinset, 2 ^ a

/-! ## The body of a request -/
/-- The attempts (kind 0), kits (1) or coins (2). -/
def count (o : Order) (kind : ℕ) : ℕ := (nats o.counts.val)[kind]!
/-- The 16 bytes before the salts. -/
def orderBytes (o : Order) : Bytes :=
  le 2 (count o 0) ++ le 2 (count o 1) ++ le 2 (count o 2) ++ le 1 o.short.toNat ++ le 1 o.turn.val ++ le 8 o.signers.val
/-- The order of the program of the base, whose turn is 0. -/
def inner (o : Order) : frazil.items.Order := ⟨o.counts.val[0]!, o.counts.val[1]!, o.counts.val[2]!, o.short, 0#usize⟩
/-- The profile admits the batch. -/
def Fits (p : Profile) (o : Order) : Prop := count o 0 ≤ 128 ∧ count o 1 ≤ 512 ∧ count o 2 ≤ 128 ∧ 0 < count o 0 + count o 1 ∧
  slots p ∣ count o 1 ∧ o.turn.val < p.m.val ∧ Admitted p o.signers.val
/-- The batch that a body names. -/
def orderOf (p : Profile) (b : Bytes) : Except Abort Order :=
  if b.length ≠ 16 + 64 * p.t.val ∨ 1 < (b.getD 6 0).val then .error .Malformed
  else if h : ∃ o, Fits p o ∧ orderBytes o = b.take 16 then .ok h.choose else .error .Order

/-! ## Claims -/
/-- **Rows.** row, valid, encode, fits and decode return on all inputs, and the five bytes fix a row. A set-up fits if its count of holders,
its degree and its slots are those of the base. The translated build has two forms of streams, AES and Keccak, and fits takes both. -/
def Rows : Prop := Words64 →
  (∀ p, Profile.valid p ⦃ r => (r = true ↔ Row p) ⦄ ∧ Profile.encode p ⦃ r => bytes r.val = profileBytes p ⦄ ∧
    ∀ t, Profile.fits p t ⦃ r => (r = true ↔ Serves t p.inner) ⦄) ∧
  (∀ m h n t, Profile.row m h n t ⦃ r => ∀ p, r = some p ↔ Row p ∧ p.m = m ∧ p.h = h ∧ p.n = n ∧ p.t = t ⦄) ∧
  ∀ b : Slice U8, Profile.decode b ⦃ r => ∀ p, r = some p ↔ Row p ∧ profileBytes p = bytes b.val ⦄

/-- **Numbers and arcs,** for turns and indexes under 2^32. The members of these arcs are distinct helpers, and the keepers lie in R₁. -/
def Numbers : Prop := Words64 → ∀ p, Row p →
  Profile.parties p ⦃ r => r.val = parties p ⦄ ∧ Profile.slots p ⦃ r => r.val = slots p ⦄ ∧ Profile.keepers p ⦃ r => r.val = keepers p ⦄ ∧
  Profile.rows p ⦃ r => r.val = rows p ⦄ ∧ Profile.wires p ⦃ (IsLens · (wireLens p)) ⦄ ∧ Profile.products p ⦃ (IsLens · (productLens p)) ⦄ ∧
  (∀ a b : Usize, a.val < 2 ^ 32 → b.val < 2 ^ 32 → Profile.arc p a b ⦃ r => nats r.val = arc p a.val b.val ⦄ ∧
    Profile.makers_of p a b ⦃ r => nats r.val = makersOf p 1 a.val b.val ⦄ ∧ Profile.keepers_of p a b ⦃ r => nats r.val = keepersOf p a.val b.val ⦄ ∧
    Profile.senders p a b ⦃ r => nats r.val = sendersOf p a.val b.val ⦄) ∧
  (∀ S : U64, Profile.enrollers p S ⦃ r => nats r.val = enrollers p S.val ⦄ ∧ Profile.admits p S ⦃ r => (r = true ↔ Admitted p S.val) ⦄ ∧
    Profile.numbers p S ⦃ r => nats r.val = numbers p S.val ⦄) ∧
  (∀ l : Slice Usize, (∀ a ∈ nats l.val, a < 32) → profile.set l ⦃ r => r.val = setOf (nats l.val) ⦄) ∧
  (∀ x c, c ≤ p.m.val → (arc p x c).Nodup ∧ ∀ a ∈ arc p x c, a < p.m.val) ∧ arc p 0 p.m.val = everyone p ∧
  keepers p ≤ makers p 0 ∧ makers p 0 ≤ makers p 1 ∧ makers p 1 ≤ p.m.val ∧ p.inner.slots.val = slots p ∧ 0 < slots p

/-- **The body of a request.** decode returns on all bytes. The base admits the order of the program. -/
def Orders : Prop := Words64 → ∀ p, Row p →
  (∀ b : Slice U8, Order.decode p b ⦃ r => Matches (· = ·) r (orderOf p (bytes b.val)) ⦄) ∧
  (∀ o o', Fits p o → Fits p o' → orderBytes o = orderBytes o' → o = o') ∧
  ∀ o : Order, Order.inner o = .ok (inner o) ∧ Order.fits o p ⦃ r => (r = true ↔ Fits p o) ⦄ ∧
    (Fits p o → Frazil.Admits p.inner (inner o)) ∧
    ∀ salts : Slice U8, salts.val.length < 2 ^ 60 → Order.encode o salts ⦃ r => bytes r.val = orderBytes o ++ bytes salts.val ⦄

end Refine.OutsideTables
