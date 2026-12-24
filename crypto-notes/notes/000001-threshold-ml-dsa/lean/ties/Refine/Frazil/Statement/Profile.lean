import Refine.SeedEngine.Statement.Large
import Refine.SeedEngine.Statement.Galois
import MoulinTables.Statement.Two.Numbers
import Rust.Frazil.Funs.Profile
import Rust.Frazil.Funs.Items
import Rust.Frazil.Funs.Sealed
/-! # Profiles, arcs and the body of a request

Sections 2, 4, 5 and 10 to 12 of specs/frazil.md, section 2 of specs/moulin-on-coverings.md and section 1 of specs/frazil-robust.md. The specification reads the fields of a profile as numbers. A set of holders is a
number with one bit for each member. -/
noncomputable section
namespace Refine.Frazil
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile Form Seeds)
open frazil.items (Order)
open seed_engine (Abort)
open Common (Bytes)
open Refine.SeedEngine.Large (P)
-- Modulo P these names mean those of the larger prime of the engine.
export Refine.SeedEngine.Large (Fp Six IsP IsSix RedP RedSix resP elSix elsSix inSix pointP pBytes unpackP sixBytes sixCoeffs sixFrom)

/-! ## Rows -/
/-- The tables of specs/frazil.md and specs/moulin-on-coverings.md, by T, N and the degree f: κ, and for three and for two rounds T₁, T₂, r_w and the level. -/
def table : ℕ → ℕ → ℕ → Option (ℕ × List ℕ × List ℕ)
  | 3, 3, 1 => some (1, [2, 3, 11, 392717419247], [2, 3, 11, 362484245176])
  | 3, 4, 1 => some (2, [2, 3, 11, 392718184876], [2, 3, 11, 362487260375])
  | 5, 5, 2 => some (1, [3, 5, 12, 392721505934], [3, 5, 12, 362500339346])
  | 5, 7, 2 => some (3, [3, 5, 11, 392725564251], [3, 5, 11, 362516321788])
  | 7, 10, 3 => some (4, [5, 7, 11, 392743771059], [5, 7, 12, 362588023734])
  | 9, 9, 4 => some (1, [6, 9, 12, 392744544038], [7, 9, 12, 362591067874])
  | 9, 13, 4 => some (5, [6, 9, 12, 392788874764], [7, 9, 12, 362765650803])
  | 13, 13, 6 => some (1, [9, 13, 12, 392830835710], [10, 13, 12, 362930900984])
  | 13, 19, 6 => some (7, [9, 13, 12, 393183131647], [9, 13, 12, 197999901908])
  | 17, 17, 8 => some (1, [12, 17, 13, 393157982937], [13, 17, 13, 364219265803])
  | 17, 25, 8 => some (9, [12, 17, 12, 395684158919], [12, 17, 12, 201248897262])
  | 5, 6, 2 => some (2, [3, 5, 11, 392723536683], [3, 5, 11, 362508336831])
  | 17, 19, 8 => some (3, [12, 17, 12, 393498027456], [12, 18, 12, 197492799590])
  | 17, 21, 8 => some (5, [12, 17, 12, 394001436783], [12, 19, 12, 198357741062])
  | 17, 23, 8 => some (7, [12, 17, 12, 394713296251], [12, 17, 12, 199580824875])
  | 7, 9, 3 => some (3, [4, 6, 11, 392722368356], [4, 6, 12, 362503735734])
  | 21, 25, 10 => some (5, [12, 17, 12, 393280133178], [12, 19, 13, 197118418959])
  | 5, 9, 3 => some (3, [6, 7, 11, 392721505934], [6, 7, 12, 362500339346])
  | 17, 25, 10 => some (5, [15, 17, 12, 393158092882], [16, 17, 13, 197901294963])
  | _, _, _ => none
/-- The same for the robust form, which has three rounds alone. -/
def firmTable : ℕ → ℕ → ℕ → Option (ℕ × List ℕ × List ℕ)
  | 3, 4, 1 => some (2, [2, 3, 11, 392718184876], [])
  | 5, 7, 2 => some (3, [3, 5, 12, 392725564251], [])
  | 7, 10, 3 => some (4, [5, 7, 12, 392743771059], [])
  | 9, 13, 4 => some (5, [6, 9, 12, 392788874764], [])
  | 11, 16, 5 => some (6, [7, 11, 12, 392901316350], [])
  | 13, 19, 6 => some (7, [9, 13, 12, 393183131647], [])
  | 15, 22, 7 => some (8, [10, 15, 12, 393892486559], [])
  | 17, 25, 8 => some (9, [12, 17, 12, 395684158919], [])
  | _, _, _ => none
/-- The sets with seeds, and the bound on cheaters. -/
def seedsOf : ℕ → ℕ → ℕ → Seeds × ℕ
  | 7, 9, 3 => (.Covering, 2)
  | 21, 25, 10 => (.Covering, 8)
  | 5, 9, 3 => (.Signers, 2)
  | 17, 25, 10 => (.Signers, 8)
  | _, _, f => (.All, f)
def Three (p : Profile) : Prop := p.form = .Three
def everyone (p : Profile) : ℕ := 2 ^ p.n.val - 1
def Folds (p : Profile) : Prop := p.n.val ≤ 3 * p.f.val
/-- The check folds on slots. -/
def Spreads (p : Profile) : Prop := Folds p ∧ 1 < p.slots.val
/-- A second family serves fixed signers, and S is a set of T holders for it. -/
def Fixed (p : Profile) : Prop := p.seeds = .Signers
def Serving (p : Profile) (S : ℕ) : Prop := Fixed p ∧ S < 2 ^ p.n.val ∧ (members S).card = p.t.val
/-- The key is sealed, its batches name their signers, the set that the profile names (or 0), and sets of T holders. -/
def Guarded (p : Profile) : Prop := p.guards ≠ .None
def Naming (p : Profile) : Prop := ∃ S, p.guards = .Signers S
def namedSet (p : Profile) : ℕ := match p.guards with | .Signers S => S.val | _ => 0
def Quorum (p : Profile) (S : ℕ) : Prop := S < 2 ^ p.n.val ∧ (members S).card = p.t.val
/-- The profile names lever i: 0 for (D), 1 for (H), 2 for (A), 3 for (Y) and 4 for (I). half is the h of section 12. -/
def Pulls (p : Profile) (i : ℕ) : Prop := p.levers.val.testBit i
def half (p : Profile) : ℕ := if Pulls p 1 then 1 else 0
/-- (D) or (A) changes how a nonce is drawn. -/
def Redraws (p : Profile) : Prop := Pulls p 0 ∨ Pulls p 2
/-- Neither the robust form, nor the sealed form, nor a lever. -/
def Bare (p : Profile) : Prop := p.firm = false ∧ p.guards = .None ∧ p.levers.val = 0
/-- The profiles that valid accepts: a row, with no signers or with signers that it serves. Late approval takes all seeds, guards and
levers take a row that also does not fold on slots, and the robust form takes no option. -/
structure Tabled (p : Profile) : Prop where
  row : ∃ x ∈ (if p.firm then firmTable else table) p.t.val p.n.val p.f.val, p.slots.val = x.1 ∧
    nats p.panels.val ++ [p.digits.val, p.level.val] = if Three p then x.2.1 else x.2.2
  kind : (p.row, p.last.val) = if Three p then (.Three, 0) else if 17 < p.n.val then
    (.Two, if (p.t.val, p.n.val) ∈ [(17, 19), (17, 21), (21, 25)] then 151 else 101) else (.Small, 151)
  seeds : (p.seeds, p.cheaters.val) = seedsOf p.t.val p.n.val p.f.val
  signers : p.signers.val = 0 ∨ Serving p p.signers.val
  approval : p.late = true → p.seeds = .All
  firm : p.firm = true → p.late = false ∧ p.guards = .None ∧ p.levers.val = 0
  guards : Guarded p → p.seeds = .All ∧ ¬ Spreads p ∧ (Naming p → p.t.val < p.n.val ∧ (namedSet p = 0 ∨ Quorum p (namedSet p)))
  levers : p.levers.val ≠ 0 → p.seeds = .All ∧ ¬ Spreads p ∧ p.late = false ∧ ¬ Guarded p ∧ p.levers.val < 32 ∧
    (Pulls p 1 → Pulls p 0) ∧ (Pulls p 2 → p.f.val = 1)
/-- A row as a party holds it: with its signers, if they are fixed. -/
structure Served (p : Profile) : Prop extends Tabled p where
  served : Fixed p → Serving p p.signers.val
/-- The rows on which any T holders sign. -/
structure Loose (p : Profile) : Prop extends Tabled p where
  loose : ¬ Fixed p
/-- The eleven rows of specs/frazil.md in the bare form: all sets have seeds, and the check does not fold on slots. -/
structure Listed (p : Profile) : Prop extends Loose p where
  all : p.seeds = .All
  flat : ¬ Spreads p
  bare : Bare p
/-- The five bytes of a profile. -/
def guardByte (p : Profile) : ℕ := match p.guards with | .None => 0 | .All => 32 | .Signers _ => 96
def profileBytes (p : Profile) : Bytes := le 1 (if p.firm then 4 else (if Three p then 3 else 2) + 16 * p.late.toNat + guardByte p) ++
  le 1 p.t.val ++ le 1 p.n.val ++ le 1 p.f.val ++ le 1 (1 + 8 * p.levers.val)
/-- A set-up has the holders, the degree and the slots of the profile. -/
def Serves (t : seed_engine.keys.Terms) (p : Profile) : Prop := t.n = p.n ∧ t.f = p.f ∧ t.slots = p.slots

/-! ## Numbers of a row -/
/-- The row of Table 1 in the model. -/
def rowOf (p : Profile) : MoulinTables.Row := match p.row with | .Three => .three | .Two => .two | .Small => .twoSmall
/-- The count n₀ of the sets whose pieces have scaled forms, and the known seeds m of the model: all of them but one. -/
def setCount (p : Profile) : ℕ := match p.seeds with
  | .All => p.n.val.choose p.f.val
  | .Covering => if p.n.val = 9 then 12 else 39468
  | .Signers => if p.n.val = 9 then 10 else 24322
def known (p : Profile) : ℕ := setCount p - 1
/-- The degree of all that a signer reads after the message. -/
def late (p : Profile) : ℕ := if Fixed p then p.cheaters.val else p.f.val
/-- The degree of E, and the number of the point of slot s. -/
def deg (p : Profile) : ℕ := degree (p.n.val + p.slots.val - 1)
def slotAt (p : Profile) (s : ℕ) : ℕ := if s = 0 then 0 else p.n.val + s
def slotK (p : Profile) (s : ℕ) : K := inE (deg p) (slotAt p s)
/-- The places, the bits n_a + h of the ring, the scale k and the size of the panels of part a, which is 0 or 1. -/
def places (a : ℕ) : ℕ := if a = 0 then 1280 else 1536
def ringBits (p : Profile) (a : ℕ) : ℕ := (rowOf p).n - a + half p
def scaleOf (p : Profile) (a : ℕ) : ℕ := if a = 0 then (rowOf p).k₁ else (rowOf p).k₂
def panelSize (p : Profile) (a : ℕ) : ℕ := (nats p.panels.val)[a]!
/-- The bits n* of the ring form of the key. -/
def heldBits (p : Profile) : ℕ := if Folds p then 22 else ringBits p 0
/-- The cells G, the primes, M₀ and m₀. -/
def cells (p : Profile) : ℕ := (rowOf p).cells
def primes (p : Profile) : List ℕ := if setCount p < 2 ^ 15 then [31, 37, 41, 43, 47] else [41, 43, 47, 53, 59]
def M₀ (p : Profile) : ℕ := (primes p).prod
def m₀ (p : Profile) : ℕ := if Three p then P else M₀ p
/-- The lanes T - f, the vectors of s₁ that a share keeps, and the bundles of a response. -/
def lanes (p : Profile) : ℕ := p.t.val - late p
def storedLanes (p : Profile) : ℕ := if Fixed p then 1 else lanes p
def bundles (p : Profile) : ℕ := (1280 + lanes p - 1) / lanes p
/-- The senders of a place that reads a value of the second family, or of the only one. -/
def secondSenders (p : Profile) : ℕ := 1 + if Fixed p then min (p.n.val - 1 - p.f.val) (2 * p.f.val) else p.f.val
/-- ⌈a / b⌉. -/
def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b
/-- The index j₀ of the verdict bit for the number D. -/
def firstCell (p : Profile) (D : ℕ) : ℕ := ceilDiv (cells p * (2 ^ 40 * D + p.level.val * P)) (2 ^ 40 * P) % cells p

/-! ## Arcs -/
/-- The members of a set, rising. -/
def rising (U : ℕ) : List ℕ := (List.range 32).filter U.testBit
/-- The arc of c holders from a on. -/
def arc (p : Profile) (a c : ℕ) : ℕ := ∑ j ∈ Finset.range p.n.val with ∃ i < c, (a + i) % p.n.val = j, 2 ^ j
/-- The arc of c members of U from rank a on, in their circle. -/
def arcIn (U a c : ℕ) : ℕ := ∑ j ∈ (Finset.range c).image fun i => (rising U)[(a + i) % (rising U).length]!, 2 ^ j
/-- The first place of piece k among N pieces of n places. -/
def cut (p : Profile) (n k : ℕ) : ℕ := n * k / p.n.val
/-- The helpers h in a panel of part a, and with fixed signers the panel, the garblers and the panel for rows. -/
def helpers (p : Profile) (a : ℕ) : ℕ := min (panelSize p a - p.cheaters.val - 1) (p.n.val - p.t.val)
def signedPanel (p : Profile) (a attempt k : ℕ) : ℕ := arcIn p.signers.val (attempt + k) (panelSize p a - helpers p a) |||
  arcIn (everyone p - p.signers.val) (attempt + k) (helpers p a)
def signedGarblers (p : Profile) (τ attempt : ℕ) : ℕ := arcIn p.signers.val (τ + attempt * (late p + 1)) (late p + 1)
def signedRows (p : Profile) (τ attempt : ℕ) : ℕ := arcIn p.signers.val (τ + attempt * (late p + 1)) (2 * late p + 1)
/-- The same on each row, with its signers named if they are fixed. -/
def panel (p : Profile) (a attempt k : ℕ) : ℕ := if Fixed p then signedPanel p a attempt k else arc p (attempt + k) (panelSize p a)
def garblers (p : Profile) (τ attempt : ℕ) : ℕ :=
  if Fixed p then signedGarblers p τ attempt else arc p (τ + attempt * (p.f.val + 1)) (p.f.val + 1)
def rowPanel (p : Profile) (τ attempt : ℕ) : ℕ :=
  if Fixed p then signedRows p τ attempt else arc p (τ + attempt * (p.f.val + 1)) (2 * p.f.val + 1)

/-! ## The body of a request -/
def orderBytes (o : Order) : Bytes :=
  le 2 o.attempts.val ++ le 2 o.kits.val ++ le 2 o.coins.val ++ le 1 o.short.toNat ++ le 1 o.turn.val
/-- The profile admits the batch. -/
def Admits (p : Profile) (o : Order) : Prop := o.attempts.val ≤ 128 ∧ o.kits.val ≤ 512 ∧ o.coins.val ≤ 128 ∧
  0 < o.attempts.val + o.kits.val ∧
  if Three p then (if Spreads p then o.turn.val < p.n.val else o.turn.val = 0) else o.kits.val = 0 ∧ o.turn.val < p.n.val
/-- The batch that the bytes name. -/
def orderOf (p : Profile) (b : Bytes) : Except Abort Order :=
  if b.length ≠ 8 ∨ 1 < (b.getD 6 0).val then .error .Malformed
  else if h : ∃ o, Admits p o ∧ orderBytes o = b then .ok h.choose else .error .Order
/-- Under named signers the body ends with their set. The profile for the batch then names them. -/
def asked (p : Profile) (b : Bytes) : Except Abort (Profile × Bytes) :=
  let S := number (b.drop 8)
  if ¬ Naming p then .ok (p, b) else if b.length ≠ 12 then .error .Malformed
  else if Quorum p S then .ok ({ p with guards := .Signers ⟨.ofNat _ S⟩ }, b.take 8) else .error .Order
def bodyOf (p : Profile) (b : Bytes) : Except Abort Bytes :=
  if ¬ Naming p then .ok b else if namedSet p = 0 then .error .Order else .ok (b ++ le 4 (namedSet p))
/-- All holders stand in for the panel U of a sealed key, and the guards of a batch for its narrow panel. -/
def widened (p : Profile) (U : ℕ) : ℕ := if Guarded p then everyone p else U
def guardsOf (p : Profile) (U : ℕ) : ℕ := if Naming p then namedSet p else widened p U
/-- The kits that a batch makes, and the items of slot s among count. -/
def madeKits (p : Profile) (o : Order) : ℕ := if Three p then o.kits.val else o.attempts.val
def inSlot (p : Profile) (count s : ℕ) : ℕ := (count + p.slots.val - 1 - s) / p.slots.val

/-! ## Claims -/
/-- **Rows.** row, robust, valid and decode return on all inputs. The five bytes fix a row and its options, with no signers. -/
def Rows : Prop := Words64 →
  (∀ p, Profile.valid p ⦃ r => (r = true ↔ Tabled p) ⦄) ∧
  (∀ form t n f, Profile.impl.row form t n f ⦃ r => ∀ p, r = some p ↔
    Tabled p ∧ p.signers.val = 0 ∧ p.form = form ∧ p.t = t ∧ p.n = n ∧ p.f = f ∧ p.late = false ∧ Bare p ⦄) ∧
  (∀ f, Profile.robust f ⦃ r => ∀ p, r = some p ↔ Tabled p ∧ p.firm = true ∧ p.f = f ⦄) ∧
  (∀ b : Slice U8, Profile.decode b ⦃ r => ∀ p, r = some p ↔ Tabled p ∧ p.signers.val = 0 ∧ namedSet p = 0 ∧ profileBytes p = bytes b.val ⦄) ∧
  (∀ p, Tabled p → Profile.encode p ⦃ r => bytes r.val = profileBytes p ⦄) ∧
  (∀ p late, Profile.with_late_approval p late = .ok { p with late }) ∧
  ∀ p p', Listed p → Listed p' → profileBytes p = profileBytes p' → p = p'

/-- **Guards and levers.** The calls that set or read them return on all profiles, and on Tabled profiles those on bodies and panels return on all bytes (body on fewer than 2^32 bytes). -/
def Options : Prop := Words64 → ∀ p : Profile,
  (∀ x, sealed.Profile.with_guards p x = .ok { p with guards := x }) ∧ (∀ x, levers.Profile.with_levers p x = .ok { p with levers := x }) ∧
  levers.Profile.with_all_levers p ⦃ r => r = { p with levers := r.levers } ∧ r.levers.val = if p.f.val = 1 then 31 else 27 ⦄ ∧
  (∀ x, levers.Profile.pulls p x ⦃ r => (r = true ↔ ∃ i, x.val.testBit i ∧ Pulls p i) ⦄) ∧
  sealed.Profile.sealed p ⦃ r => (r = true ↔ Guarded p) ⦄ ∧ sealed.Profile.named p ⦃ r => r.val = namedSet p ⦄ ∧
  (Tabled p → (∀ b : Slice U8, sealed.asked p b ⦃ r =>
      Matches (fun x y => x.1 = y.1 ∧ Tabled x.1 ∧ bytes x.2.val = y.2) r (asked p (bytes b.val)) ⦄) ∧
    (∀ b : alloc.vec.Vec U8, b.val.length < 2 ^ 32 → sealed.body p b ⦃ r => Matches (bytes ·.val = ·) r (bodyOf p (bytes b.val)) ⦄) ∧
    ∀ U w, sealed.widened p U w ⦃ r => r.val = widened p U.val ⦄ ∧ sealed.guards p U w ⦃ r => r.val = guardsOf p U.val ⦄)

/-- **The numbers of a row.** -/
def Numbers : Prop := Words64 → ∀ p, Tabled p →
  (∀ t, Profile.fits p t ⦃ r => (r = true ↔ Serves t p) ⦄) ∧ Profile.all p ⦃ r => r.val = everyone p ⦄ ∧
  Profile.folds p ⦃ r => (r = true ↔ Folds p) ⦄ ∧ Profile.small p ⦃ e => IsSmall e (deg p) ⦄ ∧
  (∀ s : Usize, s.val < p.slots.val → Profile.slot p s ⦃ r => r.val = slotAt p s.val ∧ IsE (deg p) r (slotK p s.val) ⦄) ∧
  (∀ a : Usize, a.val < 2 → Profile.ring p a ⦃ r => r.val = ringBits p a.val ⦄ ∧ Profile.scale p a ⦃ r => r.val = scaleOf p a.val ⦄) ∧
  Profile.held p ⦃ r => r.val = heldBits p ⦄ ∧ Profile.factor p ⦃ r => r.val = (rowOf p).gain ⦄ ∧
  Profile.cell_bits p ⦃ r => 2 ^ r.val = cells p ⦄ ∧ Profile.cells p ⦃ r => r.val = cells p ⦄ ∧
  Profile.ahead p ⦃ r => r.val = (rowOf p).k₀ ⦄ ∧ Profile.primes p ⦃ r => nats r.val = primes p ⦄ ∧
  Profile.modulus p ⦃ r => r.val = m₀ p ⦄ ∧ Profile.lanes p ⦃ r => r.val = lanes p ⦄ ∧ Profile.bundles p ⦃ r => r.val = bundles p ⦄ ∧
  (∀ d : U64, d.val < P → Profile.first_cell p d ⦃ r => r.val = firstCell p d.val ⦄) ∧
  Profile.fixed p ⦃ r => (r = true ↔ Fixed p) ⦄ ∧ (∀ S, Profile.serves p S ⦃ r => (r = true ↔ Serving p S.val) ⦄) ∧
  Profile.spreads p ⦃ r => (r = true ↔ Spreads p) ⦄ ∧ Profile.sets p ⦃ r => r.val = setCount p ⦄ ∧ Profile.impl.late p ⦃ r => r.val = late p ⦄ ∧
  Profile.stored_lanes p ⦃ r => r.val = storedLanes p ⦄ ∧ Profile.second_senders p ⦃ r => r.val = secondSenders p ⦄ ∧
  ∀ j : Usize, j.val < 32 → Profile.signs p j ⦃ r => (r = true ↔ (Fixed p → p.signers.val.testBit j.val)) ⦄

/-- **Arcs,** for numbers under 2^32, on the rows on which any T holders sign. An arc of at most N holders has as many members. -/
def Arcs : Prop := Words64 → ∀ p, Loose p → ∀ a b c : Usize, a.val < 2 ^ 32 → b.val < 2 ^ 32 → c.val < 2 ^ 32 →
  Profile.arc p a b ⦃ r => r.val = arc p a.val b.val ⦄ ∧
  (arc p a.val b.val < 2 ^ p.n.val ∧ (b.val ≤ p.n.val → (rising (arc p a.val b.val)).length = b.val)) ∧
  Profile.garblers p a b ⦃ r => r.val = garblers p a.val b.val ⦄ ∧ Profile.row_panel p a b ⦃ r => r.val = rowPanel p a.val b.val ⦄ ∧
  (a.val < 2 → Profile.panel p a b c ⦃ r => r.val = panel p a.val b.val c.val ⦄ ∧
    Profile.piece p a b ⦃ x y => x.val = cut p (places a.val) b.val ∧ y.val = cut p (places a.val) (b.val + 1) ⦄)

/-- **The body of a request.** decode returns on all bytes. -/
def Orders : Prop := Words64 → ∀ p, Tabled p →
  (∀ b : Slice U8, Order.decode p b ⦃ r => Matches (· = ·) r (orderOf p (bytes b.val)) ⦄) ∧
  (∀ o o', Admits p o → Admits p o' → orderBytes o = orderBytes o' → o = o') ∧
  (∀ o : Order, Order.encode o ⦃ r => bytes r.val = orderBytes o ⦄ ∧ Order.fits o p ⦃ r => (r = true ↔ Admits p o) ⦄ ∧
    Order.made_kits o p ⦃ r => r.val = madeKits p o ⦄) ∧
  ∀ count s : Usize, count.val < 2 ^ 32 → s.val < p.slots.val → items.in_slot count p.slots s ⦃ r => r.val = inSlot p count.val s.val ⦄

/-- **These are the numbers of the model,** off the robust form. The level is 2^40 times its lead, so that j₀ is its index in three rounds, and the primes
are those of two rounds. -/
def Levels : Prop := ∀ p, Tabled p → p.firm = false → P = MoulinTables.prime ∧
  if Three p then (p.level.val : ℝ) = 2 ^ 40 * MoulinTables.lead (known p) ∧
    ∀ D : MoulinTables.Fp, (firstCell p D.val : ℤ) = MoulinTables.index (known p) D % 128
  else (p.level.val : ℝ) = 2 ^ 40 * MoulinTables.Two.lead (rowOf p) (known p) ∧
    primes p = List.ofFn (MoulinTables.Two.primes (known p)) ∧ MoulinTables.Two.Fits (rowOf p) (known p) p.last.val

end Refine.Frazil
