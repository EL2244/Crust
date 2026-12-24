import Refine.SeedEngineFirm.Statement.Claims
import Refine.SeedEngineFirm.Statement.Crew
import Refine.SeedEngineFirm.Statement.Fit
import Refine.SeedEngineFirm.Statement.Pads
/-! # The dispute on a key

Spots and signed entries in section 2 of specs/exact-robust.md, with units of 16 bits for values modulo 2^n. -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical Finset
open seed_engine.firm.spot (Spot Signed)
open Common (Bytes)

/-! ## Signed entries -/
/-- A holder's number, its values and its signature. -/
structure Entry where
  by' : ℕ
  values : Bytes
  sig : Bytes
deriving Inhabited
def entryIn (s : Signed) : Entry := ⟨s.«by».val, bytes s.values.val, bytes s.signature.val⟩
def Entry.bytes (e : Entry) : Bytes := le 1 e.by' ++ e.values ++ e.sig
/-- The entries with values of len bytes that fill these bytes. -/
def entriesOf (len : ℕ) (b : Bytes) : Option (List Entry) :=
  let each := 1 + len + 4627
  if each ∣ b.length then some ((List.range (b.length / each)).map fun i =>
    ⟨(b.getD (each * i) 0).val, (b.drop (each * i + 1)).take len, (b.drop (each * i + 1 + len)).take 4627⟩) else none
/-- Entries under the cap on lengths. -/
def Brief (l : List Signed) : Prop := (l.map fun s => 1 + s.values.val.length + s.signature.val.length).sum < 2 ^ 58
/-- The set of the signers of some entries. -/
def signerSet (l : List Entry) : ℕ := l.foldl (fun U e => U ||| 2 ^ e.by') 0

/-! ## Spots -/
/-- The values number first + i step, for i under count, of the stream of k_B in a round of a batch. -/
structure Site where
  (rid view : Bytes)
  kind : firm.pads.Class
  (set round first count step : ℕ)
def siteIn (s : Spot) : Site := ⟨bytes s.rid.val, bytes s.view.val, s.«class», s.set.val, s.round.val, s.first.val, s.count.val, s.step.val⟩
def spotBytes (s : Site) : Bytes :=
  s.rid ++ le 4 s.set ++ le 1 (classNo s.kind) ++ le 2 s.round ++ s.view ++ le 4 s.first ++ le 4 s.count ++ le 4 s.step
def spotDigest (setup : Bytes) (s : Site) : Bytes := digest "seed-engine/firm-spot" (setup ++ spotBytes s)
/-- The bits of a value, and the bytes of all values. -/
def valueBits (s : Site) : ℕ := [1, 23, 10, 16][classNo s.kind]!
def valueBytes (s : Site) : ℕ := (s.count * valueBits s + 7) / 8
/-- The bounds on class, count and offsets. -/
def Bounded (s : Site) : Prop :=
  let end' := if s.kind = .Bits then 2 ^ 26 else 2 ^ 22
  s.kind ≠ .Large ∧ 1 ≤ s.count ∧ s.count ≤ (if s.kind = .Wide then 512 else 256) ∧ s.step ≤ end' ∧ s.first + (s.count - 1) * s.step < end'
/-- The spot with these bytes, if B has 2 to f + 2 holders and the bounds hold. -/
def spotOf (t : keys.Terms) (b : Bytes) : Option Site :=
  let n (a w : ℕ) := number ((b.drop a).take w)
  let s : Site := ⟨b.take 64, (b.drop 71).take 64, [.Bits, .Long, .Short, .Wide].getD (n 68 1) .Large, n 64 4, n 69 2, n 135 4, n 139 4, n 143 4⟩
  if b.length = 147 ∧ Bounded s ∧ 2 ≤ (members s.set).card ∧ (members s.set).card ≤ t.f.val + 2 ∧ s.set < 2 ^ t.n.val then some s else none
/-- The values that a key gives. Bits count singly. -/
def spotValue (setup key : Bytes) (s : Site) : Bytes :=
  let x := padValue key (padInput setup s.round s.view s.kind s.set) s.kind
  pack (valueBits s) ((List.range s.count).map fun i => let a := s.first + i * s.step
    if s.kind = .Bits then ((x (a / 8)).testBit (a % 8)).toNat else x a)
/-- A member of B has signed these values. -/
def Claimed (b : Board) (setup : Bytes) (s : Site) (e : Entry) : Prop :=
  e.by' ∈ members s.set ∧ e.values.length = valueBytes s ∧ Signs b .Claim e.by' (spotDigest setup s) e.values e.sig
def requestOf (s : Site) (a b : Entry) : Bytes := spotBytes s ++ a.bytes ++ b.bytes
/-- The points of 32 bytes of the holders H, by holder. -/
def keyPoints (H : ℕ) (points : List Bytes) (l : ℕ) : Vec := .k [kOf points[(listed H).idxOf l]!]
/-- The holders whose points fit, and the key in slot 0. -/
def openedKey (t : keys.Terms) (H : ℕ) (points : List Bytes) : Option (ℕ × Bytes) :=
  if ∀ p ∈ points, p.length = 32 then (agreed t .K 1 H (keyPoints H points)).map fun S =>
    (S, kBytes ((through t .K 1 S (keyPoints H points) (slotAt t 0)).ks.getD 0 0)) else none
/-- The holders whose point is off, and the members whose claim the key does not give. -/
def namedBy (t : keys.Terms) (setup : Bytes) (s : Site) (claims : List Entry) (H : ℕ) (points : List Bytes) : Option ℕ :=
  (openedKey t H points).map fun o => (H - o.1) ||| signerSet (claims.filter (·.values ≠ spotValue setup o.2 s))
/-- The answer of a holder to a request: D and its point of the key. -/
def pointFor (k : keys.Keys) (b : Board) (request : Bytes) : Except Abort (Bytes × Bytes) := do
  let setup := bytes k.«name».val
  let s ← orElse .Malformed (spotOf k.terms (request.take 147))
  let claims ← orElse .Malformed ((entriesOf (valueBytes s) (request.drop 147)).filter (·.length = 2))
  if claims[0]!.by' ≠ claims[1]!.by' ∧ claims[0]!.values ≠ claims[1]!.values ∧ ∀ e ∈ claims, Claimed b setup s e then
    pure (spotDigest setup s, kBytes (keyPoint k b.kid s.set)) else throw .Test

/-! ## Claims -/
/-- Signed entries in bytes. list returns on all bytes. -/
def SignedLists : Prop := Words64 →
  (∀ (out : alloc.vec.Vec U8) (l : Slice Signed), out.val.length < 2 ^ 58 → Brief l.val →
    (∀ s ∈ l.val, firm.spot.Signed.put s out ⦃ r => bytes r.val = bytes out.val ++ (entryIn s).bytes ⦄) ∧
    firm.spot.Signed.put_all l out ⦃ r => bytes r.val = bytes out.val ++ l.val.flatMap (entryIn · |>.bytes) ⦄) ∧
  (∀ l : Slice Signed, firm.spot.Signed.impl.values l ⦃ r => r.val = l.val.map (·.values) ⦄) ∧
  ∀ (b : Slice U8) (len : Usize), len.val < 2 ^ 32 →
    firm.spot.Signed.list b len ⦃ r => Matches (fun x l => x.val.map entryIn = l) r (orElse .Malformed (entriesOf len.val (bytes b.val))) ⦄

/-- **Spots.** decode returns on all bytes, and a spot that it gives has these bytes. -/
def Spots : Prop := Words64 → firm.spot.BYTES.val = 147 ∧ (∀ t b, ∀ s ∈ spotOf t b, spotBytes s = b) ∧
  (∀ t (b : Slice U8), Valid t → firm.spot.Spot.decode t b ⦃ r => Matches (siteIn · = ·) r (orElse .Malformed (spotOf t (bytes b.val))) ⦄) ∧
  ∀ (s : Spot) (setup : Array U8 64#usize), let y := siteIn s
    firm.spot.Spot.encode s ⦃ r => bytes r.val = spotBytes y ⦄ ∧ firm.spot.Spot.digest s setup ⦃ r => bytes r.val = spotDigest (bytes setup.val) y ⦄ ∧
    (∀ c : Array Signed 2#usize, Brief c.val →
      firm.spot.Spot.request s c ⦃ r => bytes r.val = requestOf y (c.val.map entryIn)[0]! (c.val.map entryIn)[1]! ⦄) ∧
    (Bounded y → firm.spot.Spot.bytes s ⦃ r => r.val = valueBytes y ⦄ ∧
      (∀ key, firm.spot.Spot.value s setup key ⦃ r => bytes r.val = spotValue (bytes setup.val) (bytes key.val) y ⦄) ∧
      ∀ r b c, IsRoster r b → firm.spot.Spot.holds s r setup c ⦃ x => (x = true ↔ Claimed b (bytes setup.val) y (entryIn c)) ⦄)

/-- **Points open a key,** among 3f + 1 holders or fewer, and a holder gives its point on two signed claims alone. -/
def OpensKeys : Prop := Words64 →
  (∀ t (H : U32) (points : Slice (alloc.vec.Vec U8)), Valid t → H.val < 2 ^ t.n.val → (members H.val).card ≤ 3 * t.f.val + 1 →
    points.val.length = (members H.val).card → let p := points.val.map (bytes ·.val)
    firm.spot.Spot.key t H points ⦃ r => r.map (fun x => (x.1.val, bytes x.2.val)) = openedKey t H.val p ⦄ ∧
    ∀ s (setup : Array U8 64#usize) (claims : Slice Signed), Bounded (siteIn s) → (∀ c ∈ claims.val, c.«by».val < 32) →
      firm.spot.Spot.named s (t, setup) claims H points ⦃ r =>
        r.map (·.val) = namedBy t (bytes setup.val) (siteIn s) (claims.val.map entryIn) H.val p ⦄) ∧
  ∀ k r b (request : Slice U8), Seeded k → IsRoster r b → firm.spot.point k r request ⦃ x =>
    Matches (fun a y => (bytes a.1.val, bytes a.2.val) = y) x (pointFor k b (bytes request.val)) ⦄

end Refine.SeedEngineFirm
