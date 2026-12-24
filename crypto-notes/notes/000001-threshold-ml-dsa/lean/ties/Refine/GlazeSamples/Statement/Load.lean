import Rust.GlazeSamplesStore.Funs
import Refine.GlazeLasting.Statement.Store
/-! # The store and its load (section 4 of specs/glaze-lasting-samples.md)

A load takes its name from the outside call Load::fresh of glaze-lasting, which is one value for each choice of outside calls. So all loads bear one name
under one choice, which is false of the binary, and a run with two loads is read only by two choices. Load::copy and Load::same are models by hand. That the host writes marks and rolls none back, fixed time and wiping are no claims. -/
noncomputable section
namespace Refine.GlazeSamples
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting_samples Classical
open glaze_lasting (error.Abort)
open Common (Bytes)
open GlazeJoined (cut)
open GlazeLasting (ZQ AreZ Alike Member IsMember Write need outcome packZ unpackZ Ring.Fns Ring.Laws Arith.Laws Streams.Laws)
open GlazeLasting.Store (tag)

/-- Long and joined tags toward a verifier, or keys on a prover. -/
structure Side where
  long : List ℤ
  joined : List ZQ
/-- What a party keeps for one partner: its tags, its digits and its keys. -/
structure Partner where
  tags : Side
  digits : List ℤ
  keys : Side
/-- What a set-up leaves at a party of n. Partners stand in rising order. -/
structure Store where
  (key «name» sid ownKey : Bytes)
  (party T n : ℕ)
  share : List ZQ
  own : List ℤ
  partners : List Partner
/-- A store with the share at the roots, its marks (bit j for party j), a digest of the member's keys and the name of the load. -/
structure Loaded where
  store : Store
  hat : List ZQ
  marks : ℕ
  owed : Bool
  keys : Bytes
  load : ℕ

namespace Store
def record (σ : Store) (marks : ℕ) : Bytes := le 4 marks ++ tag σ.ownKey "glaze-samples/marks" (σ.name ++ le 1 σ.party ++ le 4 marks)
def owner (key : Bytes) (party T n : ℕ) : Bytes := [2, 32, 39, 6, 5] ++ key ++ le 1 party ++ le 1 T ++ le 1 n
def size (n : ℕ) : ℕ := 200 + 2365440 + 2 * 9984 + (n - 1) * (2 * 734208 + 40) + 32
/-- The number in three bytes, with its sign. -/
def signed (b : Bytes) : ℤ := if number b < 2 ^ 23 then number b else number b - 2 ^ 24
/-- n numbers in two bytes each, each less half, if each lies in [-half, half). -/
def small (half n : ℕ) (b : Bytes) : Option (List ℤ) := let v := (cut 2 n b).map number
  if ∀ x ∈ v, x < 2 * half then some (v.map fun x : ℕ => (x : ℤ) - half) else none
/-- A part: 20 times 9,984 entries in three bytes each, and then 8,192 residues. -/
def side (b : Bytes) : Option Side := (unpackZ 8192 (b.drop 599040)).map fun joined => ⟨(cut 3 199680 b).map signed, joined⟩
def partner (b : Bytes) : Option Partner := do
  pure ⟨← side (b.take 734208), ← small 1024 20 (b.drop 734208), ← side (b.drop 734248)⟩
def read (μ : Member) (b : Bytes) : Except error.Abort Store := do
  let n := μ.pairs.length; let own := μ.pairs[μ.party]!
  need (200 < b.length) .Faulty
  need (b.take 72 = owner μ.key μ.party μ.T n) .Task
  need (b.length = size n) .Faulty
  need (tag own "glaze-samples/store" (b.take (size n - 32)) = b.drop (size n - 32)) .Faulty
  let some share := unpackZ 143360 ((b.drop 200).take 2365440) | throw .Faulty
  let some os := small 256 9984 (b.drop 2365640) | throw .Faulty
  let some all := (List.range (n - 1)).mapM fun k => partner ((b.drop (2385608 + 1468456 * k)).take 1468456) | throw .Faulty
  pure ⟨μ.key, (b.drop 72).take 64, (b.drop 136).take 64, own, μ.party, μ.T, n, share, os, all⟩
/-- The bytes of a store, as section 4 lists them. -/
def Side.bytes (s : Side) : Bytes := s.long.flatMap (fun x : ℤ => le 3 (x % 2 ^ 24).toNat) ++ packZ s.joined
def raised (half : ℕ) (v : List ℤ) : Bytes := v.flatMap fun x : ℤ => le 2 (x + half).toNat
def listed (σ : Store) : Bytes :=
  let body := owner σ.key σ.party σ.T σ.n ++ σ.name ++ σ.sid ++ packZ σ.share ++ raised 256 σ.own ++
    σ.partners.flatMap fun p => Side.bytes p.tags ++ raised 1024 p.digits ++ Side.bytes p.keys
  body ++ tag σ.ownKey "glaze-samples/store" body
end Store

namespace Loaded
/-- The inner load, under the name fresh. The public load also owes a write (Statement/Owes). -/
def of (O : Ring.Fns) (μ : Member) (fresh : ℕ) (b marks : Bytes) : Except error.Abort Loaded := do
  let σ ← Store.read μ b
  let list := number (marks.take 4)
  need (σ.record list = marks) .Faulty
  pure ⟨σ, O.forward σ.share, list, false, μ.digest, fresh⟩
variable (l : Loaded)
def marked : Except error.Abort (List ℕ) := do need (¬ l.owed) .Unwritten; pure ((List.range l.store.n).filter l.marks.testBit)
/-- The test that opens each step that reads the store. -/
def admits (load : ℕ) (set : List ℕ) : Except error.Abort Unit := do
  need (load = l.load) .Task
  need (¬ l.owed) .Unwritten
  need (∀ j ∈ set, j < l.store.n) .Task
  need (∀ j ∈ set, ¬ l.marks.testBit j) .Marked
/-- Each party whose test failed is marked, and a write is owed. -/
def mark (parties : List ℕ) (failed : List Bool) : Write × Loaded :=
  let marks := (parties.zip failed).foldl (fun m (j, x) => if x then m ||| 2 ^ j else m) l.marks
  (⟨l.store.record marks, l.load⟩, { l with marks, owed := true })
def written (w : Write) : Except error.Abort Unit × Loaded :=
  if l.owed ∧ w.load = l.load ∧ w.bytes = l.store.record l.marks then (.ok (), { l with owed := false }) else (.error .State, l)
/-- The place of partner j. -/
def place (j : ℕ) : ℕ := if l.store.party < j then j - 1 else j
end Loaded

/-! ## Rust's values as those of the text -/

def Side.Ok (s : Side) : Prop := s.long.length = 199680 ∧ (∀ x ∈ s.long, -2 ^ 23 ≤ x ∧ x < 2 ^ 23) ∧ s.joined.length = 8192
/-- The counts, lengths and ranges of the form. -/
structure Store.Ok (σ : Store) : Prop where
  (counts : 2 ≤ σ.T ∧ σ.T ≤ σ.n ∧ 4 ≤ σ.n ∧ σ.n ≤ 32 ∧ σ.party < σ.n) (share : σ.share.length = 143360)
  (own : σ.own.length = 9984 ∧ ∀ x ∈ σ.own, -256 ≤ x ∧ x < 256) (partners : σ.partners.length = σ.n - 1)
  (parts : ∀ p ∈ σ.partners, p.tags.Ok ∧ (p.digits.length = 20 ∧ ∀ x ∈ p.digits, -1024 ≤ x ∧ x < 1024) ∧ p.keys.Ok)
def IsToward (t : samples.Toward) (p : Partner) : Prop := t.long.val.map (·.val) = p.tags.long ∧ AreZ t.joined.val p.tags.joined
def IsOn (o : samples.On) (p : Partner) : Prop := o.digits.val.map (·.val) = p.digits ∧ o.long.val.map (·.val) = p.keys.long ∧ AreZ o.joined.val p.keys.joined
structure IsStore (s : store.Store) (σ : Store) : Prop where
  (fine : σ.Ok) (form : s.form = params.Form.SAMPLES)
  (strings : bytes s.key.val = σ.key ∧ bytes s.«name».val = σ.name ∧ bytes s.sid.val = σ.sid ∧ bytes s.own_key.val.val = σ.ownKey)
  (numbers : s.party.val = σ.party ∧ s.threshold.val = σ.T) (share : AreZ s.share.val σ.share) (own : s.own.val.map (·.val) = σ.own)
  (provers : List.Forall₂ IsToward s.provers.val σ.partners) (verifiers : List.Forall₂ IsOn s.verifiers.val σ.partners)
structure IsLoaded (L : store.Loaded) (l : Loaded) : Prop where
  (store : IsStore L.store l.store) (hat : AreZ L.hat.val l.hat ∧ l.hat.length = 143360)
  (marks : L.marks.val = l.marks ∧ L.owed = l.owed) (keys : bytes L.keys.val.val = l.keys) (load : L.load.id = l.load)
def IsWrite (W : store.Write) (w : Write) : Prop := bytes W.1.val = w.bytes ∧ W.2.id = w.load

namespace Load
/-- The calls on a loaded store. -/
class Laws : Prop where
  «name» : ∀ {L l}, IsLoaded L l → L.name ⦃ r => bytes r.val = l.store.name ⦄
  form : ∀ {L l}, IsLoaded L l → L.form ⦃ r => r = params.Form.SAMPLES ⦄
  marked : ∀ {L l}, IsLoaded L l → L.marked ⦃ r => outcome (nats ·.val) r = l.marked ⦄
  loadName : ∀ {L l}, IsLoaded L l → L.load_name ⦃ r => r.id = l.load ⦄
  serves : ∀ {L l m μ}, IsLoaded L l → IsMember m μ → L.serves m ⦃ b => b = true ↔ l.keys = μ.digest ⦄
  admits : ∀ {L l} load (set : Slice Usize), IsLoaded L l → L.admits load set ⦃ r => outcome id r = l.admits load.id (nats set.val) ⦄
  mark : ∀ {L l} (parties : Slice Usize) (failed : Slice U64), IsLoaded L l → (∀ j ∈ parties.val, j.val < 32) → failed.length = parties.length →
    L.mark parties failed ⦃ r => let y := l.mark (nats parties.val) (failed.val.map (·.val ≠ 0)); IsWrite r.1 y.1 ∧ IsLoaded r.2 y.2 ⦄
  written : ∀ {L l W w}, IsLoaded L l → IsWrite W w → L.written W ⦃ r => outcome id r.1 = (l.written w).1 ∧ IsLoaded r.2 (l.written w).2 ⦄
  toward : ∀ {L l} (j : Usize), IsLoaded L l → j.val < l.store.n → j.val ≠ l.store.party →
    L.toward j ⦃ r => ∃ p ∈ l.store.partners[l.place j.val]?, IsToward r.1 p ∧ IsOn r.2 p ⦄
  bytes : ∀ {W w}, IsWrite W w → W.bytes ⦃ r => bytes r.val = w.bytes ⦄
/-- The calls that write and read a store. -/
class Kept [Ext] (O : outParam Ring.Fns) : Prop where
  size : ∀ n : Usize, 1 ≤ n.val → n.val ≤ 32 → store.Store.size params.Form.SAMPLES n ⦃ r => r.val = Store.size n.val ⦄
  «name» : ∀ {s σ}, IsStore s σ → store.Store.impl.name s ⦃ r => bytes r.val = σ.name ⦄
  write : ∀ {s σ}, IsStore s σ → s.write ⦃ r => bytes r.1.val.val = σ.listed ∧ bytes r.2.val = σ.record 0 ⦄
  load : ∀ {m μ fresh} (b marks : Slice U8), IsMember m μ → glaze_lasting.ext.Load.fresh = .ok fresh →
    store.Loaded.impl.load m b marks ⦃ r => Alike IsLoaded r (Loaded.of O μ fresh.id (Rust.bytes b.val) (Rust.bytes marks.val)) ⦄
/-- **The calls on marks and partners are those of the text**, on the laws of members. -/
def Claim : Prop := ∀ [Ext] [Streams.Laws], Laws
/-- **A store is written and loaded as the text says**, on all bytes, under the name that Load::fresh gives. -/
def Loads : Prop := ∀ [Ext] O [Arith.Laws] [Streams.Laws] [Ring.Laws O], Kept O
/-- The store holds the numbers and the keys of this member. -/
structure Of (σ : Store) (μ : Member) : Prop where
  (fine : σ.Ok) (strings : σ.key.length = 64 ∧ σ.name.length = 64 ∧ σ.sid.length = 64)
  (member : σ.key = μ.key ∧ σ.party = μ.party ∧ σ.T = μ.T ∧ σ.n = μ.pairs.length ∧ σ.ownKey = μ.pairs[μ.party]!)
/-- **In the text, a written store loads**, with each list of marks under a true tag, an older one too. mark and written clear no mark, a failed test
sets one, and admits refuses another load, an owed write and a marked member. -/
def Meaning : Prop :=
  (∀ O (σ : Store) μ fresh, Of σ μ → ∀ m < 2 ^ 32, Loaded.of O μ fresh σ.listed (σ.record m) = .ok ⟨σ, O.forward σ.share, m, false, μ.digest, fresh⟩) ∧
  ∀ l : Loaded, (∀ parties failed j, (l.mark parties failed).2.marks.testBit j ↔ l.marks.testBit j ∨ (j, true) ∈ parties.zip failed) ∧
    (∀ parties failed load set, (l.mark parties failed).2.admits load set ≠ .ok ()) ∧ (∀ w, (l.written w).2.marks = l.marks) ∧
    ∀ load set, l.admits load set = .ok () ↔ load = l.load ∧ ¬ l.owed ∧ ∀ j ∈ set, j < l.store.n ∧ ¬ l.marks.testBit j
end Load
end Refine.GlazeSamples
