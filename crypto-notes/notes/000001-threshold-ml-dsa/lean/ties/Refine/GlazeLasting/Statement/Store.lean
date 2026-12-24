import Rust.GlazeLastingStore.Funs
import Refine.GlazeLasting.Statement.Trees
import Refine.GlazeLasting.Statement.Ring
import Refine.GlazeLasting.Statement.Streams
/-! # The store and its marks (section 4 of specs/glaze-lasting.md)

Load::fresh is one value for each choice of Ext, so two loads differ in name only across such choices. That the names of living loads differ is the
duty of the allocator. Fixed time and wiping are no claims. -/
noncomputable section
namespace Refine.GlazeLasting
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting Classical
open Common (Bytes)
open Glaze (label)
open GlazeJoined (cut)
open Trees (Prover Verifier IsProver IsVerifier)

/-- What a set-up leaves at a party of n. Provers and verifiers stand by partner, rising. -/
structure Store where
  (key «name» sid own : Bytes)
  (party T n : ℕ)
  share : List ZQ
  provers : List Prover
  verifiers : List Verifier
/-- A store with its marks (bit j for party j), the share at the roots and in rows, a digest of the member's keys and the name of the load. -/
structure Loaded where
  store : Store
  hat : List ZQ
  rows : List Cols
  marks : ℕ
  owed : Bool
  keys : Bytes
  load : ℕ
/-- A list of marks to write, and the load that owes it. -/
structure Write where
  bytes : Bytes
  load : ℕ

namespace Store
def tag (own : Bytes) (l : String) (m : Bytes) : Bytes := Mldsa.read (Fips204.Keccak.kmacXof256 own m (label l)) 0 32
def record (σ : Store) (marks : ℕ) : Bytes := le 4 marks ++ tag σ.own "glaze-lasting/marks" (σ.name ++ le 1 σ.party ++ le 4 marks)
def owner (key : Bytes) (party T n : ℕ) : Bytes := [1, 32, 11] ++ key ++ le 1 party ++ le 1 T ++ le 1 n
/-- The partner at place k. -/
def partner (party k : ℕ) : ℕ := if k < party then k else k + 1
/-- A table lists its residues column by column. -/
def listed (R : List Cols) : List ZQ := (List.finRange 31).flatMap fun c => R.map (· c)
def tabled (v : List ZQ) : List Cols := (List.range 683).map fun r c => v[683 * c.val + r]!
def size (n : ℕ) : ℕ := 198 + 2365440 + (n - 1) * 710676 + 32

def write (σ : Store) : Bytes :=
  let body := owner σ.key σ.party σ.T σ.n ++ σ.name ++ σ.sid ++ packZ σ.share ++ (σ.provers.zip σ.verifiers).flatMap fun (p, v) =>
    p.roots ++ packZ (listed p.tags) ++ v.digits.flatMap (le 2) ++ v.paths ++ packZ (listed v.keys)
  body ++ tag σ.own "glaze-lasting/store" body
/-- The parts for partner j: roots, tags, digits, paths and keys. -/
def parts (sid : Bytes) (party j : ℕ) (b : Bytes) : Option (Prover × Verifier) := do
  let tags ← unpackZ (31 * 683) ((b.drop 992).take 349355)
  let keys ← unpackZ (31 * 683) (b.drop 361321)
  let digits := (cut 2 31 (b.drop 350347)).map number
  guard (∀ x ∈ digits, x < 2 ^ 11)
  pure (⟨Trees.names sid party j 0, 11, b.take 992, tabled tags⟩, ⟨Trees.names sid j party 0, 11, digits, (b.drop 350409).take 10912, tabled keys⟩)
def read (μ : Member) (b : Bytes) : Except error.Abort Store := do
  let n := μ.pairs.length; let own := μ.pairs[μ.party]!; let sid := (b.drop 134).take 64
  need (198 < b.length) .Faulty
  need (b.take 70 = owner μ.key μ.party μ.T n) .Task
  need (b.length = size n) .Faulty
  need (tag own "glaze-lasting/store" (b.take (size n - 32)) = b.drop (size n - 32)) .Faulty
  let some share := unpackZ 143360 ((b.drop 198).take 2365440) | throw .Faulty
  let some all := (List.range (n - 1)).mapM fun k => parts sid μ.party (partner μ.party k) ((b.drop (2365638 + 710676 * k)).take 710676) | throw .Faulty
  pure ⟨μ.key, (b.drop 70).take 64, sid, own, μ.party, μ.T, n, share, all.map (·.1), all.map (·.2)⟩
end Store

namespace Loaded
/-- The inner load, under the name fresh. The public load also owes a write (Statement/Owes). -/
def of (O : Ring.Fns) (μ : Member) (fresh : ℕ) (b marks : Bytes) : Except error.Abort Loaded := do
  let σ ← Store.read μ b
  let list := number (marks.take 4)
  need (σ.record list = marks) .Faulty
  pure ⟨σ, O.forward σ.share, Code.encode (σ.share.take 8192), list, false, μ.digest, fresh⟩
variable (l : Loaded)
def marked : Except error.Abort (List ℕ) := do need (¬ l.owed) .Unwritten; pure ((List.range l.store.n).filter l.marks.testBit)
/-- The test that opens each step. -/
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

/-- The counts and lengths of the late form. -/
structure Store.Ok (σ : Store) : Prop where
  (counts : 2 ≤ σ.T ∧ σ.T ≤ σ.n ∧ 4 ≤ σ.n ∧ σ.n ≤ 32 ∧ σ.party < σ.n) (share : σ.share.length = 143360)
  (partners : σ.provers.length = σ.n - 1 ∧ σ.verifiers.length = σ.n - 1)
  (provers : ∀ p ∈ σ.provers, p.depth = 11 ∧ p.tags.length = 683) (verifiers : ∀ v ∈ σ.verifiers, v.depth = 11 ∧ v.keys.length = 683)
structure IsStore (s : store.Store) (σ : Store) : Prop where
  (fine : σ.Ok) (form : s.form = params.Form.LATE)
  (strings : bytes s.key.val = σ.key ∧ bytes s.«name».val = σ.name ∧ bytes s.sid.val = σ.sid ∧ bytes s.own.val.val = σ.own)
  (numbers : s.party.val = σ.party ∧ s.threshold.val = σ.T) (share : AreZ s.share.val σ.share)
  (provers : List.Forall₂ IsProver s.provers.val σ.provers) (verifiers : List.Forall₂ IsVerifier s.verifiers.val σ.verifiers)
structure IsLoaded (L : store.Loaded) (l : Loaded) : Prop where
  (store : IsStore L.store l.store) (hat : AreZ L.hat.val l.hat ∧ l.hat.length = 143360) (rows : IsTable L.rows l.rows ∧ l.rows.length = 683)
  (marks : L.marks.val = l.marks ∧ L.owed = l.owed) (keys : bytes L.keys.val.val = l.keys) (load : L.load.id = l.load)
def IsWrite (W : store.Write) (w : Write) : Prop := bytes W.1.val = w.bytes ∧ W.2.id = w.load

namespace Store
/-- The calls on a loaded store, and those on the form. -/
class Laws : Prop where
  «name» : ∀ {L l}, IsLoaded L l → L.name ⦃ r => bytes r.val = l.store.name ⦄
  form : ∀ {L l}, IsLoaded L l → L.form ⦃ r => r = params.Form.LATE ⦄
  marked : ∀ {L l}, IsLoaded L l → L.marked ⦃ r => outcome (nats ·.val) r = l.marked ⦄
  loadName : ∀ {L l}, IsLoaded L l → L.load_name ⦃ r => r.id = l.load ⦄
  serves : ∀ {L l m μ}, IsLoaded L l → IsMember m μ → L.serves m ⦃ b => b = true ↔ l.keys = μ.digest ⦄
  admits : ∀ {L l} load (set : Slice Usize), IsLoaded L l → L.admits load set ⦃ r => outcome id r = l.admits load.id (nats set.val) ⦄
  mark : ∀ {L l} (parties : Slice Usize) (failed : Slice U64), IsLoaded L l → (∀ j ∈ parties.val, j.val < 32) → failed.length = parties.length →
    L.mark parties failed ⦃ r => let y := l.mark (nats parties.val) (failed.val.map (·.val ≠ 0)); IsWrite r.1 y.1 ∧ IsLoaded r.2 y.2 ⦄
  written : ∀ {L l W w}, IsLoaded L l → IsWrite W w → L.written W ⦃ r => outcome id r.1 = (l.written w).1 ∧ IsLoaded r.2 (l.written w).2 ⦄
  toward : ∀ {L l} (j : Usize), IsLoaded L l → j.val < l.store.n → j.val ≠ l.store.party →
    L.toward j ⦃ r => ∃ p ∈ l.store.provers[l.place j.val]?, ∃ v ∈ l.store.verifiers[l.place j.val]?, IsProver r.1 p ∧ IsVerifier r.2 v ⦄
  bytes : ∀ {W w}, IsWrite W w → W.bytes ⦃ r => bytes r.val = w.bytes ⦄
/-- The calls that write and read a store. -/
class Kept [Ext] (O : outParam Ring.Fns) : Prop where
  size : ∀ n : Usize, 1 ≤ n.val → n.val ≤ 32 → store.Store.size params.Form.LATE n ⦃ r => r.val = size n.val ⦄
  «name» : ∀ {s σ}, IsStore s σ → store.Store.impl.name s ⦃ r => bytes r.val = σ.name ⦄
  write : ∀ {s σ}, IsStore s σ → s.write ⦃ r => bytes r.1.val.val = σ.write ∧ bytes r.2.val = σ.record 0 ⦄
  load : ∀ {m μ fresh} (b marks : Slice U8), IsMember m μ → ext.Load.fresh = .ok fresh →
    store.Loaded.impl.load m b marks ⦃ r => Alike IsLoaded r (Loaded.of O μ fresh.id (Rust.bytes b.val) (Rust.bytes marks.val)) ⦄

/-- **The calls on marks and partners are those of the text**, on the laws of members. -/
def Claim : Prop := ∀ [Ext], ∀ [Streams.Laws], Laws
/-- **A store is written and loaded as the text says**, on all bytes, under the name that Load::fresh gives. -/
def Loads : Prop := ∀ [Ext], ∀ O [Arith.Laws] [Streams.Laws] [Code.Laws] [Ring.Laws O] [Trees.Laws], Kept O
/-- The store is one of this member: it holds its numbers and keys, the names of its trees, and parts of the right lengths and ranges. -/
structure Of (σ : Store) (μ : Member) : Prop where
  (fine : σ.Ok) (strings : σ.key.length = 64 ∧ σ.name.length = 64 ∧ σ.sid.length = 64)
  (member : σ.key = μ.key ∧ σ.party = μ.party ∧ σ.T = μ.T ∧ σ.n = μ.pairs.length ∧ σ.own = μ.pairs[μ.party]!)
  (provers : ∀ k, ∀ p ∈ σ.provers[k]?, p.names = Trees.names σ.sid σ.party (partner σ.party k) 0 ∧ p.roots.length = 992)
  (verifiers : ∀ k, ∀ v ∈ σ.verifiers[k]?, v.names = Trees.names σ.sid (partner σ.party k) σ.party 0 ∧ v.paths.length = 10912 ∧
    v.digits.length = 31 ∧ ∀ x ∈ v.digits, x < 2 ^ 11)
/-- **A written store loads**: Load gives back what Write was given, with the marks of the list that it is given. -/
def Returns : Prop := ∀ O (σ : Store) μ fresh, σ.Of μ → ∀ m < 2 ^ 32,
  Loaded.of O μ fresh σ.write (σ.record m) = .ok ⟨σ, O.forward σ.share, Code.encode (σ.share.take 8192), m, false, μ.digest, fresh⟩
/-- **A mark lasts and stops.** mark and written clear no mark, a failed test sets one, and admits refuses another load, an owed write and a
marked member. A load on an older list has the older marks, so the host must never roll the list back. -/
def Marks : Prop := ∀ l : Loaded, (∀ parties failed j, (l.mark parties failed).2.marks.testBit j ↔ l.marks.testBit j ∨ (j, true) ∈ parties.zip failed) ∧
  (∀ parties failed load set, (l.mark parties failed).2.admits load set ≠ .ok ()) ∧ (∀ w, (l.written w).2.marks = l.marks) ∧
  ∀ load set, l.admits load set = .ok () ↔ load = l.load ∧ ¬ l.owed ∧ ∀ j ∈ set, j < l.store.n ∧ ¬ l.marks.testBit j
end Store
end Refine.GlazeLasting
