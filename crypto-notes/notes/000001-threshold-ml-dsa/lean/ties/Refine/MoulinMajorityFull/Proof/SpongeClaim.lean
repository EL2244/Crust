import Refine.MoulinMajorityFull.Proof.HashSpec
import Refine.MoulinMajorityFull.Proof.SpongeSpec
import Rust.MoulinMajorityFullHash.Funs
import Rust.Std.DefaultsSpec
/-! # The claim on the sponge of hash.rs

Rust.MoulinMajorityFull.Models.Hash holds a model of eleven functions of hash.rs that hash or squeeze. The main translation
stops at ten of them, and does not reach hash_encoded. The second translation, Rust.MoulinMajorityFullHash, translates all
eleven with all that they call. The claim says that each translated function returns what its model returns, if the
table that the model reads holds the function of Proof.SpongeSpec at the input of the call. Each part names its
further premises on lengths, rates and the form of streams. A translated stream holds a state of 25 words where the
model holds the bytes that are still to come.

*Left out.* spend and unspent. Main.BaseHash states the claim on seeded. Apart from these functions, seeded and what
they call, nothing in hash.rs changes a sponge or the length of the held bytes. This is seen by reading the file, and
no theorem states it. -/
open Common.ExpandA Rust
open MoulinMajority moulin_majority_full moulin_majority_full_hash
noncomputable section
namespace Refine.MoulinMajorityFull.Keccak
open Aeneas Aeneas.Std Result Aeneas.Std.WP
open Common (Bytes)
open Refine.MoulinMajorityFull.Keccak.Spec (keccakF readByte)
open moulin_majority_full.hash (spelled labelled)

/-- The bytes that a translated sponge gives from its next permutation on. -/
def coming (s : moulin_majority_full_hash.hash.Sponge) : Xof := fun i =>
  readByte (keccakF^[i / s.rate.val + 1] (Vector.ofFn fun l => (s.state.val[l.val]!).bv)) (i % s.rate.val)
/-- The stream of the model for which a translated stream stands. -/
def read (s : moulin_majority_full_hash.hash.Stream) : moulin_majority_full.hash.Stream := ⟨⟨coming s.sponge, s.sponge.at.val⟩, s.held, s.at⟩
/-- The state has 25 words, the rate is a multiple of 8 from 8 to 200, the held bytes are one block, and the sponge's
place is the rate or 0. -/
def Formed (s : moulin_majority_full_hash.hash.Stream) : Prop := s.sponge.state.val.length = 25 ∧ s.held.val.length = s.sponge.rate.val ∧
  s.sponge.rate.val % 8 = 0 ∧ 8 ≤ s.sponge.rate.val ∧ s.sponge.rate.val ≤ 200 ∧
  (s.sponge.at.val = s.sponge.rate.val ∨ s.sponge.at.val = 0)
/-- The translated call returns a formed stream, and the model's call returns the stream for which it stands. -/
def Gives (code : Result moulin_majority_full_hash.hash.Stream) (model : Result moulin_majority_full.hash.Stream) : Prop :=
  code ⦃ s => Formed s ∧ model = ok (read s) ⦄
/-- The translated stream is formed and gives the bytes t from now on. -/
def Flows (s : moulin_majority_full_hash.hash.Stream) (t : Xof) : Prop := Formed s ∧ StreamIs (read s) t
/-- The streams of the model for a slice of translated streams. -/
def readAll (s : Slice moulin_majority_full_hash.hash.Stream) : Slice moulin_majority_full.hash.Stream := .from (s.val.map read) (by simp)

/-- The bytes that lane l of four joined sponges gives from its present row on. Word j of its state lies at start + 4 j +
l. -/
def laneComing (f : moulin_majority_full_hash.hash.Four) (l : ℕ) : Xof := fun i =>
  readByte (keccakF^[(8 * f.at.val + i) / 136] (Vector.ofFn fun j => (f.room.val[f.start.val + 4 * j.val + l]!).bv))
    ((8 * f.at.val + i) % 136)
/-- The value of the model for which four translated sponges stand. -/
def readFour (f : moulin_majority_full_hash.hash.Four) : moulin_majority_full.hash.Four := ⟨fun l => if l < 4 then laneComing f l else 0⟩
/-- The buffer has 203 words, the states start at an index below 4, and at most 17 rows of the block have been read. -/
def FourFormed (f : moulin_majority_full_hash.hash.Four) : Prop := f.room.val.length = 203 ∧ f.start.val < 4 ∧ f.at.val ≤ 17

/-- The string has fewer than 2^61 bytes, so its length in bits fits 64 bits. -/
def Fits (s : List U8) : Prop := s.length < 2 ^ 61
/-- Each part has fewer than 2^61 bytes. -/
def AllFit (p : Slice (Slice U8)) : Prop := ∀ x ∈ p.val, Fits x.val
/-- The label has fewer than 2^31 bytes, which leaves room for the prefix of eleven bytes. -/
def Named (l : Str) : Prop := (show Slice U8 from l).val.length < 2 ^ 31
/-- The table of the hash holds SHA3-512 at the input y. -/
def HashAt (X : Tables) (y : Bytes) : Prop := X.call (.hash y) = sha3 y
/-- The table of G holds cSHAKE256 at the input y, with an empty function name and the customization string s. -/
def GAt (X : Tables) (s y : Bytes) : Prop := X.gx s y = cshake256 [] s y
/-- The table of the PRF holds KMACXOF256 under the key k at the input y, with the customization string s. -/
def PrfAt (X : Tables) (k s y : Bytes) : Prop := X.prfx k s y = kmacxof256 k y s
/-- The first 1,344 bytes of SHAKE128 at an input of ExpandA. -/
def entryOut (p : Spot) : Common.ExpandA.Stream := fun i => shake128 (Tables.entryBytes p) i

/-- hash, hash_owned and hash_encoded give the digests of their models. -/
def Digests (X : Rust.Ext) : Prop :=
  (∀ l p, Named l → AllFit p → HashAt X.toTables (encode (labelled l :: parts p.val)) →
    moulin_majority_full_hash.hash.hash l p = moulin_majority_full.hash.hash l p) ∧
  (∀ l p, Named l → (∀ x ∈ p.val, Fits x.val) → HashAt X.toTables (encode (labelled l :: owned p.val)) →
    moulin_majority_full_hash.hash.hash_owned l p = moulin_majority_full.hash.hash_owned l p) ∧
  ∀ l y, Named l → HashAt X.toTables (encode [labelled l] ++ bytes y.val) →
    moulin_majority_full_hash.hash.hash_encoded l y = moulin_majority_full.hash.hash_encoded l y
/-- g, g_under, prf, and shake at the rates 136 and 168 open the streams of their models, and refill takes the model's
next block. -/
def Streams (X : Rust.Ext) : Prop :=
  (∀ l p, Named l → AllFit p → GAt X.toTables (labelled l) (encode (parts p.val)) →
    Gives (moulin_majority_full_hash.hash.g l p) (moulin_majority_full.hash.g l p)) ∧
  (∀ k l p, Fits k.val → Named l → AllFit p → GAt X.toTables (labelled l) (encode (bytes k.val :: parts p.val)) →
    Gives (moulin_majority_full_hash.hash.g_under k l p) (moulin_majority_full.hash.g_under k l p)) ∧
  (∀ k l p, Fits k.val → Named l → AllFit p → PrfAt X.toTables (bytes k.val) (labelled l) (encode (parts p.val)) →
    Gives (moulin_majority_full_hash.hash.prf k l p) (moulin_majority_full.hash.prf k l p)) ∧
  (∀ r p, r.val = 136 → X.shake256 (parts p.val).flatten = shake256 (parts p.val).flatten →
    Gives (moulin_majority_full_hash.hash.shake r p) (moulin_majority_full.hash.shake r p)) ∧
  (∀ r p, r.val = 168 → X.shake128 (parts p.val).flatten = shake128 (parts p.val).flatten →
    Gives (moulin_majority_full_hash.hash.shake r p) (moulin_majority_full.hash.shake r p)) ∧
  ∀ s, Formed s → Gives (moulin_majority_full_hash.hash.Stream.refill s) (moulin_majority_full.hash.Stream.refill (read s))
/-- join, words and lanes give what their models give. join takes at most four unread streams of rate 136, and a lane with
no stream reads SHAKE256 at the empty input. lanes needs 544 bytes for each group of four blocks. -/
def Lanes (X : Rust.Ext) : Prop :=
  (∀ s : Slice moulin_majority_full_hash.hash.Stream, s.val.length ≤ 4 → (∀ x ∈ s.val, Formed x ∧ x.sponge.at.val = 136) →
    (s.val.length < 4 → X.shake256 [] = shake256 []) →
    moulin_majority_full_hash.hash.Four.join s ⦃ f => FourFormed f ∧ moulin_majority_full.hash.Four.join (readAll s) = ok (readFour f) ⦄) ∧
  (∀ f out, FourFormed f → moulin_majority_full_hash.hash.Four.words f out ⦃ r =>
    FourFormed r.1 ∧ moulin_majority_full.hash.Four.words (readFour f) out = ok (readFour r.1, r.2) ⦄) ∧
  ∀ y rounds, 544 * rounds.val ≤ y.val.length →
    (∀ l < 4, X.shake256 (laneInput (bytes y.val) rounds.val l) = shake256 (laneInput (bytes y.val) rounds.val l)) →
    moulin_majority_full_hash.hash.lanes y rounds = moulin_majority_full.hash.lanes y rounds
/-- The three claims hold at each instance of the outside class. -/
def Sponged : Prop := ∀ X : Rust.Ext, Digests X ∧ Streams X ∧ Lanes X
end Refine.MoulinMajorityFull.Keccak
