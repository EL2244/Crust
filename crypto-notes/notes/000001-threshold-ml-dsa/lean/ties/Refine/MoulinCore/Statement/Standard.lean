import Fips204.Statement.Keccak
import Rust.MoulinCore.Models.Hash
import Rust.MoulinCoreHash.Funs
/-! # The hash functions of the crate are those of FIPS 202 and SP 800-185

The first translation stops at thirteen calls that hash or squeeze, and reads a model of each. The second translation holds
their bodies. Each body returns what its model returns, if the function of Ext that the model reads is the standard one
at the input of the call. A translated stream holds a state of 25 words where its model holds the bytes still to come. -/
noncomputable section
namespace Refine.MoulinCore.Keccak
open Aeneas Aeneas.Std Result Aeneas.Std.WP Rust Fips204.Keccak
open Common (Bytes)
open moulin_core (Xof encoded laneInput)
open moulin_core.hash (labelled)

/-! ## Readings -/
/-- The bytes that a sponge gives from its next permutation on. -/
def coming (s : moulin_core_hash.hash.Sponge) : Xof := fun i =>
  readByte (keccakF^[i / s.rate.val + 1] (Vector.ofFn fun l => (s.state.val[l.val]!).bv)) (i % s.rate.val)
/-- The stream of the models for which a translated stream stands. -/
def read (s : moulin_core_hash.hash.Stream) : moulin_core.hash.Stream := ⟨⟨coming s.sponge, s.sponge.at.val⟩, s.held, s.at⟩
def readAll (s : Slice moulin_core_hash.hash.Stream) : Slice moulin_core.hash.Stream := .from (s.val.map read) (by simp)
/-- The state has 25 words, the held bytes are one block of whole words, and the sponge's place is the rate or 0. -/
def Formed (s : moulin_core_hash.hash.Stream) : Prop := s.sponge.state.val.length = 25 ∧ s.held.val.length = s.sponge.rate.val ∧
  s.sponge.rate.val % 8 = 0 ∧ 8 ≤ s.sponge.rate.val ∧ s.sponge.rate.val ≤ 200 ∧
  (s.sponge.at.val = s.sponge.rate.val ∨ s.sponge.at.val = 0)
/-- The translated call returns a formed stream that stands for the stream of the model's call. -/
def Gives (code : Result moulin_core_hash.hash.Stream) (model : Result moulin_core.hash.Stream) : Prop :=
  code ⦃ s => Formed s ∧ model = ok (read s) ⦄
/-- The bytes that lane l of four gives from now on. Word i of its state lies at start + 4 i + l. -/
def laneComing (f : moulin_core_hash.hash.Four) (l : ℕ) : Xof := fun i =>
  readByte (keccakF^[(8 * f.at.val + i) / 136] (Vector.ofFn fun j => (f.room.val[f.start.val + 4 * j.val + l]!).bv))
    ((8 * f.at.val + i) % 136)
def readFour (f : moulin_core_hash.hash.Four) : moulin_core.hash.Four := ⟨fun l => if l < 4 then laneComing f l else 0⟩
def FourFormed (f : moulin_core_hash.hash.Four) : Prop := f.room.val.length = 203 ∧ f.start.val < 4 ∧ f.at.val ≤ 17

/-! ## Premises -/
/-- The bit length of a part fits 64 bits, and a name is shorter than 2^31 bytes. -/
def Fits (s : List U8) : Prop := s.length < 2 ^ 61
def AllFit (p : Slice (Slice U8)) : Prop := ∀ x ∈ p.val, Fits x.val
def Named (l : Str) : Prop := (show Slice U8 from l).val.length < 2 ^ 31
/-- At this input, Hash is SHA3-512, G is cSHAKE256 under the label, and Prf is KMACXOF256 under the key and the label. -/
def HashAt (X : moulin_core.Ext) (y : Bytes) : Prop := List.ofFn (X.hash y) = sha3 64 y
def GAt (X : moulin_core.Ext) (s y : Bytes) : Prop := X.g s y = cshake256 s y
def PrfAt (X : moulin_core.Ext) (k s y : Bytes) : Prop := X.prf k s y = kmacXof256 k y s
/-- The standard functions. -/
@[reducible] def standard : moulin_core.Ext where
  hash y := fix 64 (sha3 64 y)
  g := cshake256
  prf k s y := kmacXof256 k y s
  shake256 := shake256
  shake128 := shake128

/-! ## Claims -/
variable (X : moulin_core.Ext)
/-- The three digests. -/
structure Digests : Prop where
  plain : ∀ l p, Named l → AllFit p → HashAt X (encoded (labelled l :: parts p.val)) →
    moulin_core_hash.hash.hash l p = moulin_core.hash.hash l p
  owned : ∀ l p, Named l → (∀ x ∈ p.val, Fits x.val) → HashAt X (encoded (labelled l :: owned p.val)) →
    moulin_core_hash.hash.hash_owned l p = moulin_core.hash.hash_owned l p
  joined : ∀ l y, Named l → HashAt X (encoded [labelled l] ++ bytes y.val) →
    moulin_core_hash.hash.hash_encoded l y = moulin_core.hash.hash_encoded l y
/-- The calls that open a stream, and the step that takes its next block. -/
structure Streams : Prop where
  g : ∀ l p, Named l → AllFit p → GAt X (labelled l) (encoded (parts p.val)) →
    Gives (moulin_core_hash.hash.g l p) (moulin_core.hash.g l p)
  under : ∀ k l p, Fits k.val → Named l → AllFit p → GAt X (labelled l) (encoded (bytes k.val :: parts p.val)) →
    Gives (moulin_core_hash.hash.g_under k l p) (moulin_core.hash.g_under k l p)
  prf : ∀ k l p, Fits k.val → Named l → AllFit p → PrfAt X (bytes k.val) (labelled l) (encoded (parts p.val)) →
    Gives (moulin_core_hash.hash.prf k l p) (moulin_core.hash.prf k l p)
  prfOwned : ∀ k l p, Fits k.val → Named l → (∀ x ∈ p.val, Fits x.val) → PrfAt X (bytes k.val) (labelled l) (encoded (owned p.val)) →
    Gives (moulin_core_hash.hash.prf_owned k l p) (moulin_core.hash.prf_owned k l p)
  seeded : ∀ new hedge calls, Fits new.val → Fits hedge.val →
    GAt X (labelled (Rust.toStr "core/seed")) (encoded [bytes new.val, bytes hedge.val, le 8 calls.val]) →
    Gives (moulin_core_hash.hash.seeded new hedge calls) (moulin_core.hash.seeded new hedge calls)
  long : ∀ r p, r.val = 136 → X.shake256 (parts p.val).flatten = shake256 (parts p.val).flatten →
    Gives (moulin_core_hash.hash.shake r p) (moulin_core.hash.shake r p)
  wide : ∀ r p, r.val = 168 → X.shake128 (parts p.val).flatten = shake128 (parts p.val).flatten →
    Gives (moulin_core_hash.hash.shake r p) (moulin_core.hash.shake r p)
  refill : ∀ s, Formed s → Gives (moulin_core_hash.hash.Stream.refill s) (moulin_core.hash.Stream.refill (read s))
/-- The calls on four lanes, for each place at which the four states may lie in memory. -/
structure Lanes (Y : moulin_core_hash.Ext) : Prop where
  join : ∀ s : Slice moulin_core_hash.hash.Stream, s.val.length ≤ 4 → (∀ x ∈ s.val, Formed x ∧ x.sponge.at.val = 136) →
    (s.val.length < 4 → X.shake256 [] = shake256 []) →
    moulin_core_hash.hash.Four.join s ⦃ f => FourFormed f ∧ moulin_core.hash.Four.join (readAll s) = ok (readFour f) ⦄
  words : ∀ f out, FourFormed f → moulin_core_hash.hash.Four.words f out ⦃ r =>
    FourFormed r.1 ∧ moulin_core.hash.Four.words (readFour f) out = ok (readFour r.1, r.2) ⦄
  lanes : ∀ y rounds, 544 * rounds.val ≤ y.val.length →
    (∀ l < 4, X.shake256 (laneInput (bytes y.val) rounds.val l) = shake256 (laneInput (bytes y.val) rounds.val l)) →
    moulin_core_hash.hash.lanes y rounds = moulin_core.hash.lanes y rounds
/-- Each body meets its model, the models' encoding is encode_string on each part, and the standard functions meet each
premise on Ext. -/
structure Sponged : Prop where
  bodies : ∀ X Y, Digests X ∧ Streams X ∧ Lanes X Y
  encoded : ∀ p, encoded p = p.flatMap encodeString
  met : (∀ y, HashAt standard y) ∧ (∀ s y, GAt standard s y) ∧ (∀ k s y, PrfAt standard k s y) ∧
    standard.shake256 = shake256 ∧ standard.shake128 = shake128
end Refine.MoulinCore.Keccak
