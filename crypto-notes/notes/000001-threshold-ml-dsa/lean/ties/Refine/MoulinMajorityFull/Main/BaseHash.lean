import Refine.MoulinMajorityFull.Proof.Laws
import Refine.MoulinMajorityFull.Proof.SpongeClaim
import Rust.MoulinMajorityFull.Models.Line
/-! # The claims on hash.rs

The second translation holds the Keccak code. The main one holds the encodings and the draws, and reads the sponge
through its models. Each model is tied to its code alone, and no theorem puts the Keccak code in the place of the
models. -/
open Common Common.ExpandA MoulinMajority
open _root_.Rust MoulinMajority moulin_majority_full_hash moulin_majority_full_hash.hash
noncomputable section
namespace Refine.MoulinMajorityFull.Base
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Refine.MoulinMajorityFull.Code Refine.MoulinMajorityFull.Keccak
open Common (Bytes)
open moulin_majority_full.hash (spelled labelled)

/-- The translated call returns a formed stream with blocks of rate bytes, which is unread and gives the bytes t. -/
def Starts (code : Result moulin_majority_full_hash.hash.Stream) (rate : Usize) (t : Xof) : Prop := Gives code (ok (hash.opened rate t))
/-- In the second translation, each call that hashes gives the function of Proof.SpongeSpec on its input, for labels below
2^31 bytes and parts below 2^61 bytes. A stream gives its bytes in order. The claims on lanes, refill, join and words
are in Keccak.Sponged. -/
structure Standards : Prop where
  /-- The game's encode is encode_string of SP 800-185 on each part. -/
  encoded : ∀ p, encode p = p.flatMap Spec.encodeString
  plain : ∀ l p, Named l → AllFit p →
    moulin_majority_full_hash.hash.hash l p = ok (arr 64#usize (Keccak.sha3 (encode (labelled l :: parts p.val))))
  vectors : ∀ l p, Named l → (∀ x ∈ p.val, Fits x.val) →
    moulin_majority_full_hash.hash.hash_owned l p = ok (arr 64#usize (Keccak.sha3 (encode (labelled l :: owned p.val))))
  joined : ∀ l y, Named l → moulin_majority_full_hash.hash.hash_encoded l y = ok (arr 64#usize (Keccak.sha3 (encode [labelled l] ++ Rust.bytes y.val)))
  g : ∀ l p, Named l → AllFit p → Starts (moulin_majority_full_hash.hash.g l p) 136#usize (cshake256 [] (labelled l) (encode (parts p.val)))
  under : ∀ k l p, Fits k.val → Named l → AllFit p →
    Starts (moulin_majority_full_hash.hash.g_under k l p) 136#usize (cshake256 [] (labelled l) (encode (Rust.bytes k.val :: parts p.val)))
  prf : ∀ k l p, Fits k.val → Named l → AllFit p →
    Starts (moulin_majority_full_hash.hash.prf k l p) 136#usize (kmacxof256 (Rust.bytes k.val) (encode (parts p.val)) (labelled l))
  /-- seeded gives G("source", new bytes, hedge, count) as cSHAKE256. -/
  source : ∀ new hedge calls, Fits new.val → Fits hedge.val → Starts (seeded new hedge calls) 136#usize
    (cshake256 [] (_root_.MoulinMajority.label "source") (encode [Rust.bytes new.val, Rust.bytes hedge.val, _root_.MoulinMajority.le 8 calls.val]))
  shake : ∀ p, Starts (moulin_majority_full_hash.hash.shake 136#usize p) 136#usize (shake256 (parts p.val).flatten) ∧
    Starts (moulin_majority_full_hash.hash.shake 168#usize p) 168#usize (shake128 (parts p.val).flatten)
  starts : ∀ code rate t, Starts code rate t → code ⦃ s => Flows s t ⦄
  fill : ∀ s t out, Flows s t → moulin_majority_full_hash.hash.Stream.fill s out ⦃ r =>
    Rust.bytes r.2.val = t.first out.val.length ∧ Flows r.1 (t.past out.val.length) ⦄
  bytes : ∀ N s t, Flows s t → moulin_majority_full_hash.hash.Stream.bytes N s ⦃ r => Rust.bytes r.1.val = t.first N.val ∧ Flows r.2 (t.past N.val) ⦄

/-- If y is an input of ExpandA, the first 1,344 bytes of SHAKE128 on y hold at least 256 values below q. -/
def Long (y : Bytes) : Prop := ∀ p, y = Tables.entryBytes p → 256 ≤ (taken (entryOut p)).length
/-- The tables hold the standard functions at each input, except that SHAKE128 is left free where Long fails. Their matrix
is the game's ExpandA on the first 1,344 bytes of SHAKE128, which reads a missing value as 0. -/
structure Standard (X : Tables) : Prop where
  hash : ∀ y, HashAt X y
  g : ∀ s y, GAt X s y
  prf : ∀ k s y, PrfAt X k s y
  h : ∀ y, X.shake256 y = shake256 y
  a : ∀ y, Long y → X.shake128 y = shake128 y
  matrix : ∀ rho, X.ora (.a rho) = Tables.ev entryOut (expandA call rho)
/-- The outside class has an instance. Each instance has one with standard tables and the same ML-KEM, test of keys,
alignment and reductions mod P. -/
def HasStandard : Prop := Nonempty Rust.Ext ∧ ∀ X : Rust.Ext, ∃ Y : Rust.Ext, Standard Y.toTables ∧
  Y.K = X.K ∧ Y.valid = X.valid ∧ Y.align = X.align ∧ Y.heldTimes = X.heldTimes ∧ Y.heldLeast = X.heldLeast
/-- On the host's next 64 bytes, its hedge and its count moved up to the purpose, the translated seeded gives the stream
that the model of Line::fresh gives at that purpose. The line has a host, no answer to replay and no stop, and the
read succeeds. The hedge has fewer than 2^61 bytes, and the table holds cSHAKE256 at that input. -/
def Sourced : Prop := ∀ (_ : Rust.Ext) (l : Line) (h : Host) (new hedge : Slice U8) (calls purpose : U64),
  l.past = [] → l.host = some h → l.stopped = false → h.Gives → bytes new.val = .ofFn (h.tape 0) → bytes hedge.val = h.hedge →
  calls.val = (h.aim purpose.val).calls → Fits hedge.val →
  GAt ‹Rust.Ext›.toTables (_root_.MoulinMajority.label "source") (encode [.ofFn (h.tape 0), h.hedge, _root_.MoulinMajority.le 8 calls.val]) →
  seeded new hedge calls ⦃ s => Formed s ∧ link.line.Line.fresh l purpose = ok (.Ok (Keccak.read s), (l.fresh purpose.val).2) ⦄

/-- In the main translation, each model of a call that hashes gives the answer of the game's oracle on the label and the
parts. The translated hash_long hashes longParts. The translated Four::new and Four::of join at most four unread
streams, and a lane with no stream gives SHAKE256 of the empty input. -/
structure Oracles (X : Rust.Ext) : Prop where
  plain : ∀ l s p, Spells l s → moulin_majority_full.hash.hash l p = ok (arr 64#usize (X.hashOf s (parts p.val)))
  vectors : ∀ l s p, Spells l s → moulin_majority_full.hash.hash_owned l p = ok (arr 64#usize (X.hashOf s (owned p.val)))
  joined : ∀ l s y p, Spells l s → bytes y.val = encode p → moulin_majority_full.hash.hash_encoded l y = ok (arr 64#usize (X.hashOf s p))
  long : ∀ l s y, Spells l s → hash.hash_long l y = ok (arr 64#usize (X.hashOf s (X.longParts (bytes y.val))))
  g : ∀ l s p, Spells l s → moulin_majority_full.hash.g l p ⦃ r => Opens r (X.gOf s (parts p.val)) ⦄
  under : ∀ k l s p, Spells l s → moulin_majority_full.hash.g_under k l p ⦃ r => Opens r (X.gOf s (bytes k.val :: parts p.val)) ⦄
  prf : ∀ k l s p, Spells l s → moulin_majority_full.hash.prf k l p ⦃ r => Opens r (X.prfOf (bytes k.val) s (parts p.val)) ⦄
  shake : ∀ p, moulin_majority_full.hash.shake 136#usize p ⦃ r => StreamIs r (X.shake256 (parts p.val).flatten) ⦄ ∧
    moulin_majority_full.hash.shake 168#usize p ⦃ r => StreamIs r (X.shake128 (parts p.val).flatten) ⦄
  four : ∀ (v : Std.Array moulin_majority_full.hash.Stream 4#usize) (t : ℕ → Xof), (∀ l (h : l < v.val.length), Unread v.val[l] (t l)) →
    hash.Four.new v ⦃ f => FourIs f t ⦄
  fewer : ∀ (v : alloc.vec.Vec moulin_majority_full.hash.Stream) (t : ℕ → Xof), v.val.length ≤ 4 → (∀ l (h : l < v.val.length), Unread v.val[l] (t l)) →
    hash.Four.of v ⦃ f => FourIs f fun l => if l < v.val.length then t l else X.shake256 [] ⦄

/-- encode and encode_owned write the game's encode, on parts below 2^61 bytes whose capacity fits a word. The three
decoders meet Decodes, spans_as for lengths below 2^61 whose encoded total fits a word. Span::of gives the part, and
digest takes exactly the parts of 64 bytes. -/
structure Encodings : Prop where
  plain : ∀ p, ShortParts (parts p.val) → roomOf (parts p.val) ≤ Usize.max →
    hash.encode p ⦃ r => bytes (alloc.vec.Vec.val r) = encode (parts p.val) ⦄
  vectors : ∀ p, ShortParts (owned p.val) → roomOf (owned p.val) ≤ Usize.max →
    hash.encode_owned p ⦃ r => bytes (alloc.vec.Vec.val r) = encode (owned p.val) ⦄
  most : ∀ b most, hash.spans_most b most ⦃ r => Decodes (·.length ≤ most.val) (bytes b.val) r ⦄
  count : ∀ b count, hash.spans b count ⦃ r => Decodes (·.length = count.val) (bytes b.val) r ⦄
  lengths : ∀ b (l : Slice Usize), (∀ n ∈ nats l.val, n < 2 ^ 61) → Code.total (nats l.val) ≤ Usize.max →
    hash.spans_as b l ⦃ r => Decodes (·.map List.length = nats l.val) (bytes b.val) r ⦄
  /-- On fewer than 2^61 bytes, a decoder finds the parts that the game's decodeParts finds, if they meet P, and else none. -/
  game : ∀ P y r, Decodes P y r → y.length < 2 ^ 61 →
    r.elim (∀ p, decodeParts y = some p → ¬ P p) fun l => ∃ p, decodeParts y = some p ∧ P p ∧ Parts y l.val p
  part : ∀ a b s, SpanIs (bytes b.val) a s → hash.Span.of a b ⦃ r => bytes r.val = s ⦄
  digest : ∀ s, hash.digest s ⦃ r => r.elim (s.val.length ≠ 64) fun a => a.val = s.val ⦄

/-- A sample of a draw mod m has 3 or 6 bytes. -/
def SampleSize (m : ℕ) : Prop := (m.log2 + 8) / 8 = 3 ∨ (m.log2 + 8) / 8 = 6
/-- In the main translation, a stream gives its bytes in order, and the draws give the game's values where no stream is
spent. Where one is spent the call does not return, since the model of spend does not, so what the code gives then is
left out. -/
structure Draws (X : Rust.Ext) : Prop where
  opens : ∀ s g, Opens s g → ReadsAt s g 0
  fill : ∀ s t out, StreamIs s t → moulin_majority_full.hash.Stream.fill s out ⦃ r =>
    Rust.bytes r.2.val = t.first out.val.length ∧ StreamIs r.1 (t.past out.val.length) ⦄
  bytes : ∀ N s t, StreamIs s t → moulin_majority_full.hash.Stream.bytes N s ⦃ r => Rust.bytes r.1.val = t.first N.val ∧ StreamIs r.2 (t.past N.val) ⦄
  read : ∀ (t : Xof) g start n, t.Reads g start → start + n ≤ 2 ^ 25 → t.first n = g.read start n ∧ (t.past n).Reads g (start + n)
  words : ∀ f t out, FourIs f t → moulin_majority_full.hash.Four.words f out ⦃ r =>
    FourIs r.1 (fun l => (t l).past (8 * (out.val.length / 4))) ∧ r.2.val.length = out.val.length ∧
      ∀ j < out.val.length, r.2.val[j]!.val = if j < 4 * (out.val.length / 4) then wordOfFour t j else out.val[j]!.val ⦄
  /-- draw gives the first sample that the game keeps, and the stream goes on after it. The bits and bytes of a sample are
  those of the modulus, and 1,026 samples lie within the 2^25 bytes of the stream. -/
  draw : ∀ N s g start (m : U64) (bits : U32), ReadsAt s g start → bits.val = m.val.log2 + 1 → N.val = (bits.val + 7) / 8 →
    start + N.val * 1026 ≤ 2 ^ 25 → (¬ g.Unspent' m.val start 1 → hash.Stream.draw N s m bits = div) ∧
    (g.Unspent' m.val start 1 → hash.Stream.draw N s m bits ⦃ r => r.1.val = ((g.kept m.val start).headD 0).1 ∧
      ReadsAt r.2 g (start + N.val * (((g.kept m.val start).headD 0).2 + 1)) ⦄)
  /-- value gives the first sample below the modulus, if there is one among the first usize::MAX samples. -/
  value : ∀ {F} {I : field.Scalar F} {m} (L : Laws I m) s t, SampleSize m → StreamIs s t →
    ∀ e : ∃ i, t.word (m.log2 + 1) ((m.log2 + 8) / 8) i < m, Nat.find e < Usize.max → hash.Stream.value I s ⦃ r =>
      L.good r.1 ∧ L.val r.1 = (t.word (m.log2 + 1) ((m.log2 + 8) / 8) (Nat.find e) : ZMod m) ∧
        StreamIs r.2 (t.past ((m.log2 + 8) / 8 * (Nat.find e + 1))) ⦄
  /-- draws_into adds drawnAt at each place, for at most four unread streams and at most 2^21 values from each, whose
  places lie within the slice. -/
  into : ∀ {F} {I : field.Scalar F} {m} (L : Laws I m) (streams : alloc.vec.Vec moulin_majority_full.hash.Stream) (count : Usize) (into : Slice F)
    (starts : Slice Usize) (adds : Slice Bool) (g : ℕ → _root_.MoulinMajority.Stream), SampleSize m → streams.val.length ≤ 4 → count.val ≤ 2 ^ 21 →
    (∀ l (h : l < streams.val.length), Opens streams.val[l] (g l)) → (∀ x ∈ into.val, L.good x) →
    streams.val.length ≤ starts.val.length → streams.val.length ≤ adds.val.length →
    (∀ l < streams.val.length, starts.val[l]!.val + count.val ≤ into.val.length) →
    ((∃ l < streams.val.length, ¬ (g l).Unspent' m 0 count.val) → hash.draws_into I streams count into starts adds = div) ∧
    ((∀ l < streams.val.length, (g l).Unspent' m 0 count.val) → hash.draws_into I streams count into starts adds ⦃ r =>
      r.val.length = into.val.length ∧ (∀ x ∈ r.val, L.good x) ∧ ∀ i < into.val.length, (r.val.map L.val).getD i 0 =
        (into.val.map L.val).getD i 0 + drawnAt m streams.val.length count.val g (starts.val[·]!.val) (adds.val[·]!) i ⦄)
end Refine.MoulinMajorityFull.Base
