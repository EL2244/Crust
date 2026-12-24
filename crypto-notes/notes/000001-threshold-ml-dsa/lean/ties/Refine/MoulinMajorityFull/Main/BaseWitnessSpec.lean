import Refine.MoulinMajorityFull.Main.BaseHash
import Refine.MoulinMajorityFull.Proof.FipsPure
import Refine.MoulinMajorityFull.Proof.FipsSig
import Refine.MoulinMajorityFull.Proof.FipsSpec
import Rust.MoulinMajorityFull.Funs.Fips
/-! # Inputs that meet the premises of the claims on hash.rs and fips.rs

These show that the premises can be met, that some inputs fail them, and that the definitions of the hashes give known
answers. The accepted signature is at tables that are not the standard functions. -/
open Common
open _root_.Rust MoulinMajority moulin_majority_full_hash
noncomputable section
namespace Refine.MoulinMajorityFull.Base
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games moulin_majority_full Finset Refine.MoulinMajorityFull.Keccak

/-- Each string of at most 200 characters has a Rust label that spells it and is short enough. -/
def NamesMet : Prop := ∀ s : String, s.toList.length ≤ 200 → ∃ l, Spells l s ∧ Named l
/-- The next read of the source succeeds at some host, with a hedge of 64 bytes and a count below 2^64. -/
def SourceMet : Prop := ∃ h : Host, h.Gives ∧ h.hedge.length = 64 ∧ h.calls < 2 ^ 64
/-- The translated SHAKE256 of no parts opens a formed stream, and join takes it to a formed value. -/
def FormedMet : Prop := ∀ _ : Rust.Ext, ∃ p s v f, p.val = [] ∧ moulin_majority_full_hash.hash.shake 136#usize p = ok s ∧ Formed s ∧
  s.sponge.at.val = 136 ∧ v.val = [s] ∧ moulin_majority_full_hash.hash.Four.join v = ok f ∧ FourFormed f
/-- The first 8 bytes of five known answers: SHA3-512, SHAKE128 and SHAKE256 on the empty string, NIST's third sample of
cSHAKE and its fourth sample of KMACXOF. -/
def Answers : Prop := (List.ofFn (sha3 [])).take 8 = [0xa6, 0x9f, 0x73, 0xcc, 0xa2, 0x3a, 0x9a, 0xc5] ∧
  (shake128 []).first 8 = [0x7f, 0x9c, 0x2b, 0xa4, 0xe8, 0x8f, 0x82, 0x7d] ∧
  (shake256 []).first 8 = [0x46, 0xb9, 0xdd, 0x2b, 0x0b, 0xa8, 0x8d, 0x13] ∧
  (cshake256 [] (text "Email Signature") [0, 1, 2, 3]).first 8 = [0xd0, 0x08, 0x82, 0x8e, 0x2b, 0x80, 0xac, 0x9d] ∧
  (kmacxof256 ((List.range 32).map fun i => .ofNat 256 (0x40 + i)) [0, 1, 2, 3] (text "My Tagged Application")).first 8 =
    [0x17, 0x55, 0x13, 0x3f, 0x15, 0x34, 0x75, 0x2a]
/-- The first 1,344 bytes of SHAKE128 serve ExpandA at the 30 inputs of ρ = 0. -/
def LongMet : Prop := ∀ r s, Long (Tables.entryBytes (0, r, s))
/-- SHAKE256 of 48 zero bytes serves SampleInBall, and 256 bytes of value 255 do not. -/
def FullMet : Prop := (Fips.Full fun i => shake256 (List.replicate 48 0) i) ∧ ¬ Fips.Full fun _ => 255
/-- Both moduli, q and P, have samples of 3 or 6 bytes. -/
def SampleSizeMet : Prop := SampleSize q ∧ SampleSize Moulin.P
/-- A stream of zeros is never spent, and a stream of bytes 255 is spent by one draw mod q. -/
def SpentMet : Prop := (∀ m count, 0 < m → Stream.Unspent' 0 m 0 count) ∧ ¬ Stream.Unspent' (fun _ => 255) q 0 1
/-- The stream of three bytes 255, the byte 5, and zeros. -/
def five : _root_.MoulinMajority.Stream := fun i => if i.val < 3 then 255 else if i.val = 3 then 5 else 0
/-- On five, draw refuses the first sample mod q and gives the second, which is 5, after six bytes. draws_into subtracts
it from 0 and gives q - 5. -/
def DrawsMet : Prop := ∀ _ : Rust.Ext, ∃ s s', Opens s five ∧ five.Unspent' q 0 1 ∧
  hash.Stream.draw 3#usize s 8380417#u64 23#u32 = ok (5#u64, s') ∧ ReadsAt s' five 6 ∧
  ∃ v into starts adds r, v.val = [s] ∧ into.val = [0#u32] ∧ starts.val = [0#usize] ∧ adds.val = [false] ∧
    hash.draws_into field.Fq.Insts.Moulin_majority_fullFieldScalar v 1#usize into starts adds = ok r ∧ r.val = [8380412#u32]
/-- The three decoders find a part of one byte and an empty part, and refuse other counts and lengths. spans_most refuses
a length that is written with a leading zero. -/
def SpansMet : Prop := ∃ b b' l l' : Slice _, bytes b.val = [1, 8, 7, 1, 0] ∧ bytes b'.val = [2, 0, 8, 7] ∧ nats l.val = [1, 0] ∧
  nats l'.val = [0, 1] ∧ (∀ r ∈ [hash.spans b 2#usize, hash.spans_most b 3#usize, hash.spans_as b l],
    ∃ v, r = ok (some v) ∧ Parts (bytes b.val) v.val [[7], []]) ∧
  ∀ r ∈ [hash.spans b 3#usize, hash.spans_most b 1#usize, hash.spans_as b l', hash.spans_most b' 3#usize], r = ok none
/-- At some tables whose H always serves SampleInBall, a key from expand and new gives a signature with one hint, and
signature gives none under another c~. For each message, verifies accepts that signature and refuses some other bytes
that decode, so these tables are no hash; the proof takes tables of zeros. -/
def SignsMet : Prop := ∃ (X : Rust.Ext) (rho m t k A T mu c c' : _) (z w1 : Slice I64) (x : Vec 5 ℤ) (v : Vec 6 (ZMod 16))
  (sig : alloc.vec.Vec U8) (bad : Slice U8), fips.Matrix.expand rho = ok m ∧ fips.PublicKey.new m t = ok k ∧
  PublicKeyIs k (Rust.fixed 32 rho.val) A T ∧ (∀ y, Fips.Full (X.H y)) ∧ IntsAre z.val x ∧ (∀ i, |x i| ≤ 4190208) ∧
  (IntsAre w1.val fun i => (v i).val) ∧ fips.PublicKey.signature k mu c z w1 = ok (some sig) ∧
  (∃ s ∈ sigOf (bytes sig.val), #{i | s.h i} = 1) ∧ fips.PublicKey.signature k mu c' z w1 = ok none ∧
  (sigOf (bytes bad.val)).isSome ∧ ∀ M, fips.PublicKey.verifies k M sig.deref = ok true ∧ fips.PublicKey.verifies k M bad = ok false

/-- All of these hold. -/
structure Met : Prop where
  names : NamesMet ∧ SourceMet
  formed : FormedMet
  values : Answers ∧ LongMet ∧ FullMet
  draws : SampleSizeMet ∧ SpentMet ∧ DrawsMet
  spans : SpansMet
  signs : SignsMet
end Refine.MoulinMajorityFull.Base
