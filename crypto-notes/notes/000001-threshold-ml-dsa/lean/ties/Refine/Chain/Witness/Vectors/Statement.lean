import Refine.Chain.Statement
import Refine.Chain.Witness.Vectors.Inputs
/-!
# The translated client on the test vectors

Each claim on a call is stated of the translated crate chain-core on byte strings, with its own translated hashes and
check of signatures (realExt): cSHAKE256 and ML-DSA-65 Verify of the crate mldsa, down to Keccak-p. The proofs carry
each call to the definitions of FIPS 204 and SP 800-185 by the refinement, and Lean's kernel evaluates these. Epochs
hold ten heights.

Walk follows a client from genesis across the turn at height 9 to a header of the next term. Refused plants changes in
these calls. Further adds a step on attestations and evidence of a double vote. Pinned and Made tie the strings to the
file of vectors, by its digests and by its seeds. Lean does not read the file: Data.lean copies 23 of its 43 values,
and test/lists-vectors.sh compares them. The file holds no signature on header 10 and no nullify vote on view 12, so
Made alone fixes these, and the list of two attestations of header 9 is cut from the list of three.

All are single runs, which show that the calls can pass and can refuse under the real primitives. They say nothing on
security, and they do not try each test of the crate, which Refine.Chain.refines covers on all inputs. Committees have
four members throughout, no header of term a is taken by a step, and evidence passes on one kind of conflict, in epoch 0.
-/
namespace Refine.Chain.Witness.Vectors
open Aeneas Aeneas.Std Result chain_core Refine.Chain
open Fips204 (Bytes real)
open _root_.Consensus (be)

attribute [local instance] realExt

/-! ## The calls, on bytes -/

/-- The slice that holds the bytes. The call fails if they are too many. -/
def slice (x : Bytes) : Result (Slice U8) := do
  let v ← Rust.vec x
  ok v.deref
/-- The header that the bytes encode. The call fails if they encode none. -/
def read (x : Bytes) : Result header.Header := do
  let s ← slice x
  let r ← header.Header.decode s
  match r with
  | some h => ok h
  | none => fail .panic
def start (h K : Bytes) : Result (Option client.Client) := do
  let h ← read h
  let K ← slice K
  client.Client.start 10#u64 h K
def finalized (c : client.Client) (h : Bytes) (view parent : U64) (l : Bytes) : Result Bool := do
  let h ← read h
  let l ← slice l
  c.finalized h view parent l
def attested (c : client.Client) (h : Bytes) (count : Usize) (l : Bytes) : Result Bool := do
  let h ← read h
  let l ← slice l
  c.attested h count l
def step (c : client.Client) (h : Bytes) (view parent : U64) (l : Bytes) : Result (Bool × client.Client) := do
  let h ← read h
  let l ← slice l
  c.step h view parent l
def turn (c : client.Client) (h l K : Bytes) : Result (Bool × client.Client) := do
  let h ← read h
  let l ← slice l
  let K ← slice K
  c.turn h l K

/-! ## The walk -/

/-- The client c has reached the height n and holds the domain d. -/
def At (c : client.Client) (n : ℕ) (d : Bytes) : Prop := c.height.val = n ∧ Rust.bytes c.domain.val = d

/-- The client a starts on genesis, b has entered term b, and c has taken header 10. -/
structure Walked (a b c : client.Client) : Prop where
  started : start header0 committeeA = ok (some a) ∧ At a 0 digest0
  /-- Three finalize votes pass for header 9, and so do two attestations, which is f + 1. -/
  final : finalized a header9 12#u64 11#u64 final9 = ok true
  told : attested a header9 2#usize (listOf 0x03 [attest9By0, attest9By1]) = ok true
  turned : turn a header9 attest9 committeeB = ok (true, b) ∧ At b 9 digest9
  stepped : step b header10 1#u64 0#u64 final10 = ok (true, c) ∧ At c 10 digest9

/-- **The walk.** The client starts on genesis, accepts header 9, enters the next term and takes header 10. -/
def Walk : Prop := ∃ a b c, Walked a b c

/-! ## Planted changes -/

/-- Each call is a call of the walk with a planted change. The client refuses it, and stays as it was. -/
structure Refuses (a b c : client.Client) : Prop where
  /-- Another committee, one byte of a key, one more byte, and a header that names no committee. -/
  committee : start header0 committeeB = ok none
  key : start header0 (bump 100 committeeA) = ok none
  longer : start header0 (committeeA ++ [0]) = ok none
  plain : start header10 committeeA = ok none
  /-- Another view, another parent view, the last byte of the header, and one byte of the first or last signature. -/
  view : finalized a header9 13#u64 11#u64 final9 = ok false
  parent : finalized a header9 12#u64 10#u64 final9 = ok false
  body : finalized a (bump 199 header9) 12#u64 11#u64 final9 = ok false
  first : finalized a header9 12#u64 11#u64 (listOf 0x0d [bump 100 final9By0, final9By2, final9By3]) = ok false
  vote : finalized a header9 12#u64 11#u64 (listOf 0x0d [final9By0, final9By2, bump 100 final9By3]) = ok false
  /-- With the three signatures unchanged, the bitmap names member 1 for member 2, no member, two members, a fifth
  member for member 3, a fifth or an eighth member as well, and all four members. -/
  member : finalized a header9 12#u64 11#u64 (listOf 0x0b [final9By0, final9By2, final9By3]) = ok false
  nobody : finalized a header9 12#u64 11#u64 (listOf 0x00 [final9By0, final9By2, final9By3]) = ok false
  fewer : finalized a header9 12#u64 11#u64 (listOf 0x05 [final9By0, final9By2, final9By3]) = ok false
  beyond : finalized a header9 12#u64 11#u64 (listOf 0x15 [final9By0, final9By2, final9By3]) = ok false
  padded : finalized a header9 12#u64 11#u64 (listOf 0x1d [final9By0, final9By2, final9By3]) = ok false
  high : finalized a header9 12#u64 11#u64 (listOf 0x8d [final9By0, final9By2, final9By3]) = ok false
  all : finalized a header9 12#u64 11#u64 (listOf 0x0f [final9By0, final9By2, final9By3]) = ok false
  /-- The list counts five members, or has one more byte. -/
  size : finalized a header9 12#u64 11#u64 (bump 1 final9) = ok false
  trailing : finalized a header9 12#u64 11#u64 (final9 ++ [0]) = ok false
  /-- A list of two votes, where the quorum is three, and a list of one attestation, which is f. -/
  short : finalized a header9 12#u64 11#u64 (listOf 0x05 [final9By0, final9By2]) = ok false
  few : attested a header9 1#usize (listOf 0x01 [attest9By0]) = ok false
  /-- Attestations in the place of votes, and votes in the place of attestations. -/
  claims : finalized a header9 12#u64 11#u64 attest9 = ok false
  votes : turn a header9 final9 committeeB = ok (false, a)
  /-- A turn with one byte of the last signature changed, with no signer named, on f + 1 attestations, with another
  committee, and taken as a step. -/
  claim : turn a header9 (listOf 0x07 [attest9By0, attest9By1, bump 100 attest9By2]) committeeB = ok (false, a)
  unsigned : turn a header9 (listOf 0x00 [attest9By0, attest9By1, attest9By2]) committeeB = ok (false, a)
  thin : turn a header9 (listOf 0x03 [attest9By0, attest9By1]) committeeB = ok (false, a)
  next : turn a header9 attest9 committeeA = ok (false, a)
  climb : step a header9 12#u64 11#u64 final9 = ok (false, a)
  /-- A header of the next term before the turn, on the list of term b, and on votes and attestations that members of
  term a signed under their own domain (Made). The header's domain alone refuses the last two. -/
  early : step a header10 1#u64 0#u64 final10 = ok (false, a)
  stray : step a header10 1#u64 0#u64 (listOf 0x07 [stray0, stray1, stray2]) = ok (false, a)
  strayed : attested a header10 2#usize (listOf 0x05 [strayClaim0, strayClaim2]) = ok false
  /-- After the turn: a list of the old term, one byte of a signature, and the same header twice. -/
  late : finalized b header9 12#u64 11#u64 final9 = ok false
  later : step b header10 1#u64 0#u64 (listOf 0x0e [final10By3, final10By4, bump 100 final10By5]) = ok (false, b)
  twice : step c header10 1#u64 0#u64 final10 = ok (false, c)

/-- **Control.** The clients of the walk refuse each planted change. -/
def Refused : Prop := ∃ a b c, Walked a b c ∧ Refuses a b c

/-! ## A step on attestations, and evidence -/

def stepAttested (c : client.Client) (h : Bytes) (count : Usize) (l : Bytes) : Result (Bool × client.Client) := do
  let h ← read h
  let l ← slice l
  c.step_attested h count l
/-- The test of evidence against the member at place j of the client's term, on a nullify vote for a view of epoch 0
and the finalize vote for header 9. -/
def accuses (c : client.Client) (j : Usize) (view : U64) (sig sig' : Bytes) : Result Bool := do
  let sig ← slice sig
  let sig' ← slice sig'
  let d ← Rust.vec digest9
  evidence.check c.committee c.domain j (.Nullify 0#u64 view) sig (.Finalize ⟨0#u64, 12#u64, 11#u64, d⟩) sig'
/-- The same test on the finalize vote for header 9, shown twice. -/
def repeats (c : client.Client) (j : Usize) (sig : Bytes) : Result Bool := do
  let sig ← slice sig
  let d ← Rust.vec digest9
  let s := vote.Subject.Finalize ⟨0#u64, 12#u64, 11#u64, d⟩
  evidence.check c.committee c.domain j s sig s sig

structure Also (a b : client.Client) : Prop where
  /-- Two attestations of header 10 move the client of term b. -/
  climbs : ∃ c, stepAttested b header10 2#usize attest10 = ok (true, c) ∧ At c 10 digest9
  /-- One attestation does not, nor does a changed byte, and a turn is refused on good attestations. -/
  one : stepAttested b header10 1#usize (listOf 0x02 [attest10By3]) = ok (false, b)
  changed : stepAttested b header10 2#usize (listOf 0x06 [attest10By3, bump 100 attest10By4]) = ok (false, b)
  turn : stepAttested a header9 3#usize attest9 = ok (false, a)
  /-- Member 2 votes to skip view 12 and to finalize in it, which is evidence. -/
  caught : accuses a 2#usize 12#u64 skip12By2 final9By2 = ok true
  /-- Its vote to skip view 11 is no evidence, under its own view or under view 12. Nor is a changed byte in either
  signature or one vote shown twice, and the two signatures accuse no other member and no place beyond the committee. -/
  apart : accuses a 2#usize 11#u64 skip11By2 final9By2 = ok false
  moved : accuses a 2#usize 12#u64 skip11By2 final9By2 = ok false
  byte : accuses a 2#usize 12#u64 (bump 100 skip12By2) final9By2 = ok false
  second : accuses a 2#usize 12#u64 skip12By2 (bump 100 final9By2) = ok false
  again : repeats a 2#usize final9By2 = ok false
  member : accuses a 1#usize 12#u64 skip12By2 final9By2 = ok false
  outside : accuses a 4#usize 12#u64 skip12By2 final9By2 = ok false

/-- **Further calls** on the clients of the walk, with their controls. -/
def Further : Prop := ∃ a b c, Walked a b c ∧ Also a b

/-! ## The strings are those of the file -/

/-- Values that the file holds: the first 32 bytes of SHAKE256 on committee a, on both lists for header 9 and on
the nullify vote for view 11, the digests of committee b and of the headers, three messages of member 2, and each
identity as the hash of the member's number in eight bytes. -/
def Pinned : Prop :=
  real.h committeeA 32 = sumA ∧ real.h final9 32 = sumFinal9 ∧ real.h attest9 32 = sumAttest9 ∧
  real.h skip11By2 32 = sumNullify ∧
  labelled "simplex-lists/committee" committeeB = digestB ∧ labelled "simplex-lists/header" header0 = digest0 ∧
  labelled "simplex-lists/header" header9 = digest9 ∧ labelled "simplex-lists/header" header10 = digest10 ∧
  signed digest0 2 vote9 = finalizeText ∧ signed digest0 2 claim9 = attestText ∧
  signed digest0 2 (.nullify 0 11) = nullifyText ∧
  [id0, id1, id2, id3, id4, id5] = [0, 1, 2, 3, 4, 5].map fun i => labelled "simplex-lists/identity" (be 8 i)

/-- The translated keygen of ML-DSA-65, which writes into buffers of zeros. -/
def keygen (seed : Bytes) : Result (Bool × Slice U8 × Slice U8) := do
  let pk ← slice (.replicate 1952 0)
  let sk ← slice (.replicate 4032 0)
  mldsa.sign.keygen .MlDsa65 (Rust.arr 32#usize (Rust.fix _ seed)) pk sk
/-- The translated sign in its deterministic form, with the empty context string. -/
def sign (sk : Slice U8) (M : Bytes) : Result (Bool × Slice U8) := do
  let ctx ← slice []
  let M ← slice M
  let sig ← slice (.replicate 3309 0)
  mldsa.sign.sign .MlDsa65 sk ctx M (Array.repeat 32#usize 0#u8) sig
/-- On the seed, keygen writes the public key, and sign writes each listed signature on its message. -/
def Makes (seed key : Bytes) (signs : List (Bytes × Bytes)) : Prop :=
  ∃ pk sk, keygen seed = ok (true, pk, sk) ∧ Rust.bytes pk.val = key ∧
    ∀ x ∈ signs, ∃ sig, sign sk x.1 = ok (true, sig) ∧ Rust.bytes sig.val = x.2

/-- All eight keys and all eighteen signatures come from the seeds of the file. -/
def Made : Prop :=
  Makes seedA0 keyA0 [(signed digest0 0 vote9, final9By0), (signed digest0 0 claim9, attest9By0),
    (signed digest0 0 vote10, stray0), (signed digest0 0 claim10, strayClaim0)] ∧
  Makes seedA1 keyA1 [(signed digest0 1 claim9, attest9By1), (signed digest0 1 vote10, stray1)] ∧
  Makes seedA2 keyA2 [(signed digest0 2 vote9, final9By2), (signed digest0 2 claim9, attest9By2),
    (signed digest0 2 (.nullify 0 11), skip11By2), (signed digest0 2 (.nullify 0 12), skip12By2),
    (signed digest0 2 vote10, stray2), (signed digest0 2 claim10, strayClaim2)] ∧
  Makes seedA3 keyA3 [(signed digest0 3 vote9, final9By3)] ∧
  Makes seedB2 keyB2 [] ∧
  Makes seedB3 keyB3 [(signed digest9 1 vote10, final10By3), (signed digest9 1 claim10, attest10By3)] ∧
  Makes seedB4 keyB4 [(signed digest9 2 vote10, final10By4), (signed digest9 2 claim10, attest10By4)] ∧
  Makes seedB5 keyB5 [(signed digest9 3 vote10, final10By5)]

end Refine.Chain.Witness.Vectors
