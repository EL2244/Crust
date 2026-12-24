import Consensus.Statement.Game
import Consensus.Statement.Standard
import Rust.Chain.Funs
import Rust.ChainHash.Funs
import Refine.Mldsa.Abs
import Refine.Mldsa.Statement.Listed
import Rust.Std.Bytes

/-!
# The crate chain-core refines the model of lists of votes

The first part reads Rust values as values of Consensus.Statement. The translation leaves the hashes and the check of a
signature opaque, and Agrees says what they must do for a suite of the model. Claim then says that, for all such
functions, each other public function of the crate returns the value that the model defines. Real says that the
code's own hashes and check are such functions, for the suite of cSHAKE256 and ML-DSA-65 with the test on listed keys. Game.lean plays the model's
game with the code.

In f x ⦃ r => P r ⦄ the call f x returns some r for which P r holds, so it neither panics nor overflows. This is said
of the translated code: the compiler, Charon, Aeneas and the models of Rust's library in Rust/Std are trusted, and
allocation succeeds. No claim depends on whether
usize has 32 or 64 bits. A call that changes a client returns the reply r.1 and the new client r.2. Calls that read
incoming bytes take any bytes, except that a payload or body must stay 90 bytes below usize::MAX. Helpers that leave a
duty to the caller, such as a checked length or a committee of at least one member, take that duty as a premise.
Formed and InTerm hold of each committee and client that the crate's calls return, and Rust's private fields keep
other code from breaking them.

The model fixes no encoding of lists, no bodies of kinds above 3, no labels on turns and no use of the hashes of data
and of identity keys, so these are defined here. The client asks for exact counts of signatures where the model asks
for at least as many. Simplex's own rule on views has no Rust in this crate, and the derived Clone has no claim.
-/

namespace Refine.Chain

open Aeneas Aeneas.Std Aeneas.Std.WP Classical chain_core
open _root_.Consensus (Suite Header Term Member Cert Subject Proposal Setting Link ascii be faults quorum digest
  message Passes Evidence Conflict Follows IsLast epochOf standard)

/-! ## Rust values as model values -/

/-- A digest. -/
def dig (a : Array Std.U8 48#usize) : _root_.Consensus.Digest := ⟨Rust.bytes a.val, by simp⟩
/-- A 64-bit word. -/
def num (x : Std.U64) : _root_.Consensus.U64 := ⟨x.val, by scalar_tac⟩
def toHeader (h : header.Header) : Header := ⟨num h.height, dig h.parent, dig h.domain, dig h.next, dig h.body⟩
def toMember (m : committee.Member) : Member := ⟨dig m.id, Rust.bytes m.key.val⟩
def toCommittee (K : committee.Committee) : _root_.Consensus.Committee := K.members.val.map toMember
def toProposal (p : vote.Proposal) : Proposal := ⟨num p.epoch, num p.view, num p.parent, Rust.bytes p.payload.val⟩
def toSubject : vote.Subject → Subject
  | .Notarize p => .notarize (toProposal p)
  | .Nullify e v => .nullify (num e) (num v)
  | .Finalize p => .finalize (toProposal p)
/-- The bytes of the payload of a subject, none for a nullify vote. -/
def payloadLength : vote.Subject → ℕ
  | .Notarize p | .Finalize p => p.payload.val.length
  | .Nullify .. => 0

/-- There are 1 to 1,024 members with distinct identities, as Committee::new and Committee::decode ensure. -/
def Formed (ms : List committee.Member) : Prop :=
  1 ≤ ms.length ∧ ms.length ≤ 1024 ∧ (ms.map fun m => dig m.id).Nodup

/-- The Rust client c holds the term T and the length L of an epoch, and the newest header that it has taken has the
height top. -/
def InTerm (S : Suite) (c : client.Client) (L : ℕ) (T : Term) (top : ℕ) : Prop :=
  c.length.val = L ∧ 2 ≤ L ∧ c.height.val = top ∧ dig c.domain = T.domain S ∧
    toCommittee c.committee = T.seats ∧ Formed c.committee.members.val ∧ T.Fits S

/-! ## The opaque functions -/

/-- Each hash is the suite's hash under its label. The check of a signature is the suite's verify on the message with
the two bytes that FIPS 204 puts before it under the empty context string. All of them return on every input. Keys
have 1,952 bytes. -/
structure Agrees (S : Suite) [Ext] : Prop where
  header : ∀ d : Slice Std.U8,
    hash.header d ⦃ r => dig r = S.hash (ascii "simplex-lists/header") (Rust.bytes d.val) ⦄
  committee : ∀ d : Slice Std.U8,
    hash.committee d ⦃ r => dig r = S.hash (ascii "simplex-lists/committee") (Rust.bytes d.val) ⦄
  data : ∀ d : Slice Std.U8, hash.data d ⦃ r => dig r = S.hash (ascii "simplex-lists/data") (Rust.bytes d.val) ⦄
  verify : ∀ pk m sig : Slice Std.U8,
    ext.verify pk m sig ⦃ b => b = S.verify (Rust.bytes pk.val) (0 :: 0 :: Rust.bytes m.val) (Rust.bytes sig.val) ⦄
  keyLen : S.keyLen = 1952

/-! ## Lists of signatures -/

/-- The bitmap of the members in who among n, padded with zeros to whole bytes. Member i is bit i mod 8 of byte
i / 8. -/
def bitmap (n : ℕ) (who : List ℕ) : Common.Bytes :=
  List.ofFn fun k : Fin ((n + 7) / 8) => .ofNat _ (∑ b ∈ Finset.range 8, if 8 * k.val + b ∈ who then 2 ^ b else 0)
/-- The bytes of a list over n members: n in two bytes, the bitmap of its signers, then its signatures in order. -/
def encodeList (n : ℕ) (c : Cert) : Common.Bytes := be 2 n ++ bitmap n (c.map (·.1)) ++ c.flatMap (·.2)
/-- The bytes l are a list of exactly count signatures over n members, and c is what it holds: signers that ascend
strictly and lie below n, each with a signature of 3,309 bytes. -/
def Listed (n count : ℕ) (l : Common.Bytes) (c : Cert) : Prop :=
  n ≤ 1024 ∧ c.length = count ∧ c.Pairwise (·.1 < ·.1) ∧ (∀ x ∈ c, x.1 < n ∧ x.2.length = 3309) ∧ l = encodeList n c
/-- The signature at place j of a list over n members. -/
def chunk (n j : ℕ) (l : Common.Bytes) : Common.Bytes := (l.drop (2 + (n + 7) / 8 + 3309 * j)).take 3309
/-- The signature sig verifies under the key of member i of K, on what that member signs for body under the domain d.
For a term's domain and a subject's body this is the model's Signs. -/
def SignedBy (S : Suite) (K : _root_.Consensus.Committee) (d : _root_.Consensus.Digest) (body : Common.Bytes) (i : ℕ)
    (sig : Common.Bytes) : Prop :=
  ∃ m, K[i]? = some m ∧ S.verify m.key (0 :: 0 :: (ascii "simplex-lists" ++ d.1 ++ be 4 i ++ body)) sig

/-- The list l holds exactly a quorum of finalize votes of the term T for the header h, proposed in view v on the
parent view u, and h belongs to T. -/
def Finalizes (S : Suite) (L : ℕ) (T : Term) (h : Header) (v u : _root_.Consensus.U64) (l : Common.Bytes) : Prop :=
  h.domain = T.domain S ∧ ∃ c, Listed T.size (quorum T.size) l c ∧
    Passes S T (.finalize ⟨.ofNat _ (epochOf L h.height), v, u, (digest S h).1⟩) c
/-- The list l holds exactly count statements of the term T that h is final, with count from f + 1 to the quorum,
and h belongs to T. -/
def Attests (S : Suite) (T : Term) (h : Header) (count : ℕ) (l : Common.Bytes) : Prop :=
  faults T.size < count ∧ count ≤ quorum T.size ∧ h.domain = T.domain S ∧
    ∃ c, Listed T.size count l c ∧ Passes S T (.attest h.height (digest S h).1) c

/-! ## The claims -/

/-- The bytes of a list determine what it holds. -/
def Encoding : Prop :=
  ∀ (n count : ℕ) (l : Common.Bytes) (c c' : Cert), Listed n count l c → Listed n count l c' → c = c'

/-- Fixed-width fields. -/
def Fields : Prop :=
  (∀ a b : Slice Std.U8, bytes.same a b ⦃ r => r = true ↔ a.val = b.val ⦄) ∧
  (∀ (out : alloc.vec.Vec Std.U8) (v : Std.U64), out.val.length + 8 ≤ Usize.max →
    bytes.put_u64 out v ⦃ o => Rust.bytes o.val = Rust.bytes out.val ++ be 8 v.val ⦄) ∧
  (∀ (input : Slice Std.U8) (pos : Std.Usize), pos.val + 8 ≤ input.val.length →
    bytes.get_u64 input pos ⦃ v => be 8 v.val = Rust.bytes ((input.val.drop pos.val).take 8) ⦄) ∧
  (∀ (out : alloc.vec.Vec Std.U8) (v : Std.Usize), out.val.length + 2 ≤ Usize.max →
    bytes.put_u16 out v ⦃ o => Rust.bytes o.val = Rust.bytes out.val ++ be 2 v.val ⦄) ∧
  (∀ input : Slice Std.U8, 2 ≤ input.val.length →
    bytes.get_u16 input ⦃ v => v.val < 2 ^ 16 ∧ be 2 v.val = Rust.bytes (input.val.take 2) ⦄) ∧
  ∀ (input : Slice Std.U8) (pos : Std.Usize), pos.val + 48 ≤ input.val.length →
    bytes.get_digest input pos ⦃ d => Rust.bytes d.val = Rust.bytes ((input.val.drop pos.val).take 48) ⦄

/-- What a vote key signs, as bytes, and the kinds that are reserved for other crates. -/
def Votes : Prop :=
  (∀ s, payloadLength s + 25 ≤ Usize.max → vote.body s ⦃ y => Rust.bytes y.val = (toSubject s).body ⦄) ∧
  (∀ (h : Std.U64) (d : Slice Std.U8), d.val.length + 9 ≤ Usize.max →
    vote.attestation h d ⦃ y => Rust.bytes y.val = (Subject.attest (num h) (Rust.bytes d.val)).body ⦄) ∧
  (∀ (h : Std.U64) (d : Slice Std.U8), d.val.length + 9 ≤ Usize.max →
    vote.item h d ⦃ y => Rust.bytes y.val = 4 :: be 8 h.val ++ Rust.bytes d.val ⦄) ∧
  (∀ k : Slice Std.U8, k.val.length + 1 ≤ Usize.max → vote.post k ⦃ y => Rust.bytes y.val = 5 :: Rust.bytes k.val ⦄) ∧
  (∀ c : Array Std.U8 48#usize, vote.change c ⦃ y => Rust.bytes y.val = 6 :: (dig c).1 ⦄) ∧
  (∀ c : Array Std.U8 48#usize, vote.ready c ⦃ y => Rust.bytes y.val = 7 :: (dig c).1 ⦄) ∧
  (∀ (d : Array Std.U8 48#usize) (i : Std.Usize) (body : Slice Std.U8), body.val.length + 65 ≤ Usize.max →
    vote.message d i body ⦃ y =>
      Rust.bytes y.val = ascii "simplex-lists" ++ (dig d).1 ++ be 4 i.val ++ Rust.bytes body.val ⦄) ∧
  vote.VOUCH.val = 8 ∧ vote.ENDORSE.val = 9 ∧ vote.ENROL.val = 10

/-- What a vote key signs, as the model's message. Messages of kinds above 3 are never shaped as votes, so the
model's call other covers them. -/
def Messages (S : Suite) : Prop :=
  (∀ (d : Array Std.U8 48#usize) (i : Std.Usize) (body : Slice Std.U8) (T : Term) (s : Subject),
    dig d = T.domain S → Rust.bytes body.val = s.body → body.val.length + 65 ≤ Usize.max →
    vote.message d i body ⦃ y => 0 :: 0 :: Rust.bytes y.val = message S T i.val s ⦄) ∧
  ∀ (d : _root_.Consensus.Digest) (i : ℕ) (k : Fin 256) (rest : Common.Bytes),
    3 < k → ¬ _root_.Consensus.VoteShaped (0 :: 0 :: (ascii "simplex-lists" ++ d.1 ++ be 4 i ++ k :: rest))

/-- Headers, the body digest of a labelled block, epochs and the test of a link. With the application's test valid,
follows is the model's Link. -/
def Headers (S : Suite) [Ext] : Prop :=
  (∀ h, header.Header.encode h ⦃ y => Rust.bytes y.val = (toHeader h).input ⦄) ∧
  (∀ input : Slice Std.U8, header.Header.decode input ⦃ r => (r.isSome ↔ input.val.length = 200) ∧
    ∀ h ∈ r, (toHeader h).input = Rust.bytes input.val ⦄) ∧
  (∀ h, header.Header.digest h ⦃ d => dig d = digest S (toHeader h) ⦄) ∧
  label.LABEL.val = 64 ∧ (∀ (l : Array Std.U8 64#usize) rest, label.body l rest ⦃ d =>
    dig d = S.hash (ascii "simplex-lists/data") (0 :: Rust.bytes l.val ++ (dig rest).1) ⦄) ∧
  (∀ h, header.Header.is_turn h ⦃ b => b = true ↔ (toHeader h).IsTurn ⦄) ∧
  (∀ L x : Std.U64, 1 ≤ L.val → header.epoch L x ⦃ e => e.val = epochOf L.val x.val ⦄) ∧
  (∀ L x : Std.U64, 1 ≤ L.val → header.is_last L x ⦃ b => b = true ↔ IsLast L.val x.val ⦄) ∧
  (∀ y, header.domain_after y ⦃ d =>
    dig d = if (toHeader y).IsTurn then digest S (toHeader y) else (toHeader y).domain ⦄) ∧
  ∀ (L : Std.U64) y x, header.follows L y x ⦃ b => (b = true ↔ 2 ≤ L.val ∧
    Follows S L.val (toHeader y) (toHeader x) ∧
    (toHeader x).domain = if (toHeader y).IsTurn then digest S (toHeader y) else (toHeader y).domain) ∧
    ∀ G : Setting, G.toSuite = S → G.length = L.val → 2 ≤ L.val →
      (b = true ∧ G.valid (toHeader y) (toHeader x) ↔ Link G (toHeader y) (toHeader x)) ⦄

/-- Committees: their sizes, their test, their encoding and their digest. -/
def Committees (S : Suite) [Ext] : Prop :=
  (∀ n : Std.Usize, 1 ≤ n.val → committee.faults n ⦃ f => f.val = faults n.val ⦄) ∧
  (∀ n : Std.Usize, 1 ≤ n.val → committee.quorum n ⦃ q => q.val = quorum n.val ⦄) ∧
  (∀ ms : Slice committee.Member, committee.well_formed ms ⦃ b => b = true ↔ Formed ms.val ⦄) ∧
  (∀ ms : alloc.vec.Vec committee.Member, committee.Committee.new ms ⦃ r =>
    (r.isSome ↔ Formed ms.val) ∧ ∀ K ∈ r, K.members = ms ⦄) ∧
  (∀ K, committee.Committee.size K ⦃ n => n.val = (toCommittee K).length ⦄) ∧
  (∀ K, committee.Committee.impl.members K ⦃ ms => ms.val = K.members.val ⦄) ∧
  (∀ K, Formed K.members.val →
    committee.Committee.encode K ⦃ y => Rust.bytes y.val = _root_.Consensus.Committee.input (toCommittee K) ⦄) ∧
  (∀ input : Slice Std.U8, committee.Committee.decode input ⦃ r =>
    (r.isSome ↔ ∃ K : _root_.Consensus.Committee, K.input = Rust.bytes input.val ∧ 1 ≤ K.length ∧ K.length ≤ 1024 ∧
      (K.map (·.id)).Nodup ∧ ∀ m ∈ K, m.key.length = 1952) ∧
    ∀ K ∈ r, Formed K.members.val ∧ (toCommittee K).input = Rust.bytes input.val ⦄) ∧
  ∀ K, Formed K.members.val →
    committee.Committee.digest K ⦃ d => dig d = _root_.Consensus.Committee.digest S (toCommittee K) ⦄

/-- Lists of signatures: their sizes, their reading, their check and their making. The check is stated on any body,
and on a subject's body in a term, where it is the model's Passes. -/
def Lists (S : Suite) [Ext] : Prop :=
  (∀ n : Std.Usize, n.val + 7 ≤ Usize.max → list.head n ⦃ h => h.val = 2 + (n.val + 7) / 8 ⦄) ∧
  (∀ n count : Std.Usize, n.val + 7 ≤ Usize.max → 2 + (n.val + 7) / 8 + 3309 * count.val ≤ Usize.max →
    list.size n count ⦃ s => s.val = 2 + (n.val + 7) / 8 + 3309 * count.val ⦄) ∧
  (∀ (n count : Std.Usize) (l : Slice Std.U8), list.signers n count l ⦃ r =>
    (r.isSome ↔ ∃ c, Listed n.val count.val (Rust.bytes l.val) c) ∧
    ∀ who ∈ r, ∀ c, Listed n.val count.val (Rust.bytes l.val) c → who.val.map (·.val) = c.map (·.1) ⦄) ∧
  (∀ (n : Std.Usize) (l : Slice Std.U8) (j : Std.Usize), n.val + 7 ≤ Usize.max →
    2 + (n.val + 7) / 8 + 3309 * (j.val + 1) ≤ l.val.length → list.signature n l j ⦃ s =>
      Rust.bytes s.val = chunk n.val j.val (Rust.bytes l.val) ∧
      ∀ count c, Listed n.val count (Rust.bytes l.val) c → ∀ x ∈ (c.drop j.val).head?, Rust.bytes s.val = x.2 ⦄) ∧
  (∀ K (d : Array Std.U8 48#usize) (body : Slice Std.U8) (count : Std.Usize) (l : Slice Std.U8),
    Formed K.members.val → body.val.length + 65 ≤ Usize.max → list.check K d body count l ⦃ b =>
      (b = true ↔ ∃ c, Listed (toCommittee K).length count.val (Rust.bytes l.val) c ∧
        ∀ x ∈ c, SignedBy S (toCommittee K) (dig d) (Rust.bytes body.val) x.1 x.2) ∧
      ∀ (T : Term) (s : Subject), toCommittee K = T.seats → dig d = T.domain S → Rust.bytes body.val = s.body →
        (b = true ↔ ∃ c, Listed T.size count.val (Rust.bytes l.val) c ∧ Passes S T s c) ⦄) ∧
  (∀ (n : Std.Usize) (who : Slice Std.Usize), list.encode_head n who ⦃ r =>
    (r.isSome ↔ n.val ≤ 1024 ∧ (who.val.map (·.val)).Pairwise (· < ·) ∧ ∀ i ∈ who.val, i.val < n.val) ∧
    ∀ y ∈ r, Rust.bytes y.val = be 2 n.val ++ bitmap n.val (who.val.map (·.val)) ⦄) ∧
  ∀ (n count keep : Std.Usize) (l : Slice Std.U8), list.shorten n count keep l ⦃ r =>
    (r.isSome ↔ keep.val ≤ count.val ∧ ∃ c, Listed n.val count.val (Rust.bytes l.val) c) ∧
    ∀ y ∈ r, ∀ c, Listed n.val count.val (Rust.bytes l.val) c →
      Rust.bytes y.val = encodeList n.val (c.take keep.val) ⦄

/-- Evidence that a member voted twice. The check is stated under any domain, and in a term, where it is the model's
Evidence. -/
def Evidences (S : Suite) [Ext] : Prop :=
  (∀ a b, evidence.conflict a b ⦃ r => r = true ↔ ∃ e, Conflict e (toSubject a) (toSubject b) ⦄) ∧
  ∀ K (d : Array Std.U8 48#usize) (i : Std.Usize) (s s' : vote.Subject) (sig sig' : Slice Std.U8),
    payloadLength s + 90 ≤ Usize.max → payloadLength s' + 90 ≤ Usize.max → evidence.check K d i s sig s' sig' ⦃ r =>
      (r = true ↔ (∃ e, Conflict e (toSubject s) (toSubject s')) ∧
        SignedBy S (toCommittee K) (dig d) (toSubject s).body i.val (Rust.bytes sig.val) ∧
        SignedBy S (toCommittee K) (dig d) (toSubject s').body i.val (Rust.bytes sig'.val)) ∧
      ∀ T : Term, toCommittee K = T.seats → dig d = T.domain S →
        (r = true ↔ Evidence S T i.val (toSubject s) (Rust.bytes sig.val) (toSubject s') (Rust.bytes sig'.val)) ⦄

/-- The light client. Its calls take any bytes and any header, and each leaves it holding a term. A turn is tied to
the term by its domain and may lower the height, so that a false step to a great height cannot bar the true turn. -/
def Clients (S : Suite) [Ext] : Prop :=
  (∀ (L : Std.U64) (h : header.Header) (input : Slice Std.U8), client.Client.start L h input ⦃ r =>
    (r.isSome ↔ 2 ≤ L.val ∧
      ∃ K : _root_.Consensus.Committee, K.input = Rust.bytes input.val ∧ Term.Fits S ⟨toHeader h, K⟩) ∧
    ∀ c ∈ r, ∃ K : _root_.Consensus.Committee, K.input = Rust.bytes input.val ∧
      InTerm S c L.val ⟨toHeader h, K⟩ h.height.val ⦄) ∧
  (∀ c L T top, InTerm S c L T top →
    client.Client.impl.height c ⦃ x => x.val = top ⦄ ∧ client.Client.impl.domain c ⦃ d => dig d = T.domain S ⦄ ∧
    client.Client.impl.committee c ⦃ K => toCommittee K = T.seats ⦄) ∧
  (∀ c L T top h (v u : Std.U64) (l : Slice Std.U8), InTerm S c L T top → client.Client.finalized c h v u l ⦃ b =>
    b = true ↔ Finalizes S L T (toHeader h) (num v) (num u) (Rust.bytes l.val) ⦄) ∧
  (∀ c L T top h (count : Std.Usize) (l : Slice Std.U8), InTerm S c L T top →
    client.Client.attested c h count l ⦃ b => b = true ↔ Attests S T (toHeader h) count.val (Rust.bytes l.val) ⦄) ∧
  (∀ c L T top h (v u : Std.U64) (l : Slice Std.U8), InTerm S c L T top → client.Client.step c h v u l ⦃ r =>
    (r.1 = true ↔ Finalizes S L T (toHeader h) (num v) (num u) (Rust.bytes l.val) ∧ top < h.height.val ∧
      ¬ (toHeader h).IsTurn) ∧ InTerm S r.2 L T (if r.1 then h.height.val else top) ⦄) ∧
  (∀ c L T top h (count : Std.Usize) (l : Slice Std.U8), InTerm S c L T top →
    client.Client.step_attested c h count l ⦃ r =>
    (r.1 = true ↔ Attests S T (toHeader h) count.val (Rust.bytes l.val) ∧ top < h.height.val ∧
      ¬ (toHeader h).IsTurn) ∧ InTerm S r.2 L T (if r.1 then h.height.val else top) ⦄) ∧
  ∀ c L T top h (l input : Slice Std.U8), InTerm S c L T top → client.Client.turn c h l input ⦃ r =>
    (r.1 = true ↔ Attests S T (toHeader h) (quorum T.size) (Rust.bytes l.val) ∧
      ∃ K : _root_.Consensus.Committee, K.input = Rust.bytes input.val ∧ Term.Fits S ⟨toHeader h, K⟩) ∧
    (r.1 = true → ∃ K : _root_.Consensus.Committee, K.input = Rust.bytes input.val ∧
      InTerm S r.2 L ⟨toHeader h, K⟩ h.height.val) ∧ (r.1 = false → r.2 = c) ⦄

/-- **The refinement.** For all hashes and checks of signatures that agree with a suite, each other public function
of the crate returns the value that the model defines. -/
def Claim : Prop :=
  Fields ∧ Votes ∧ Encoding ∧ ∀ S : Suite, Messages S ∧ ∀ [Ext], Agrees S →
    Headers S ∧ Committees S ∧ Lists S ∧ Evidences S ∧ Clients S

/-! ## The code's own hashes and check -/

/-- The translated bodies in hash.rs and ext.rs. -/
abbrev realExt : Ext where
  hash_committee := chain_hash.hash.committee
  hash_header := chain_hash.hash.header
  hash_data := chain_hash.hash.data
  ext_verify := chain_hash.ext.verify

/-- The model's standard suite at the bounds where the loops of the crate mldsa stop, with the test on listed keys: no signature
counts under a key in which more than 96 coefficients of t1 are 0 or 1023. -/
noncomputable def screened (rnd : PMF Common.Bytes) : Suite := { standard Refine.Mldsa.used rnd with
  verify pk m sig := decide (Refine.Mldsa.Filled Fips204.ml65 pk) && (standard Refine.Mldsa.used rnd).verify pk m sig }

/-- **The real primitives.** They agree with this suite: cSHAKE256 under the label, cut at 48 bytes, and ML-DSA-65 by
FIPS 204 after the test. So does the hash of identity keys, which the crate itself never calls. -/
def Real : Prop := ∀ rnd : PMF Common.Bytes, @Agrees (screened rnd) realExt ∧
  ∀ d : Slice Std.U8, chain_hash.hash.identity d ⦃ r =>
    dig r = (screened rnd).hash (ascii "simplex-lists/identity") (Rust.bytes d.val) ⦄
/-- **The test helps no forger.** Each forger of this suite is a forger of the standard suite with at least the same chance. -/
def NoEasier : Prop := ∀ rnd B, (screened rnd).euf B ≤ (standard Refine.Mldsa.used rnd).euf B

end Refine.Chain
