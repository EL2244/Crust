import Rust.NunatakStatelessKeygen.Funs
import Refine.StatelessKeygen.Statement.Values
/-!
# Key generation of the crate nunatak-stateless follows section 14 of its specification: the claim

**What is tied.** The Rust of code/nunatak-stateless (keygen, engine, extension and bytes), translated by Charon and Aeneas
(Rust/NunatakStatelessKeygen), against a specification written from section 14 of specs/nunatak-stateless.md: the byte forms
(Statement/Forms), part A (Seeds), the engine and the key circuit (Engine), and the disk and the steps of a party (Party). On
all incoming bytes, each call of a party returns, and gives the reply or the kind of refusal, and the next state, that the
specification gives. The states are those that new, redraw, after_loss and restore make and that the calls keep (Holds).
Statement/Stored holds the claim on the keys that the signer loads, Coordinator and Filed those on the coordinator, and Bodies
the one on the outside calls. Once, View, Honest, Restart, RoundTrip and Extension hold claims on the specification alone.

**No game.** The model of the stateless signer (Stateless) takes key generation as ideal, and the design's theorems on key generation (Theorem G1 of
proofs/stateless-engine.md for safety, Theorem T5 of proofs/stateless-progress.md for the coordinator) are not in Lean. So no claim here bounds an adversary's
chance, and none says that an honest run ends, that
the parties' keys agree, or that the key is a stock key.

**Premises.** Words have 64 bits. Requests, deliveries to finish_named, disks, purposes, identity secrets and keys of coordinators have under 2^48 bytes.
Writers, judge, proved and ready take values of the sizes that readers give. The outside calls return the values of some
functions, with the lengths of FIPS 203 and 204, and each stream that is read by rejection holds enough values below q (Laws).
A stream is squeezed from one state of Keccak, so no random function in place of F or of a coin meets Laws. The claim on the
coordinator counts under 2^20 calls and earlier keys, and Joins assumes KemRuns and PlentyKeygen.

**Outside.** The four calls of ML-KEM and the function identity in src/ext.rs, the feature cheat, what the coordinator asks, stores and
publishes, the duties of the callers, the security of the hashes, of ML-KEM and of the identity keys, faults of the machine (so the second run of an identity signature), wiping and time. The
trusted base is the compiler, Charon, Aeneas with its library, code/tools/translate.py and the models of Rust/Std.
-/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless
open Refine.Stateless (Words64 Gives str8)

/-- Under 2^48 bytes. -/
def Short (x : List U8) : Prop := x.length < 2 ^ 48
def ShortPurpose (u : keygen.seeds.Purpose) : Prop := Short u.task.val ∧ ∀ x ∈ u.identities.val, Short x.val
/-- The value that a reader gives, or the refusal Malformed. -/
def orMalformed {α : Type} (x : Option α) : Except Abort α := x.elim (.error .Malformed) .ok

/-- **The byte forms.** Each reader takes any bytes, and each writer takes values of the sizes that readers give. -/
structure Forms : Prop where
  readRequest : ∀ x, keygen.wire.Request.decode x ⦃ r =>
    Gives r (orMalformed (Request.read (bytes x.val))) fun a b => toRequest a = b ∧ GoodRequest a ⦄
  writeRequest : ∀ a, GoodRequest a → keygen.wire.Request.encode a ⦃ r => bytes r.val = (toRequest a).bytes ⦄
  readReply : ∀ x, keygen.wire.Reply.decode_named x ⦃ r =>
    Gives r (orMalformed ((both (take 64) Reply.read).all (bytes x.val))) fun a b =>
      (bytes a.1.val, toReply a.2) = b ∧ GoodReply a.2 ⦄
  writeReply : ∀ a v, GoodReply a → keygen.wire.Reply.named a v ⦃ r => bytes r.val = bytes v.val ++ (toReply a).bytes ⦄
  readDelivery : ∀ x, keygen.wire.Delivery.decode x ⦃ r =>
    Gives r (orMalformed (Delivery.read.all (unstamped (bytes x.val)))) fun a b =>
      toDelivery a = b ∧ (toSigs a.finals).Fits ∧ GoodGiven a.given.val ⦄
  writeDelivery : ∀ a, (toSigs a.finals).Fits → GoodGiven a.given.val →
    keygen.wire.Delivery.encode a ⦃ r => bytes r.val = (toDelivery a).bytes ⦄
  readPublished : ∀ x, keygen.published.Published.decode x ⦃ r =>
    Gives r (orMalformed (Published.read.all (bytes x.val))) fun a b => toPublished a = b ∧ GoodVector a.t ∧ b.finals.Fits ⦄
  writePublished : ∀ a, GoodVector a.t → (toSigs a.finals).Fits →
    keygen.published.Published.encode a ⦃ r => bytes r.val = (toPublished a).bytes ⦄

/-- **The disk.** -/
structure Disks [Outside] (C : Calls) : Prop where
  write : ∀ d, GoodDisk d → keygen.disk.Disk.encode d ⦃ r => bytes r.val.val = C.diskBytes (toDisk d) ⦄
  head : ∀ x, keygen.disk.Disk.head x ⦃ r => Gives r (C.readHead (bytes x.val)) fun a b => toDisk a = b ∧ GoodDisk a ⦄
  read : ∀ x : Slice U8, Short x.val → keygen.disk.Disk.decode x ⦃ r =>
    Gives r (C.readDisk (bytes x.val)) fun a b => toDisk a = b ∧ GoodDisk a ⦄

/-- **The calls that make a party.** -/
structure Starts [Outside] (C : Calls) (j : Usize) (u : keygen.seeds.Purpose) (sk : Slice U8) : Prop where
  new : ∀ fresh, keygen.Party.new j u sk fresh ⦃ r =>
    Gives r (C.drawn j.val (toPurpose u) (bytes sk.val) 0 (bytes fresh.val)) (Holds (C.env (toPurpose u))) ⦄
  redraw : ∀ d fresh, keygen.Party.redraw j u sk d fresh ⦃ r =>
    Gives r (C.redraw j.val (toPurpose u) (bytes sk.val) d.val (bytes fresh.val)) (Holds (C.env (toPurpose u))) ⦄
  afterLoss : ∀ x, keygen.Party.after_loss j u sk x ⦃ r =>
    Gives r (C.afterLoss j.val (toPurpose u) (bytes sk.val) (bytes x.val)) (Holds (C.env (toPurpose u))) ⦄
  restore : ∀ x : Slice U8, Short x.val → keygen.Party.restore j u sk x ⦃ r =>
    Gives r (C.restore j.val (toPurpose u) (bytes sk.val) (bytes x.val)) (Holds (C.env (toPurpose u))) ⦄

/-- **The calls on a party** x that holds the state p. -/
structure Steps [Outside] (E : Setting) (x : keygen.Party) (p : Party) : Prop where
  answer : ∀ rq : Slice U8, Short rq.val → keygen.Party.answer x rq ⦃ r x' => let y := E.answer p (bytes rq.val)
    Gives r y.1 (bytes ·.val = ·) ∧ Holds E x' y.2 ⦄
  finish : ∀ d, keygen.Party.finish x d ⦃ r x' => let y := E.finish p (bytes d.val)
    Gives r y.1 (fun _ _ => True) ∧ Holds E x' y.2 ⦄
  finishNamed : ∀ d : Slice U8, Short d.val → keygen.Party.finish_named x d ⦃ r x' => let y := E.finish p (bytes d.val)
    bytes r.1.val = E.G "keygen-answers" (E.π ++ n4 p.disk.me ++ str8 (bytes d.val)) ∧
      Gives r.2 y.1 (fun _ _ => True) ∧ Holds E x' y.2 ⦄
  nameCoordinator : ∀ key : Slice U8, Short key.val → keygen.Party.name_coordinator x key ⦃ r x' =>
    let y := E.nameCoordinator p (bytes key.val)
    Gives r y.1 (fun _ _ => True) ∧ Holds E x' y.2 ⦄
  disk : keygen.Party.impl.disk x = ok x.disk
  published : keygen.Party.published x ⦃ r => r.map toPublished = p.published ∧ ∀ y ∈ r, GoodVector y.t ∧ (toSigs y.finals).Fits ⦄
  stored : keygen.Party.stored x ⦃ r => r.map (bytes ·.val.val) = E.stored p ⦄
  /-- The signer takes the stored keys, unless a pair key or its name came out as zeros. The claim Calls of
  Refine.Stateless starts there, under Runs and Draws, and its game takes ideal keys. -/
  loads : ∀ c, keygen.Party.stored x = ok (some c) →
    (∀ f ∈ p.final, ∀ i, ∀ key ∈ E.signingPair p.disk f i, key ≠ zeros 32 ∧ E.pairName p.disk f i ≠ zeros 64) →
    ∃ y, party.Party.decode c.val.deref = ok (.Ok y)

/-- **What anyone can test**: a complaint, and a published key. -/
structure Tests [Outside] (C : Calls) : Prop where
  judge : ∀ π ids h L c, (toHello h).Fits → (toList L).Fits → GoodComplaint c → keygen.seeds.judge π ids h L c ⦃ r =>
    r = true ↔ Setting.Proves ⟨C, owned ids.val, bytes π.val⟩ (toHello h) (toList L) (toComplaint c) ⦄
  proved : ∀ x u, ShortPurpose u → x.t.val.length ≤ 2 ^ 14 → (toSigs x.finals).Fits →
    keygen.published.Published.proved x u ⦃ r =>
      r.map (bytes ·.val) = if Low x.t.val then C.shows (toPurpose u) 2 (toPublished x) else none ⦄
  ready : ∀ x u, ShortPurpose u → x.t.val.length ≤ 2 ^ 14 → (toSigs x.finals).Fits →
    keygen.published.Published.ready x u ⦃ r =>
      r.map (bytes ·.val) = if Low x.t.val then C.shows (toPurpose u) 3 (toPublished x) else none ⦄

/-- The claim of the tie. -/
def Claim : Prop := Words64 → Forms ∧ ∀ [Outside] (C : Calls), Laws C → Disks C ∧ Tests C ∧
  (∀ j u sk, ShortPurpose u → Short sk.val → Starts C j u sk) ∧
  ∀ ids π x p, Holds ⟨C, ids, π⟩ x p → Steps ⟨C, ids, π⟩ x p

end Refine.StatelessKeygen
