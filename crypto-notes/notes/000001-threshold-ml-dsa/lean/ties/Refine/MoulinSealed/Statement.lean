import Refine.MoulinSealed.Statement.InnerKeys
import Refine.MoulinSealed.Statement.Labels
import Refine.MoulinSealed.Statement.Rest
import Refine.MoulinSealed.Statement.Seat
import Refine.MoulinSealed.Statement.Span
/-! # The sealed layer of majority Moulin: the translated wrapper follows the model

**Covered.** For each program of a batch: the draw, the starts, the outer tests of a reply in their order, the step of the hash over
the common part and the list of hashes, seeds, sealed and last messages, handed tags, the disclosure, and the end of a session after
a refusal. A batch starts where the model's process starts. Replies, handed tags and the end then have the same effect on both sides
up to the online phases, if the two inner steps agree in kind, in the bytes that they send, in the identifier and in the place of the
commit point. The points of the layer are read at the tables, on the bytes that the code hashes. A reading for whole runs serves both
sides of the commit point and many sessions, with one code for the private parts that carry no sum. Two points read two inputs, up
to the code of inner replies, and all labels of suite.rs differ.

**Given.** Inner calls enter by their values. No claim says that they return in a sealed session or take the inner steps of the
model, so no bound is carried to the code. The test of the own entries, the own nonce among them, is an inner step, and the clear
message of round 2 is tied to no byte of the model's word. A bound would also need a code of replies that is one to one.
Identifiers, run keys, streams, dithers, tags on entries, the model's hashes that bind seeds and run keys, and the hashes of online
phases belong to the inner steps and stay free. In key generation and resharing the seating after the first reply, which sets the
pair keys, is given. ML-KEM is any total scheme with the lengths of ML-KEM-1024, and words have 64 bits. A party seals 2^25 - 48 bytes at
most, and seeds are claimed for 64 candidates at most, which batches of up to 32 attempts meet.

**The tie's own text.** The model leaves out key generation, resharing, the coordinator and the kinds of abort. There, and for the
hashes that bind seeds, the claims follow a short specification, and the fields honest, passes, spares and meets give it a meaning in the model's terms. The calls last,
idle and open_last serve the crates above and have no step in the model. ModelClaim and SpanClaim speak of the model alone, and
many small fields say only which inner call a wrapper makes.

**Differences.** A draw reads two bytes of purpose, so one source for two kinds of session is outside, and the nonce and the secret
read the party's encapsulation key. The first hash also covers the nonces. A private part with a sum of tags may have the bytes of
a longer part with none. The layer alone answers handed tags after a
last message, and the wrapper of a batch refuses them.

**Outside.** The module host, which is not translated, online phases, the call committing, the calls keygen and keygen_on of Layer but for their
use in KeyGen::start, the call follow_keygen but for its use in Keying::keygen, the wiping of memory and timing. Some claims say that a field is empty, as the pair keys and the sum of an old party after its last
message in a resharing are, and the pair keys after the inner call round too. No claim says this of the other secrets of that run, such as its copy of the
share. The calls handed, disclose and confirm end a
session by taking it, which the translation does not show. The caller keeps the hedge and the period, and calls last once, on the
channel of a ready batch, since two calls on one channel use one stream. -/
noncomputable section
namespace Refine.MoulinSealed
open MoulinMajority Common moulin_majority

/-- The claims on party i, with its pair keys and its hedge. -/
structure PartyClaim {G : Setup} (R : Reading G) (i : Party G) (keys : Party G → Dig) (hedge : Dig) : Prop where
  layer : LayerClaim R i keys hedge
  starts : StartClaim R i keys hedge
  seats : Seats R i keys hedge
  batch : ∀ (P : Type) (I : prepare.Program P), BatchClaim R i keys hedge I ∧ InnerClaim R i keys hedge I
  keying : KeyingClaim R i keys hedge ∧ InnerKeysClaim R i keys hedge
  model : ∀ (V : Type) (D : Sealed.Form G V) l a, ModelClaim R i keys hedge D l a
  join : ∀ (V P : Type) (D : Sealed.Form G V) l (I : prepare.Program P), JoinClaim R i keys hedge I D l
def Claim : Prop := System.Platform.numBits = 64 → ∀ G : Setup,
  (∀ R : Reading G, (∀ i keys hedge, PartyClaim R i keys hedge) ∧ OffClaim R ∧ ChainClaim R ∧ RestClaim R ∧ Apart R ∧ LabelsClaim R) ∧
  ∀ W : Whole G, SpanApart W ∧ ∀ i keys hedge (V : Type) (D : Sealed.Form G V) l, SpanClaim W i keys hedge D l
end Refine.MoulinSealed
