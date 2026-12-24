import Refine.MoulinMajorityFull.Proof.CoordinatorTop
import Refine.MoulinMajorityFull.Proof.CoordinatorWitnessPacked
/-! # The translated coordinator drives batches and signing sessions as the game's does

A host (drive, Proof.CoordinatorDrive) hands the messages of the game's parties and cheaters to the translated
Session, ReadyBatch and Plan (code, Proof.CoordinatorCode), and sends what they give. CarriedOnCode says that each
event on the result of that play, if it is not off, is at most as likely as on the result of the game's coordinator,
plus the chance of a stop. A call that panics counts as a loss.

*Translated* by Charon and Aeneas: coordinator.rs, replay.rs, signer/session.rs, plan.rs, identify.rs,
Committee::from_bytes and Reported::on, and all that their calls reach in the crate, the packed batch among it. Each
async function is read as a function on its line.

*Modelled.* coordinator/channel.rs (Rust.MoulinMajorityFull.Models.Channel, CourseTypes and Course). Steps that wait run
again from their start on all answers so far. The flag of a signing session is a copy of its batch's, and drive opens
no session and hands the batch no complaint after one has failed, so no claim shows that the code refuses these calls,
or that a session ends with its batch.
The other models are those of a party: the line, the hashes as tables, the test of
ML-KEM keys, the integers of ring/integer.rs, the guards, wiping, the macros and Rust's library. Allocation succeeds.

*Premises.* The kit is well formed (each committee has 3 ≤ t ≤ n ≤ 128 and at most f corrupt parties, fixed at the
start, and ciphertexts have 1,568 bytes), words have 64 bits, the code's test of host keys is the kit's, the
reductions mod P meet HeldLaws, and the answers to oracle calls come from the tables (AtTables).

*Stops.* The model asks a Bad point (Proof.ClaimBad), or two points that it asks share a value (Clash). Nothing here
bounds their chance.

*Not counted.* Plays that end off. Proof.CoordinatorDrive lists them, with the choices of the host: one message of
each party in each round, in a fixed order. After a search that stops at its bound on work, the play goes on as the
model.

*Witnesses.* A kit with its tables, a play with no batch, and three plays with one batch: it finds each party silent,
it blames a party for a malformed message, or it is packed and finds each party silent. None passes a first round, and
the KEM is a stand-in with no security.

*Left out.* Key generation and resharing at the coordinator. Session::batch, Session::packed, ReadyBatch::signing and
finding_by, which take a source, a signed value or threads; the play calls batch_on, packed_on, signing_on and finding
in their place. The outcome that gives the first signature alone, take_at, parties, places, noted, attempts_left, a
session after its outcome, picks with a party that has no link, the names of errors, time and memory. The parties are
the game's. The result of the play holds the selector, the findings and the run identifiers, and no signature, since
the game's coordinator forms none.

CodeRefs says of each call of Session and ReadyBatch that drive makes that it gives what the model gives, where the
model gives a value and asks no Bad point. There the signatures of a session are those of RunState.signatures
(Proof.CoordinatorLocal). Main.Plan holds the claims on the calls of Plan. -/
namespace Refine.MoulinMajorityFull.Coordinator
/-- The claims on the model, the claims on the translated code, and inputs that meet their premises. -/
structure Claims : Prop where
  model : Modelled ∧ Ahead
  code : CodeRefs ∧ CodedOnCode ∧ CarriedOnCode
  met : KitMet ∧ StartMet ∧ SilentMet ∧ BlameMet ∧ PacksMet
theorem claims : Claims := ⟨⟨modelled_holds, ahead⟩, ⟨codeRefs, codedOnCode, carriedOnCode⟩, kitMet, startMet_of codedOnCode, silentMet_of codedOnCode, nameMet_of codedOnCode, packsMet_of codedOnCode⟩
end Refine.MoulinMajorityFull.Coordinator
