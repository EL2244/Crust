import Refine.MoulinUnaided.Statement.Game
import Refine.MoulinUnaided.Statement.Sign
import Refine.MoulinUnaided.Statement.Suite
import Refine.MoulinUnaided.Statement.Sessions
import Refine.MoulinUnaided.Statement.KeyFile
import Refine.MoulinUnaided.Statement.Marks
import Refine.MoulinUnaided.Statement.Played
import Refine.MoulinUnaided.Statement.Honest
import Refine.MoulinUnaided.Statement.HonestRun
import Refine.MoulinUnaided.Statement.HonestMet
import Refine.MoulinUnaided.Statement.Runs
import Refine.MoulinUnaided.Statement.Lent
import Refine.MoulinUnaided.Statement.Engine
import Refine.MoulinUnaided.Statement.EngineModel
import Refine.MoulinUnaided.Statement.EngineJoin
import Refine.MoulinUnaided.Statement.EnginePath
import Refine.MoulinUnaided.Statement.EngineMet
import Refine.MoulinUnaided.Statement.Outputs
/-! # The Rust crates moulin-mpc and moulin-unaided compute unaided Moulin

The claims speak of Rust.MoulinMPC and Rust.MoulinUnaided, which Charon and Aeneas make from the crates. The claims that take an Ext hold
for every choice, within the premises below, of the calls that leave the code: Hash, G, PRF, the two SHAKE functions and ML-KEM.
In the games these calls are picked anew at each step, so that they give the answers of the oracles. The calls that expand the matrix do so within 2^20
candidates for each entry. Read the files in this order.
* Core, Rows, Claims and Forms read the code's values as the model's.
* Online, Load and Keying have one claim for each step on values, against MoulinUnaided.Statement.
* Wire, Channel, Framing and Signing specify the bytes from specs/moulin-unaided.md. Reading and Sign hold the code's sessions to them on all
  incoming bytes, and Tools and Suite read zero-shares modulo P, and the tags and commitments of a MAC check, as those of Common.Channels.
* Dealing, Code and Game play the security game of MoulinUnaided.Statement with the code's steps.
* Prep, Store, Batching and Making specify the other sessions, over the engine and the programs of Boxes. Stored, Sessions,
  KeyFile and Marks hold the code to them, and Played, Honest, HonestRun, HonestPrep and HonestMet join them to the model.
* Programs holds the three programs to MoulinUnaided.Layout, Runs joins them to the sessions, and Outputs to the model's outputs.
* Ring, EngineText, EngineSteps, Engine, EngineModel, EnginePath and EngineJoin hold the lattice engine to Moulin.Engine. Met, EngineMet
  and Lent join it to the sessions.

*Premises.* ML-KEM returns with its sizes, and SHAKE128 expands each seed to a matrix. The sessions and the engine need
words of 64 bits, and a message to sign has under 2^61 bytes. Batches use key set 0, key generation the sets 0, 5 and 6, and signing the two parameter sets of key set 0.
*The specification of the bytes* is that of this folder. It differs from specs/moulin-unaided.md as follows. It admits committees of the key sets 5 and 6, which
specs/moulin-block.md gives to blocks and C1 of the base file refuses, a party refuses to start on a reference string that lacks the session's parts, and no
start spends a consent (in key generation, at a new party and in signing the call is the consent). The tests of C1 on
stored state are the caller's. Two steps stand in the claims of the files Sessions and Marks alone.
An old party tests a consent, whose values are public: the caller forms and spends it, the code takes it any number of times,
and no game reads it. A party's round on a reference string that lacks the session's parts is refused with nothing changed, which
specs/moulin-unaided.md does not describe.
*The security bound* is for the lenient game with one key, one attempt a request, ideal preprocessing and channels, static corruption, classical
random oracles and the counts of MoulinUnaided.Secure. In that game the model keeps the order of rounds, the spent attempts, the
consent, the verifier, the key and the sums that a party stores, the Lagrange weights, the pad on the share of s₁ and the test that check shares sum to 0.
The games take any bytes as M': a key file counts as one more message, its effect on old shares is outside, and for a pre-hashed M' no term counts a collision of its hash.
No claim carries the bound to the sessions on bytes, or says that draws from streams have the
model's distributions, or that the tests of an honest batch or key generation pass. No claim covers an honest resharing.
*Outside.* The compiler, the translators and the models of Rust's library and of streams, the success of allocation, time,
wiping, the plain engine, and the model of the pointer to a supplied map. The type Wiped, which holds a party's session, task,
engine, kept replies and the keys of the reference string, is read as Box, so its code is not translated. The translation
reads the default builds under the flag lean, and the calls that the feature internals
adds. -/
namespace Refine.MoulinUnaided
open moulin_unaided moulin_mpc

/-- MAC rows, openings and check shares. -/
def Macs : Prop := ∀ [Ext], Combine ∧ Open ∧ Shown ∧ CheckShare
/-- The four online rounds and the coordinator's last step. -/
def Rounds : Prop := ∀ [Ext], OpenW ∧ OpenV ∧ OpenCheck ∧ Respond ∧ Assemble
/-- Loading the key and lifting the nonces. -/
def Loading : Prop := ∀ [Ext], Load ∧ Lifting
/-- Share conversion, Shamir shares, the end of key generation and the public key. -/
def Keying : Prop := ∀ [Ext], Convert ∧ Sharings ∧ KeyEnd ∧ Wire.Weighs ∧ Wire.Deals ∧ Wire.Keys
/-- The channel that all sessions share, and signing, on bytes. -/
def Sessions : Prop := ∀ [Ext], Wire.Channels ∧ Wire.Signs
/-- Key generation, batches and resharing on bytes, with committees, tasks, stored shares and key files. -/
def Preparing : Prop := ∀ [Ext], Wire.Prepares ∧ Wire.KeyFile
/-- The mark of a share, and what the tests at the start of a request give. -/
def Consenting : Prop := (∀ [Ext], Wire.Marks) ∧ Wire.Consents ∧ Wire.Admits ∧ Wire.Frames
/-- The three programs, which meet what the sessions ask of them and deal as the model does. -/
def Programs : Prop := ∀ [Ext], Batch ∧ Keygen ∧ Reshare ∧ DealingWeights ∧ Tosses ∧ Runs.Meet ∧ Runs.Dealing
/-- The lattice engine. -/
def Lattice : Prop := ∀ [Ext], Engine.Runs ∧ Engine.Fields ∧ Engine.Decodes ∧ Engine.Pads ∧ Engine.Strings ∧ Engine.Keyed
/-- At each seat the lattice engine and the programs meet what the sessions ask of them. The calls that prepare a reference
string make it ready if what it holds was expanded as in the text (Engine.Expanded) and it has at most 2^32 keys, which no claim counts. One choice of the calls meets both laws. -/
def Fitted : Prop := Met.Seats ∧ Engine.Met ∧ ∀ [Ext], Met.Seated ∧ Met.Boxed ∧ Wire.Lends
/-- The premises on programs can be met, and the programs' outputs and tests are the model's. The engine's steps and challenge
are those of the model's party. Drawn dithers fit the code. -/
def Founded : Prop := Met ∧ WithTest ∧ Runs.Outputs ∧ Runs.Sizes ∧ Runs.Testing ∧ Engine.Challenges ∧ Engine.OnDraws ∧
  Engine.OnStreams ∧ Engine.OnPath ∧ Engine.FirstDrawn ∧ Engine.Tables ∧ Engine.Tells ∧ Engine.Runnable ∧ Met.Lanes ∧ Met.Handed ∧ Fitting
/-- The specification of the bytes fits the model. Decoding inverts encoding, pads cancel, honest replies pass and an honest
signing session ends. An honest batch, or an honest key generation in which each ML-KEM encapsulation succeeds and decapsulates to its secret, on the lattice
engine too, ends or stops at a test, and never at a check
of the channel. The claims on cancelling pads and on honest runs take one key at both ends of each pair. In signing, and in the other sessions after the final
check, each step that sends or commits to shares, taken alone, uses those of the model's
machine. Zero-shares modulo P, and the tags and commitments of a MAC check, are those
of a suite of Common.Channels, which is picked for one run. A padded row holds one message of the model there, so no claim matches the pads of a request with several attempts. -/
def Joined : Prop := Wire.Inverts ∧ Wire.PadsCancel ∧ Wire.Honest ∧ Wire.HonestRun ∧ Wire.HonestPrep ∧ Met.Honest ∧
  Wire.Plays ∧ Wire.Played ∧ Wire.Wired ∧ Wire.HasSuite
def Claim : Prop := Macs ∧ Rounds ∧ Loading ∧ Keying ∧ Sessions ∧ Preparing ∧ Consenting ∧ Programs ∧ Lattice ∧ Fitted ∧ Founded ∧
  Joined ∧ SameGame ∧ SameWire ∧ Carried ∧ Playable ∧ Delivers
end Refine.MoulinUnaided
