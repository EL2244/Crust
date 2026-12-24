import Refine.MoulinBlock.Statement.Returns
import Refine.MoulinBlock.Statement.PlayedKeys
import Refine.MoulinBlock.Statement.ShorterEngine
import Refine.MoulinBlock.Statement.Met
import Refine.MoulinBlock.Statement.Walked
import Refine.MoulinBlock.Statement.Startable
import Refine.MoulinBlock.Statement.Honest
import Refine.MoulinBlock.Statement.Joint
/-! # The Rust crate moulin-block computes unaided Moulin with one block in a session

The claims speak of Rust.MoulinBlock, which Charon and Aeneas make from the crate, and of the calls of moulin-mpc and moulin-unaided
that serve blocks: the long build of the lattice engine, maps that a design supplies to a program, and lifting and signing at
the parameter sets of blocks. Channels, the MAC check, key generation and resharing are claimed in Refine.MoulinUnaided. The model
is Block. The claims that take an Ext hold for every choice of Hash, G, PRF, SHAKE and ML-KEM within the premises
below. In the games the calls are picked anew at each step, so that they give the answers of the oracles and the tosses. The calls that expand the matrix do so
within 2^20 candidates for each entry.

*Order of reading.* Sets for the two parameter sets; Maps and Programs for the layout and the program; EngineText, EngineSteps,
Engine, EngineModel and EnginePath for the engine; Online, Signing, Sign, Blocking and Sessions for the sessions on bytes; Runs,
Met, Walked, Startable, Played and Honest for what joins these parts to one another and to the model; Narrow, Shorter, ShorterEngine and
PlayedKeys for key sessions; Code, Game, Returns and Joint for the games.

*What is claimed.* The tables and the program of a block are the layout and the program of Block.Joined, under the
public signs of any toss, and the final check weighs what they opened. Each call of the long engine, made in order on replies of the right form, sends the messages and
makes the tests E1 to E7 of the party of Block.Engine. A block and a request on it return, on any incoming bytes and with no
panic, the reply or the abort of this folder's specification of the bytes. The crate keeps no disk, so that specification leaves out the tests of C1 in
specs/moulin-unaided.md on stored state. These tests and the keeping of marks are the caller's, and no claim says who wrote a mark or that a block keeps the key
file of its share. The reader of tasks takes any count of attempts, and the starts then ask for 238. A party refuses a round on a reference string that lacks
the session's parts and stays as it was, which the claim states and that specification does not. In that specification an
honest block ends or stops at a test, never at a check of the channel, and a request on it ends in the signatures that pass
the coordinator's own test, which may be none. On true shares an attempt for which an offset and the rejection test pass, and
which keeps three bounds, gives a signature under each key. The game of Block.Statement.Scheme keeps its value when translated calls
form a party's messages, so its bounds hold for that game. So does the game of Block.Joined on the engine, when a block
also takes its layout and the forms that it opens from the code.

*What is not joined.* A signer's run of a block up to the loading is a path of the model's party (Composed), but no witness
in Lean reaches that round. Tosses are ideal in the model, so the signer's commitments and the rounds in which it opens them
rest on reading Prep. The nonce of round 0, the final echo and the pads, the pad on Ko among them, are not on the path either. Paths hold each
draw of the engine to the code's sampler for its law, but not to one named stream, and leave tosses and the masks of hidden
products free. Signing is correct on true shares, but no claim says that a block which ends leaves true shares. The paths in
the games have the key 0, and most of their messages are 0.

*Premises.* Words have 64 bits, and a message has under 2^61 bytes. The suite is Eighteen. A block runs on an engine and a
program that meet Box and BlockRuns, which the long engine and the crate's program meet on a reference string that its own
calls expanded. The claim on prepare asks for at most 656 ciphertexts in the layout and at most 2^32 keys in that string, and does not count the keys afterwards. Key
sessions are claimed on the short engine alone, and a test at build time, which is not translated, keeps them off the long one.

*Scope of the bounds.* They hold in lenient set-ups, which take the model's step on values that the code does not take, for
one try of key generation, one parameter set, static corruption, classical random oracles, ideal preprocessing, a trusted
coin, and ideal channels or the model's real messages. At most 2^60 attempts are requested, from blocks that hold at most 2^60
or 2^64. A request names one attempt, no attempt is void, and a message counts as signed from round 1.
The games take any bytes as M': a key file counts as one more message, and for a pre-hashed M' no term counts a collision of its hash.
That game runs calls of moulin-unaided at the sets of this crate, and nothing of src/block.rs, src/program.rs or the engine. The
joined game has the model's engine in place of ideal preprocessing and the trusted coin, with committees fixed ahead, void
attempts that no one may request, and ideal channels, tosses, reference string and pads. It runs src/placement.rs,
src/program.rs and src/maps.rs to learn a block's layout, the forms that it opens and its refusals. The model's party draws and
computes the shares, and the model gives the kept rows, the live attempts and the weights of the final check, so keep, weigh
and the transposes are not run. It runs nothing of src/block.rs or of the engine's code. No claim carries a bound to the sessions on bytes,
or says that draws from streams have the model's distributions, or that the tests of an honest block pass.

*The bounds.* Forgery is existential. One ending is MLWE and SelfTargetMSIS of ML-DSA-65, and the other is forgery from the key
alone, with t shown in full, and recovery of the key. In numbers a chance Y there becomes 1.06 Y^0.9991 up to 1.37 Y^0.9976,
with Y raised by at most 2^-300, plus 2^-71 and at most 1.05 times 2^-128 in the first game. In the joined game, at up to 2^60 or 2^64 runs, this term and the
engine's hiding terms take a factor 1.0001 or 1.0012, and 2^-69 or 2^-66 is added. The joined game adds terms for the engine's own instances:
six of ring-LWE for each run of a party, two of module-LWE for each run and honest place in a committee, and 32 for each place. No claim bounds the work of the solvers, covers a copied session or a
repeated fresh string, or gives a bound in a strict set-up.

*Outside.* The compiler, the translators, the models of Rust's library and of streams, and that allocation succeeds. The
translation reads the build under cfg lean with checks on overflow, which drops
lazy tables and the clearing of stacks. That build has a plain box in place of the wiped one, and starts a block by Prep::new in
place of Prep::long, which has the same body. The pointer to a supplied map is read
as the two functions of the map
(Rust/MoulinMPC/Models). Time, wiping, the features for tests and vectors with the plain engine and the suite Ten, and the call reads of
a map, which only tests use. -/
namespace Refine.MoulinBlock

/-- The parameter sets, the thresholds and the suite. -/
def Settled : Prop := Sets ∧ Constants ∧ Fitting
/-- The two maps of the nonce with their transposes. -/
def Maps : Prop := Mixes ∧ ∀ [moulin_unaided.Ext], Sums
/-- The layout and the program, which meet what a block asks of them. -/
def Staged : Prop := ∀ [moulin_unaided.Ext], Programs ∧ Runs.Meet
/-- The long build of the lattice engine. -/
def Lattice : Prop := ∀ [moulin_unaided.Ext], Engine.Runs ∧ Engine.Fields ∧ Engine.Decodes ∧ Engine.Strings
/-- Lifting and the online rounds that read the parameters. -/
def Steps : Prop := ∀ [moulin_unaided.Ext], Lifting ∧ OpenV ∧ OpenCheck
/-- The block and the request on bytes, the task, the reference string, and the key sets. -/
def Sessions : Prop := ∀ [moulin_unaided.Ext], Blocks ∧ Signs ∧ ReadsTask ∧ Lends ∧ Lent ∧ Apart
/-- At each seat the engine and the program meet the premises of the claims on a block, and these can be met together. -/
def Fitted : Prop := Met.Seats ∧ ∀ [moulin_unaided.Ext], Met.Seated ∧ Met.Boxed ∧ Met.Able ∧ Startable
/-- What joins this folder's specifications to the model. -/
def Joined : Prop := Played ∧ ProgramsMet ∧ Runs.Outputs ∧ Engine.OnDraws ∧ Engine.OnStreams ∧ Engine.OnPath ∧ Engine.FirstDrawn ∧
  MoulinUnaided.Engine.Tables ∧ MoulinUnaided.Engine.Tells ∧
  Engine.Runnable ∧ Met.Walked ∧ Met.Composed ∧ Met.Lanes ∧ Met.Handed ∧ Honest.Runs ∧ ∀ [Grade], Honest.Joinable
/-- Key generation and resharing, which Refine.MoulinUnaided ties to the model of batches, in the model with blocks. -/
def KeySessions : Prop :=
  Shorter.Programs ∧ Shorter.Parties ∧ Shorter.OnPath ∧ Shorter.Runnable ∧ Shorter.Placed ∧ PlayedKeys ∧ ∀ [Grade], Storable
/-- The games on code, and their bounds. -/
def Games : Prop := SameGame ∧ SameWire ∧ Returns
def Bounds : Prop := Carried ∧ InNumbers ∧ CarriedOnWire
/-- The joined game on code, its bounds and its witness. -/
def Jointly : Prop := Joint.SameLayout ∧ Joint.SameGame ∧ Joint.Carried ∧ Joint.Playable
def Claim : Prop := Settled ∧ Maps ∧ Staged ∧ Lattice ∧ Steps ∧ Sessions ∧ Fitted ∧ Joined ∧ KeySessions ∧ Games ∧ Bounds ∧
  MoulinUnaided.Playable ∧ Delivers ∧ Forges ∧ Jointly
end Refine.MoulinBlock
