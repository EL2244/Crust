import Refine.Nunatak.Statement.Check
import Refine.Nunatak.Statement.Relations
import Refine.Nunatak.Statement.Dealer
import Refine.Nunatak.Statement.Meets
import Refine.Nunatak.Statement.Signer
import Refine.Nunatak.Statement.Total
import Refine.Nunatak.Statement.Whole
import Refine.Nunatak.Statement.WholeLink
import Refine.Nunatak.Statement.Completes
import Refine.Nunatak.Statement.EngineServed
import Refine.Nunatak.Statement.Keygen
import Refine.Nunatak.Statement.Import
import Refine.Nunatak.Statement.KeygenGame
import Refine.Nunatak.Statement.JoinedLink
import Refine.Nunatak.Statement.KeygenServed
import Refine.Nunatak.Statement.KeygenBind
/-!
# The crate nunatak refines the model of its engine: the claim on batches and key generation

**What is tied.** The Rust of code/nunatak against Nunatak/Engine. The prover and the two verifiers of src/proof.rs
are the model's check, level by level, over any field whose trait meets its laws, as GF(2^256) does (Checks, GfLaws). The
tables of the relations are the model's (Tied). The dealer gives the model's message on each tagged request whose plan names no old nonce twice (Dealt). A signer
takes its part and each body on all bytes as the model's signer does, with the pads and MACs of the model's link of bytes, and
ends with the model's roundings, masked high bits and tags (Begun, Signs, Takes, Wired). Each call of src/party.rs returns from
each state that calls reach, and changes the marks and the names seen as stated (Totals). In key generation the private step
advance and the call finish take the step of the model's honest party (Generates), those of an import, which the model lacks, do
what Statement/Import states (Imported), the rounds wrap advance in the digest of a run and its test (Bound), and the calls of
Listed form the own seed from the job and the list and give that list to round 1 (Listing). The game
on the code with real batches (Statement/Whole) carries the bounds of the model with its engine to the code. For key generation,
Statement/KeygenGame does the same on advance and Statement/KeygenLinked on the public calls, both over ideal links in rounds 0
and 1, and Statement/KeygenBound over the links that the crate asks for. Statement/Joined and JoinedPublic state one game from
key generation to a signature, over the ideal links, and Statement/JoinedBound over the links that the crate asks for.

**Premises.** Words have 64 bits, messages and identity keys have under 2^30 bytes, and messages to sign under 2^29. A party is made from a key
of the model (KeyOk) and has taken part in fewer than 2^20 batches (Room), and the game runs fewer than 2^20 calls. A proof has
at most 2^24 slots and relations (Capped), its streams hold the draws that it makes (Plenty), and its coins are those of the
model (Agrees). The outside calls meet laws (Seeded, Answers, Serves, Defined, and Runs of key generation), which the crate's
own src/hash.rs meets where the streams of KMAC and cSHAKE hold enough values to keep, and ML-KEM returns and agrees. In the
game, the hedge and the oracles of a batch are stand-ins: the crate's own hedge does not meet the game's law, and no term pays
for that step.

**Outside.** The security of KMAC, SHA3 and ML-KEM, which the bounds hold as terms or take as random oracles; memory, copies
or rollbacks of a party's state, a party made again from its share (its calls return, but no game has that move), the feature cheat, wiping, and
time. The trusted base
is that of Refine/Nunatak/Statement.
-/
namespace Refine.Nunatak
open Engine Engine.Exchange

/-- The claim on the calls of a batch and of key generation. -/
def EngineClaim : Prop :=
  Check.Checks ∧ (∀ [nunatak.Ext], Check.GfLaws) ∧ Tied ∧ Engine.Dealt ∧ Codes ∧ Coded ∧ Begun ∧ Exchange.Signs ∧ Exchange.Stays ∧
    Rounded ∧ Normals ∧ Takes ∧ Wired ∧ Valued ∧ Exchange.Local ∧ Totals ∧ Keygen.Generates ∧ Keygen.Imported ∧ Keygen.Bound ∧
    Keygen.Listing

end Refine.Nunatak
