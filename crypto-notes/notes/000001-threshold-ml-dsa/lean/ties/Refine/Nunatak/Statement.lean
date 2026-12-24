import Refine.Nunatak.Statement.Parts
import Refine.Nunatak.Statement.Adder
import Refine.Nunatak.Statement.Steps
import Refine.Nunatak.Statement.Agrees
import Refine.Nunatak.Statement.Party
import Refine.Nunatak.Statement.Game
import Refine.Nunatak.Statement.Link
import Refine.Nunatak.Statement.Bodies
/-!
# The crate nunatak refines Nunatak: the claim of signing

**What is tied.** The Rust of code/nunatak, translated by Charon and Aeneas (Rust/Nunatak), against the Lean model
Nunatak. The values of a nonce and an attempt, the round's index, the commitment, the tags on vectors and the polynomial
tag on η in GF(2^256) are the model's (Pieces, Tags); the adder's calls are the model's local steps, and its whole run gives the
model's messages and the rounding (Adds); each step of src/online.rs, on all incoming bytes, gives the reply, the next state and
the kind of abort of Statement/Steps (Steps), and these are Protocol.parties's steps for that signer (Agrees), whose messages the
bytes carry one to one (Reads); each signing call of src/party.rs, on all incoming bytes, is a program of Statement/Wire over
the model's steps, keeps a relation between the party, its notes and the model's state, and returns (Parties). The game on the
code (Statement/Game) carries each bound of the model to the code, apart from the chance of a forged MAC (Simulates, Carried,
Counted, Secure); src/hash.rs computes what Statement/Bodies says, and its bodies meet the law Runs (Joins).

**Premises.** Words have 64 bits. Messages to sign have under 2^29 bytes, messages between signers under 2^40, and a party
holds under 2^20 batches and at most 2^26 nonces and attempts before it keeps a batch. The outside calls of src/hash.rs return the values of an Oracles (Runs), which the crate's own
bodies do where the streams of KMAC hold enough values to keep (Plenty). The MAC is any function of 32 bytes: its security is
the advantage of the forger of Statement/Link in the game of a MAC under many keys (Forged, SecureMac), or that of a
program in telling the MAC from a random function, plus 2^-256 a test (Guessed, SecurePrf).

**Outside.** The engine that prepares a batch and key generation, which this game takes as ideal (Statement/Engine states
them, and the game with real batches), the security of KMAC as the expansion and as the
MAC, copies or rollbacks of a party's state, wiping, and time. In the game, the host itself refuses to keep one batch name
twice. The whole run of the adder is a driver written in Statement/Adder, and its draws read streams of KMAC, so the model's
claims on uniform seeds reach the code only if these streams count as uniform. The trusted base is the compiler, Charon, Aeneas with its
library, code/tools/translate.py and the models of Rust/Std.
-/
namespace Refine.Nunatak

/-- The claim of the tie of signing. -/
def Claim : Prop :=
  Pieces ∧ Tags ∧ Adds ∧ (∀ [nunatak.Ext] (S : Setting) (L : Link), Macs L.mac → Steps S L) ∧ Agrees ∧ Reads ∧ Parties

end Refine.Nunatak
