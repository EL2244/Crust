import Refine.Stateless.Statement.Parts
import Refine.Stateless.Statement.Steps
import Refine.Stateless.Statement.Calls
import Refine.Stateless.Statement.Sets
import Refine.Stateless.Statement.Game
import Refine.Stateless.Statement.Forger
import Refine.Stateless.Statement.Bodies
/-!
# The crate nunatak-stateless refines the sessions of four parties: the claim

**What is tied.** The Rust of code/nunatak-stateless, translated by Charon and Aeneas (Rust/NunatakStateless), against the Lean
model Stateless. The pieces, the shift, the index, the tests, the response, the signature and the tags are the model's
(Pieces, Tests, Tags). Requests, the rule on lists and facts, and steps 6 to 9 give, on all incoming bytes, the messages, facts,
signature and kind of abort of Statement/Messages and Statement/Requests (Evaluates). A party's answer, its rounds and links, the
coordinator, the stored keys and the dealer's import are as Statement/Calls says, and the calls that it lists return (Calls).
These claims hold for all stored keys that decode: with or without names, with pair keys or sets of key tags missing, and with
any values in the sets. In a session for attempts under a named key, an evaluator's message to the dealer in the reply with the
proofs ends with the hash of the key tags with which it proves, so that the next view fixes them, unless one name stands for two
pair keys or the hash of views collides; later views are not followed (Statement/Sets, Fixes). The game on the code
(Statement/Game) carries the model's bounds to the code, apart from the chance of a forged cookie or MAC (Simulates, Carried,
Counted, Secure), and Statement/Forger takes that chance to the MAC as a PRF (Forged, SecurePrf). src/oracle.rs computes what Statement/Bodies says, and its bodies meet the laws Runs and Draws (Joins).

**Premises.** Words have 64 bits. Requests have under 2^40 bytes, the claims on a start take a session's message of at most 2^16 bytes and at most 5120 facts, which each request that is read meets, and the coordinator has an
order of under 2^20 triples and takes at most 2^20 calls after new, with no setter. The outside calls return the values of an Oracles and a Streams, which the crate's
own bodies do if every stream holds enough values to keep (Plenty, assumed). The claims on sealing a round take the sizes of
its messages as premises.

**How far Secure reaches.** The game calls start, prepare_attempts, the four steps and reported, and not Party::answer: Calls
shows apart that answers run these calls. It refines Stateless.Statement.Sessions, in which steps 1 to 5 are ideal, and
does not carry the model of those steps (Stateless.Steps). One party of four is corrupt from the start, and the
adversary is classical. The stored keys are ideal and fixed: no pair key or set of key tags is missing, and both givers'
sets are true, which keys from key generation need not meet. The game does not read the names of pair keys, so it shows nothing
of what a name binds, or of keys that a repair changes. A message counts as approved once a session on it passes step 5:
the game reads neither the caller's approval nor the form of the message (its messages are any bytes in the place of M', and only Calls with Evaluates shows that a party answers only on the M' of its caller's context and message), and the threshold of two honest answers is assumed. The dealer's start reads
no fact, so a corrupt evaluator can draw its item tags from an honest dealer in a session that does not pass; no move shows
this. The values of the seeds are uniform
tables and the key's digest is fixed, so the game has no instance at the crate's own hashes and no term for KMAC as a PRF on the seeds.
Statement/Sources states, apart from the game, that the samplers read distinct inputs and give uniform values on a uniform stream. The term forgery is at most the MAC's advantage as a PRF
under six uniform keys plus one guess for each move that asks for a session for attempts. The program of this advantage draws its tables of pieces and tag keys
whole; that of Statement/Demand draws them on demand. No term pays for the other uses
of these keys in the crate, which Statement/Forger lists: in the key's digest and the digest of stored keys, and for pair keys on links, in proofs, on notices
of refusal, on the key tags that key generation sends and in public names. The model's terms keep their
premises: the hedged stock signer with all of t shown, and ExpandA's matrices, on which fine is small and MLWE hard. ExpandA is cut at 336 candidates for each
entry: on a seed that needs more, the missing coefficients are zero and no party exists, and no claim here bounds the chance of such a seed. A party
keeps no count, so the bound with no cap is the one that binds it. It counts 2^20 attempts, and so 2^22 terms of MLWE, for each
move that asks for a session for attempts, refused and repeated ones too.

**The witnesses.** The honest run signs if its challenge has 49 coefficients, a premise that is met at one point alone (ρ, s, t
and w₁ zero, where anyone can sign): no claim says that an honest run signs at a drawn key. One witness plays a fact under two
directed MACs, and one a corrupt E₂ at step 7. None plays a corrupt E₁, steps 8 and 9 against a corrupt evaluator, a refusal at
E₂, or a dealer that adds errors. Most witnesses of the premises take zero pair keys, which no stored bytes hold, and one shows
keys that meet the premises on the dealt values and load at each party. The controls on forged cookies and MACs that have a
figure run the forger and the model's parties, and no call of the crate. No witness has a round of the proofs pass, so none meets
the premises of the claims on the hash of key tags; ties/test/stateless-run.sh plays these rounds, under named keys too, and does not test the value of the hash.

**Outside.** What steps 1 to 5 compute and send (the adder on its plans, the three proofs and their salts): these rounds are
shown to return, to make their last checks and to leave the rest of a run alone, and not to pass on honest input. Also the
secrecy and authenticity of links, key generation with no trusted party and keys::pair_name (see Refine/StatelessKeygen), progress, the
bytes of the coordinator's requests with their stamps, its test that an answer names the open request (without which a stamp has no effect), what rekeyed changes, its setters and readers, keys::generate, the notices of refusal,
src/reference.rs, the feature cheat, the security of KMAC and cSHAKE, wiping, and time.
The trusted base is the compiler, Charon, Aeneas with its library, code/tools/translate.py and the models of Rust/Std.
-/
namespace Refine.Stateless

/-- The claim of the tie. -/
def Claim : Prop := Pieces ∧ Tests ∧ Tags ∧ Evaluates ∧ Calls

end Refine.Stateless
