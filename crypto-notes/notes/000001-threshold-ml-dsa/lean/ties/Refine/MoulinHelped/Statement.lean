import Refine.MoulinHelped.Statement.Coordinator
import Refine.MoulinHelped.Statement.Game
import Refine.MoulinHelped.Statement.Party
import Refine.MoulinHelped.Statement.Selector
import MoulinHelped.Model.Bytes.CleanBound
open Refine.Helped MoulinMajority MoulinHelped MoulinHelped.Clean MoulinHelped.CleanOnBytes MoulinHelped.ManyKeys
/-! # Helped Moulin: the translated code refines the model

*Calls.* The claims cover the calls that run the protocol with the sealed layer off: start, round, confirm and disclose of key
generation, resharing and batches with their deposit, the start and the rounds of six-round and four-round phases, the reading
of committees, the reading and writing of shares, and the coordinator's rounds, collection of the deposit, identification,
decoder and selector. They fix the bytes that a call sends, the shares that it stores, the kind of each abort as this folder's
session programs name it, and that the call returns. One claim is weaker: identify out of turn is only said to return.
Any T of the picked parties meet the claim on pick_signers. Parties take every
string as a reply, and all run this one build. The other premises stand at the claims: 64-bit words, requests and messages
under 2^60 bytes (2^59 at the coordinator), caps on the caller's lists, sizes and replies at the coordinator, and the sizes of a
committee at the selector. The coordinator's side of key generation and resharing, its share and sum in a four-round phase,
and its forming of signatures follow this folder's specification, which has no twin in the game and no link to correctness.

*Bounds.* A win against the code is a win in the model's game on bytes, for forgery, for recovery of a key or a share, and
against key consistency. Its bounds on these hold on the code. Those on forgery and secrecy end at MLWE and SelfTargetMSIS, or
at key-only forgery of ML-DSA-65 with t shown and at most 55 hints, with key recovery for secrecy. All hold terms for the
IND-CCA security of ML-KEM (for many keys in the closed forms, and for one key, times k.m and the hosts, in Bounded), for a failed Decaps and for two equal
ciphertexts. A forgery is a signature on a new message under the model's
verifier, whose SampleInBall reads 256 bytes. A share is its first 2,816 values mod P or 1,280 values mod q; tags and batches
are no target. Approvals, the combined bound, strong unforgeability and the bound from EUF-CMA of stock ML-DSA-65 are not
carried. No claim here bounds an advantage or a running time; Solvers names circuits for some solvers of a quantum attacker.
Identification is exact after a request to disclose, up to Clash: a collision of Hash or of 64 unlabelled bytes of H in the
digest of a message, or of G at the label seed, on inputs that Hashes names. No claim bounds its chance, and the chance that a
cheater is named is proved for the model alone.

*Outside.* The sealed layer, which is the crate's default and the form of all measured rows, key files, the rule that chooses
the kind of a phase (Fallback), the calls that only read a field, the making of a committee from its keys, and the calls that
serve other crates. A call of sealed, or one that starts a phase on a key file, on the same key or batch voids the bounds.
The driver of the crate's tests goes through sealed also with the layer off, so it lies outside. No witness runs
a helper's deposit, a resharing, or the coordinator's code to a ready batch. The module host of moulin-majority and FourRounds::key_file have no claim here.

*Trusted.* The hash functions are the tables of the model, where each stream of ExpandA has enough values, and a draw that runs
out of words gives 0. ML-KEM is any scheme with the lengths of ML-KEM-1024 that calls no table, while the real one calls
SHA3-512, SHAKE256 and SHAKE128. Its calls return, and the refusal of a key does not read the coins. Hashes shows that all such
calls are those of a table. The bounds draw the game's functions, with H at 256 bytes and ExpandA as whole matrices, beside
fixed further bytes (Rest), and none is carried to a game that draws SHAKE128, or SHAKE256 past byte 256, at random.
The claims rest on twelve hand-written calls of Rust.MoulinCore.Models (hashes, streams and secret vectors),
most of which cannot fail, and on all that Refine/MoulinCore/Statement.lean lists as outside:
allocation that succeeds, wiping, the compiler and the translators. Refine.MoulinCore.refines joins the hash
calls to Keccak one by one, for parts under 2^61 bytes, and no theorem puts those bodies into these claims. Core holds a copy
of that folder's readings over this model and states no claim. The statements import HoldsP and HoldsQ alone from it. -/
noncomputable section
namespace Refine.MoulinHelped
open _root_.MoulinHelped Refine.Helped Shared.Games Moulin.Proof Common
open Common (Sends)

/-- The bounds in closed form, on a forgery (by its message, or by its mu) and on a key or a share. x holds the advantages
of the solvers of MLWE, SelfTargetMSIS and ML-KEM. An attacker makes M moves that are no calls of a hash function, and n calls of them,
or n quantum calls in d layers beside h classical calls. -/
def Unforgeable : Prop := System.Platform.numBits = 64 → ∀ (G : Setup) (k : Kit G) (r : Rest) (M : ℕ) (onMu : Bool),
  k.Ok → Laid G → Sized k.K → Reach G M → Sizes G (2 * M) →
  let wins (A : Helped.Adversary G Win) := chance k r (fun X w => w.Won X onMu) A
  let x (A : Helped.Adversary G Win) := let B := (Helped.relay k Win).run A; bound G (MoulinHelped.reduced (k := k) B) + kemTerms' (k := k) (adversaryWins onMu) B
  (∀ A n, (∀ i, Law.Calls Call.isOra (A i) n) → Sends Call.isOra A M → n + 2 * M ≤ 2 ^ 258 →
    let c : ℝ := 2 * (n + 2 * M : ℕ) + own (2 * M)
    wins A ≤ x A + 5 * c / 2 ^ 256 + 7 * c ^ 2 / 2 ^ 512) ∧
  ∀ (A : Quantum.Attacker (Party G → Bytes) (Call G) Call.Reply Win) n d h, A.Caps Call.isOra 1 n d h → Sends Call.isOra A.shadow M →
    n + d + (h + 2 * M) ≤ 2 ^ 258 → let c : ℝ := 2 * (h + 2 * M : ℕ) + own (2 * M)
    wins A.shadow ≤ (4 * √(d * n / 2 ^ 256) + 6 * √(2 * d * n * own (2 * M) / 2 ^ 512) +
      √(x A.shadow + 5 * c / 2 ^ 256 + 6 * c ^ 2 / 2 ^ 512 + 2 * Mix.price (3 * n) (3 * d) c (1 / 2 ^ 512))) ^ 2

/-- The same bounds from key-only forgery of ML-DSA-65 with t shown, for signatures with at most 55 hints, and from key recovery if
all is set. -/
def FromKeyOnly : Prop := System.Platform.numBits = 64 → ∀ (G : Setup) (k : Kit G) (r : Rest) (M : ℕ) (all onMu : Bool),
  k.Ok → Laid G → Sized k.K → Reach G M → Sizes G (2 * M) →
  let wins (A : Helped.Adversary G Win) := chance k r (fun X w a => w.Won X onMu a ∧ KeyOnly.Counts all a) A
  let x (A : Helped.Adversary G Win) (e : ℝ) := let B := (Helped.relay k Win).run A
    KeyOnly.bound G all (MoulinHelped.reduced (k := k) B) e + kemTerms' (k := k) (KeyOnly.stock all onMu) B
  (∀ A n, (∀ i, Law.Calls Call.isOra (A i) n) → Sends Call.isOra A M → n + 2 * M ≤ 2 ^ 258 →
    let c : ℝ := 2 * (n + 2 * M : ℕ) + own (2 * M)
    wins A ≤ x A (c / 2 ^ 512) + 5 * c / 2 ^ 256 + 7 * c ^ 2 / 2 ^ 512) ∧
  ∀ (A : Quantum.Attacker (Party G → Bytes) (Call G) Call.Reply Win) n d h, A.Caps Call.isOra 1 n d h → Sends Call.isOra A.shadow M →
    n + d + (h + 2 * M) ≤ 2 ^ 258 → let c : ℝ := 2 * (h + 2 * M : ℕ) + own (2 * M)
    wins A.shadow ≤ (4 * √(d * n / 2 ^ 256) + 6 * √(2 * d * n * own (2 * M) / 2 ^ 512) +
      √(x A.shadow ((√(c / 2 ^ 512) + 2 * √(2 * d * n / 2 ^ 512)) ^ 2) + 5 * c / 2 ^ 256 + 6 * c ^ 2 / 2 ^ 512 +
        2 * Mix.price (3 * n) (3 * d) c (1 / 2 ^ 512))) ^ 2

structure Claim : Prop where
  party : PartyClaim
  coordinator : Coordinator.CoordinatorClaim
  selector : Plan.SelectorClaim
  transfer : Transfer
  bounded : Bounded
  unforgeable : Unforgeable
  fromKeyOnly : FromKeyOnly
end Refine.MoulinHelped
