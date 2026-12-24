import Refine.MoulinMajority.Statement.Coordinator
import Refine.MoulinMajority.Statement.Game
import Refine.MoulinMajority.Statement.Party
import Refine.MoulinMajority.Statement.Selector
import MoulinMajority.Model.Bytes.CleanBound
open Refine.Moulin MoulinMajority MoulinMajority.Clean MoulinMajority.CleanOnBytes MoulinMajority.ManyKeys
/-! # Majority Moulin: the translated code refines the model

The claims cover the calls that run the protocol with the sealed layer off: start, round, confirm and disclose of key
generation, resharing and batches, sign and round of an online phase, the reading and writing of committees and shares, and
the coordinator's rounds, identification, decoder and selector. They fix the bytes that a call sends, the shares that it
stores, the kind of each abort, and that it returns. Parties take every string as a reply. The other premises stand at the
claims: 64-bit words, requests and messages under 2^60 bytes, caps on the caller's lists, sizes and replies at the
coordinator, the set of the batch's task at its starts of phases and at complaints, and the sizes of a committee at the selector. The claims see a session
through its calls alone, so they do not say that an old party of a resharing empties the field with the pair keys of the run, which Refine.MoulinSealed claims.
The modules sealed, key_file and host, and calls
that serve other crates, such as those that take a caller's nonce or keys, stand under no claim here. A call of sealed, of
key_file or of such a hook on the same key lies outside the bounds. The coordinator's side of key generation and resharing,
and its forming of signatures, follow the specification in Statement/CoordinatorRounds, which has no twin in the game. It
takes messages under 2^59 bytes, and identify out of turn is only said to return.

The hash functions are the tables of the model, where each stream of ExpandA has enough values, and ML-KEM is any scheme
with the lengths of ML-KEM-1024 that calls no table, whose calls return and refuse a key without reading the coins. Hashes
shows that all such calls are those of a table. The bounds draw the game's functions, with H at 256 bytes and ExpandA as whole
matrices, beside fixed further bytes (Rest), and none is carried to a game that draws SHAKE128, or SHAKE256 past byte 256, at
random. A win against the code is a win in the model's game on bytes, so the
bounds of that game hold on the code. A forgery is a signature on a new message under the model's verifier, whose
SampleInBall reads 256 bytes. No claim bounds an advantage or a running time, and only Solvers, under its own limits, makes the solvers of a quantum attacker
quantum programs. Identification is exact after a request to disclose, up to Clash, a collision of hashes on
inputs that Hashes names. No claim bounds its chance, and the chance that a cheater is named is proved for the model alone. -/
noncomputable section
namespace Refine.MoulinMajority
open _root_.MoulinMajority Refine.Moulin Shared.Games Moulin.Proof Common
open Common (Sends)

/-- The bounds in closed form, on a forgery (by its message, or by its mu) and on a key or a share. x holds the advantages
of the solvers of MLWE, SelfTargetMSIS and ML-KEM. An attacker makes M moves that are no calls of a hash function, and n calls of them,
or n quantum calls in d layers beside h classical calls. -/
def Unforgeable : Prop := System.Platform.numBits = 64 → ∀ (G : Setup) (k : Kit G) (r : Rest) (M : ℕ) (onMu : Bool),
  k.Ok → Laid G → Sized k.K → Reach G M → Sizes G (2 * M) →
  let wins (A : Moulin.Adversary G Win) := chance k r (fun X w => w.Won X onMu) A
  let x (A : Moulin.Adversary G Win) := let B := (Moulin.relay k Win).run A; bound G (MoulinMajority.reduced (k := k) B) + kemTerms' (k := k) (adversaryWins onMu) B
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
  let wins (A : Moulin.Adversary G Win) := chance k r (fun X w a => w.Won X onMu a ∧ KeyOnly.Counts all a) A
  let x (A : Moulin.Adversary G Win) (e : ℝ) := let B := (Moulin.relay k Win).run A
    KeyOnly.bound G all (MoulinMajority.reduced (k := k) B) e + kemTerms' (k := k) (KeyOnly.stock all onMu) B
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
end Refine.MoulinMajority
