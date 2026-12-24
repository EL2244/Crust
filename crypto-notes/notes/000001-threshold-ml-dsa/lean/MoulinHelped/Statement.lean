import MoulinHelped.Model.ShortChallenge
import MoulinHelped.Model.Coordinator
import MoulinHelped.Model.Correct
import MoulinHelped.Model.Solvers
import MoulinHelped.Model.LightSimulator
import MoulinHelped.Model.Bytes.CleanBound
import MoulinHelped.Model.Bytes.Combined
import Common.Ladder.Statement.Forgery
import Common.KeyOnly.Statement.Recovery
import Common.Hops.Statement.Reduction
/-! # Helped Moulin: the claims

The game is in `Model/Game`. The adversary is the network and the coordinator, and it holds at most f parties of each committee,
fixed before the game. The committee fixes f below T with 2 f + 1 ≤ N. A batch runs on T signers and on helpers, and the signers
then sign alone. The adversary starts runs at honest parties (key generation, batches, resharing, online phases) and gives them each
reply. The steps of an honest party are in `Model/Party`, `Model/PackedParty`, `Model/Online` and `Model/Fast`. Channels are ideal there: pairs of honest
parties share uniform streams, and a tag is an entry in a log. `Model/Bytes` has the same game on bytes, over ML-KEM and hash functions.
The list of committees is fixed before the game, no party sits in two of them, and each is fit, whether or not it ever holds a key
(`Setup.Ok`). On bytes a new party starts only on a sharing that an honest party has stored.
A message counts as signed under a key once each honest signer of one batch has sent the first message of one online phase
on it (`State.Signed`). A forgery is given decoded and is tested by Verify_internal with at most 55 hints. Strong unforgeability
is claimed in `Strong`. Corruption during the game is not claimed.
This is the form without the sealed layer, and no party erases. The loss charges the setup's cap on runs,
which no premise of `Classical` bounds. Replies are read as values of any length.
The quantum term for two messages with one μ reaches 1 from about 2^170 calls, if these are classical or in full depth. No bound on the key-only advantage lies under a search among challenges, near n / 2^226 for n classical calls, two for each try (2^-98 at 2^128), and, by estimate, d n / 2^225 for n calls in d layers (`MoulinMajority/AnyDepth/Terms` counts one call a try, for SelfTargetMSIS). Read at each key, it puts the terms of the keys at 1 from about 2^226 classical calls or d n = 2^225 for one key, and from 2^203 or 2^202 for 2^23 keys (code/calc/terms/search_floors.py).
The error of 2^-169 a run is about 2^-98 at 2^64 batches of 128 parties and 2^-79 at 2^90 runs, above the 2^-110 of 2^23 keys.
A fast online phase has four rounds, and the six rounds of majority Moulin stay as a fallback. A cheating signer can spoil each fast online phase with
no failure counted, and a finding may be a set of points that names nobody. Blame counts under reported keys alone.
By the move peek the adversary learns which step a fast phase would send next, with no change of state. No witness on bytes has a helper that deposits
in a whole run, or pads other than 0. Further claims stand in `Model`: Steps, Check, CorrectFast, Further, Tight, SumsOpen and Bytes/ManyKeys.

The main claim bounds forgery by key-only forgery of stock ML-DSA-65 with all of t shown, on ideal draws. That is at most its
EUF-CMA advantage under the standard's public key, and at most its own MLWE and SelfTargetMSIS advantages. Key generation draws
FIPS 204's key and refuses about 4% of keys by two tests, at no cost in the bound. The factor 1.07 pays mainly for the
rejection step. H and ExpandA are random oracles. The model also reads the parameter
row, Pick, parts of the ideal and the simulated signer, MLWE and SelfTargetMSIS in `Moulin/Model` (Functions, IdealSigner, Reduction, Problems), and these two
signers in `MoulinMajority/Model` (IdealSigner, Reduction).

Calls are counted here, and work is not. The reductions read their private oracles point by point and draw no table of a hash
function. In their plain form they draw, in each run, streams for all pairs of parties of the game. The reductions over the light simulator
(`Model/LightSimulator`, `LightForger`) have the same distributions and draw streams for the pairs of a session's at most 256 parties,
and at a disclosure, the streams for the honest parties outside the session, which the reply of the game holds.
A session draws 38 streams of 2^21 pairs of values for each ordered pair, up to twice (2^41.25 pairs at 128 parties), and an abort about
2^33 bits for each party outside it. Each message of a fast phase draws 2^21 pairs. They also draw the coins that give ρ, exact discrete Gaussians, a coin with the public chance of
acceptance, and on bytes the streams of an audited dither given its value. Against a quantum adversary they answer from the points
that they have written (16 for each attempt) in quantum-accessible memory, and their private oracles assume a quantum-secure
pseudorandom function, for which no bound has a term. `Algorithms` names the quantum circuits of the solvers on bytes. `Counted` counts steps on bytes, for the
lattice solvers and the key-only forger, under listed premises, and `Threshold` has the tie to the common game. `Approvals` counts
approvals, `Live` shows that a network signs, and `Fallback` has the rule for falling back to six rounds, over ideal
channels alone. `Release` has the cover on sums, apart from the game. Each folder states its own limits. -/
noncomputable section
namespace MoulinHelped
open Common Finset MoulinMajority

/-- The adversary outputs a signature that the stock verifier accepts under a stored key, on a message that was not signed. -/
def forgery (G : Setup) (A : Adversary G Win) : ℝ := (game (KeyOnly.stock false false)).chance A
/-- The reduction for key number κ. It runs the adversary once under the simulator (`Model/Claims`), makes all other keys as the
ideal signer does, and answers for key κ from ρ, A and t alone (`MoulinMajority/Model/Reduction`, `Model/KeyOnly`). -/
def forger (G : Setup) (κ : ℕ) (A : Adversary G Win) : Ladder.KeyOnly .rom := KeyOnly.forger G.caps (KeyOnly.inner G false κ A)
/-- The loss: 2^-329 + 2^-169 for each run at an honest party, and for each key a factor, the power 511/512 and 2^-133. -/
def loss (G : Setup) (adv : ℕ → ℝ) : ℝ :=
  G.maxRuns / 2 ^ 329 + G.maxRuns / 2 ^ 169 + ∑ κ ∈ range G.maxKeys, (1.07 * adv κ ^ (511 / 512 : ℝ) + 1 / 2 ^ 133)
/-- A classical adversary with n calls of the oracles and M other moves, within the caps: 2^23 keys, 2^64 batches, 2^64 attempts,
2^90 moves and 2^258 calls. The hash terms pass 1 from about 2^256 calls on, and the terms of the keys sooner (header). -/
def Classical (G : Setup) (A : Adversary G Win) (n M : ℕ) : Prop :=
  G.Ok ∧ Clean.Sizes G M ∧ n ≤ 2 ^ 258 ∧ (∀ i, Law.Calls Move.isOra (A i) n) ∧ Sends Move.isOra A M
/-- The chance of an input of H that begins with its own value, and of two messages with one μ. -/
def fixedPoint (n M : ℕ) : ℝ := (n + 4096 * (M + 2)) / 2 ^ 512
def collision (n M : ℕ) : ℝ := (n + 1024 * (M + 2)) ^ 2 / 2 ^ 513

/-! ## Unforgeability -/
/-- From key-only forgery of stock ML-DSA-65, with t shown. -/
def Unforgeable : Prop := ∀ G A n M, Classical G A n M →
  forgery G A ≤ loss G (fun κ => World.rom.nma65 true (forger G κ A) + fixedPoint n M) + collision n M
/-- The same for one key. -/
def UnforgeableOneKey : Prop := ∀ G A n M, Classical G A n M → G.maxKeys = 1 → forgery G A ≤
  1.07 * (World.rom.nma65 true (forger G 0 A) + fixedPoint n M) ^ (511 / 512 : ℝ) + G.maxRuns / 2 ^ 329 + G.maxRuns / 2 ^ 169 +
    1 / 2 ^ 133 + collision n M
/-- From EUF-CMA of the stock signer with the standard's public key and at most L passes of its loop. The reduction first asks for 2^38 signatures and finds t₀ with
any solver S of linear inequalities, which is polynomial work that is not counted. -/
def UnforgeableFromStock : Prop := ∀ G A n M, Classical G A n M → ∀ L pre S, 814 ≤ L → L ≤ 2 ^ 64 →
  forgery G A ≤ loss G (fun κ => World.rom.euf65 false L (LowBits.reduce .rom pre S (2 ^ 38) (LowBits.silent .rom (forger G κ A))) +
    1 / 2 ^ 199 + fixedPoint n M) + collision n M
/-- From ML-DSA-65's own instances of MLWE and SelfTargetMSIS. -/
def UnforgeableFromLattices : Prop := ∀ G A n M, Classical G A n M →
  forgery G A ≤ loss G (fun κ => World.rom.mlwe65 (Ladder.toMlwe .rom true 55 (forger G κ A)) +
    World.rom.stmsis65 (Ladder.toStmsis .rom true (forger G κ A)) + fixedPoint n M) + collision n M
/-- Against an adversary with n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (A : Quantum.Attacker Unit (Move G) Move.Reply Win) (n d h M : ℕ), G.Ok →
  Clean.Sizes G M → n + d + h ≤ 2 ^ 258 → A.Caps Move.isOra 1 n d h → Sends Move.isOra A.shadow M → let v := Gains.quantum n d h
  forgery G A.shadow ≤ loss G (fun κ => World.rom.nma65 true (forger G κ A.shadow) + v.search 1 (4096 * (M + 2)) (1 / 2 ^ 512)) +
    v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512)
/-- The forger is the run of one layer (`Model/Solvers`). It answers an oracle call from the matrix, the coins of ρ and the written points
by a value or by one call, and makes at most 4,522 calls of its own for each move. So around a quantum adversary of the usual
model it is a quantum algorithm with one call for each of the adversary's, and with two in general. -/
def ForgerIsAlgorithm : Prop := ∀ (G : Setup) κ, ∃ ans, Hop.Reduction (KeyOnly.forging G false κ) Move.isOra (fun _ => true)
  (forger G κ) (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Moulin.Proof.Chain.Written G.caps ·.2.2.2) ans
  KeyOnly.kinds 1 4522 1
/-- The same reduction over the light simulator. -/
def lightForger (G : Setup) (κ : ℕ) (A : Adversary G Win) : Ladder.KeyOnly .rom := (LightSimulator.forging G false κ).run A
/-- It has the distribution of the forger beside each oracle, so each bound holds with it in the forger's place. It is an algorithm
with the same calls. The first bound and its quantum form are written out. -/
def LightForger : Prop := (∀ G κ A k, G.Ok → Quantum.Same (lightForger G κ A k) (forger G κ A k)) ∧
  (∀ (G : Setup) κ, G.Ok → ∃ ans, Hop.Reduction (LightSimulator.forging G false κ) Move.isOra (fun _ => true) (lightForger G κ)
    (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Moulin.Proof.Chain.Written G.caps ·.2.2.2) ans KeyOnly.kinds 1 4522 1) ∧
  (∀ G A n M, Classical G A n M →
    forgery G A ≤ loss G (fun κ => World.rom.nma65 true (lightForger G κ A) + fixedPoint n M) + collision n M) ∧
  ∀ (G : Setup) (A : Quantum.Attacker Unit (Move G) Move.Reply Win) (n d h M : ℕ), G.Ok → Clean.Sizes G M → n + d + h ≤ 2 ^ 258 →
    A.Caps Move.isOra 1 n d h → Sends Move.isOra A.shadow M → let v := Gains.quantum n d h
    forgery G A.shadow ≤ loss G (fun κ => World.rom.nma65 true (lightForger G κ A.shadow) + v.search 1 (4096 * (M + 2)) (1 / 2 ^ 512)) +
      v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512)
/-- The adversary forges, or outputs a key or the share of an honest party. -/
def breach (G : Setup) (A : Adversary G Win) : ℝ := (game (KeyOnly.stock true false)).chance A
/-- The second reduction for key number κ finds a key among the adversary's outputs, and signs a random message with it. -/
def signer (G : Setup) (κ : ℕ) (A : Adversary G Win) (pre : Bytes) : Ladder.KeyOnly .rom :=
  Common.KeyOnly.signWith .rom pre (2 ^ 17) fun k => KeyOnly.finder G.caps (KeyOnly.inner G true κ A) (k.1.2, k.2)
/-- Secrecy from key-only forgery alone. -/
def SecretFromKeyOnly : Prop := ∀ G A n M pre, Classical G A n M → breach G A ≤ loss G (fun κ =>
  World.rom.nma65 true (KeyOnly.forger G.caps (KeyOnly.inner G true κ A)) + (World.rom.nma65 true (signer G κ A pre) + 1 / 2 ^ 171) +
    fixedPoint n M) + collision n M
/-- Secrecy: the same bounds cover an output of the key or of an honest party's share, with a term for key recovery
(`KeyOnly`) or from MLWE and SelfTargetMSIS directly (`Clean`). -/
def Secrecy : Prop := (KeyOnly.AgainstClassical ∧ KeyOnly.AgainstQuantum) ∧ Clean.AgainstClassical ∧ Clean.AgainstQuantum
end MoulinHelped
