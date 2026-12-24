import MoulinHelped.Model.Bytes.Game
import MoulinHelped.Model.Claims
import MoulinHelped.Proof.Game.Field.Small
/-! # The game on bytes, and the step to ideal channels

The game is the wire and the vault over the parties' steps, over the safe, over ML-KEM. The adversary gets the host
keys, controls the coordinator and the corrupt parties, writes all tasks, replies and requests as bytes, and calls H,
ExpandA, the hash, G and the PRF.

What is ideal: these five functions are independent random oracles. ML-KEM is any scheme, and the bound names its
advantage, its failure rate and the chance of equal ciphertexts. The randomness source gives uniform bytes.

What restricts the adversary. The shape of each committee (T, N, hosts and corrupt parties) is fixed before the game.
Honest hosts serve other committees through one move alone. A committee with an honest host's key at a corrupt party
is refused. A host keeps one key. A receiver starts only on a key that some honest party has stored. SampleInBall
reads 256 bytes.

What gives the adversary more: no approvals, a failed session leaves its batch usable, the adversary names the hedge
of the source, and it may learn which words a draw rejects.

Left out: processes, disks, copies, certificates and running time. Later files add approvals, disks and certificates. -/
open MoulinMajority.Reduction
noncomputable section
namespace MoulinHelped
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Common (Layer Game Nothing Gains Sends)
open Shared.Gauss (selfTarget)
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

variable (k : Kit G)

variable {k}
/-- Unforgeability and secrecy on bytes. -/
def ByteMove.Bound : Prop := ∀ (G : Setup) (k : Kit G) (a : ℝ), k.Ok → 1 < a → a ≤ 2 ^ 16 → Against fun v M A =>
  let u := ((v.under (2 * ·) (2 ^ 3 * (M + 2))).under id 0).under (max · 1) 0; let N := 2 ^ 30 * (M + 2) + 2
  let x := checkError G + samplerFactor G * bound G.caps Chain.law21 a (u.under id (1024 * N)) (32 * N) ((simulator G).run (reduced (k := k) A))
  Close (k := k) (adversaryWins true) v M A x ∧ Close (k := k) (adversaryWins false) v M A (x + u.collide 1 (1024 * N) (1 / 2 ^ 512))
/-- Key consistency on bytes. -/
def ByteMove.KeyConsistent : Prop := ∀ (G : Setup) (k : Kit G), k.Ok → Against fun v M A => Close (k := k) inconsistent v M A (checkError G + G.maxKeys / 2 ^ 146)
/-- The bound at 2^64 runs and batches, 2^60 attempts, 2^23 keys and 2^70 messages. Y bounds the lattice advantages for
each key, Z the terms of ML-KEM, and x is the price of quantum queries on hidden keys. -/
def ConcreteAt (k : Kit G) (A : ByteAdversary G Win) (M : ℕ) (x : ℝ) : Prop := G.maxRuns ≤ 2 ^ 64 → G.maxKeys ≤ 2 ^ 23 → G.maxBatches ≤ 2 ^ 64 → G.maxAttempts ≤ 2 ^ 60 →
  Sends ByteMove.isOra A M → M ≤ 2 ^ 70 → ∀ (b : Bool) (Y Z : ℝ), kemTerms (k := k) (adversaryWins b) A ≤ Z →
  (∀ κ < G.maxKeys, let D := (keyFree G.caps).run ((oneKey G.caps κ).run ((simulator G).run (reduced (k := k) A)))
    Chain.mlwe ((toMLWE G.caps).run D) + selfTarget ((toSelfTarget G.caps).run D) ≤ Y) →
  (onBytes k (adversaryWins b)).chance A ≤ (x + √(Z + 1 / 2 ^ 70 + 1.001 * G.maxKeys *
    (1 / 2 ^ 1000 + 1.02 * (1.04 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) ^ (4095 / 4096 : ℝ)))) ^ 2
/-- It holds for 2^180 quantum queries in depth 2^32 beside 2^180 classical ones at x = 2^-19, and for 2^180 classical
queries at x = 0. -/
def ByteMove.Concrete : Prop := ∀ (G : Setup) (k : Kit G) (M : ℕ), k.Ok →
  (∀ (A : Quantum.Attacker (Party G → Bytes) (ByteMove G) Reply Win) (n d h : ℕ), A.Caps isOra 1 n d h →
    n ≤ 2 ^ 180 → d ≤ 2 ^ 32 → h ≤ 2 ^ 180 → ConcreteAt k A.shadow M (1 / 2 ^ 19)) ∧
  ∀ A, (∀ i, Law.Calls isOra (A i) (2 ^ 180)) → ConcreteAt k A M 0
def ByteMove.Claims : Prop := ChannelsIdeal ∧ Bound ∧ ByteMove.KeyConsistent ∧ ByteMove.Concrete
end MoulinHelped
