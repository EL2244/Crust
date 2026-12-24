import Refine.MoulinMajorityFull.Proof.ClaimGame
/-! # The relay's costs, the stops, and the reach of a play

A relay turns an attacker on code into an attacker on the layer of approvals over the game on bytes. The claims use
the one relay of Proof.RelayLayer, a definition that reads what the attacker knows: public bytes, the moves with their
faults and counts, the corrupt parties and the hosts. A relay chosen after the fact could attack the game itself and
empty the bounds. Proof.ClaimCombinedWhole shows that it answers each oracle call by at most one call below
(relay_forwards). Proof.RelayCosts shows that it answers each message by at most 2^39 + 8 calls, of which at most
eight are messages. Most of these calls hash the names of a process's approvals at a withdrawal, so that the stops see
them. relay_costs_combined states the totals for M messages. No theorem counts the relay's own work. The game on bytes
names the blamed party after a false tag in every run, and where the code shows nothing, as in a key generation or
resharing, the relay shows nothing.

*Stops.* A stop is a step on which code and game part for a reason outside the game's model: a value of an oracle that
Bad marks (Proof.ClaimBad), 64 fresh bytes that are all zero, or two points of the hash with one value among those
read. stops bounds their chance for a game beside the code that reads at most 2^43 points at a message, and reads G at
"source" only at points that hold the message's fresh values (stop_boundS in Proof.ClaimStopsSharp). clashes bounds
the chance that two hosts have one public key, which stops the play at its start. The gains v say what the attacker
gains from its oracle calls in a search, a collision or a reprogramming. They are taken under a reduction that makes
at most two calls for each call of the attacker, and at most 2^40 (sent M + 2) calls of its own.

*What restricts the attacker.* Reach keeps the play below the caps of the game that the game on code does not enforce.
With the cap of 2^60 on attempts, the number M of messages stays below 2^52. -/
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Function Shared.Games Moulin.Proof Common
open Common (Layer Gains Sends onBelow)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type}

/-- A layer between an attacker on code and the layer of approvals. -/
abbrev Relay (G : Setup) (α β : Type) :=
  Layer (Party G → Bytes) (Move.Reply (G := G)) α (Party G → Bytes) (Reply (G := G)) β
/-- The weight below of an oracle call above, where one call below weighs k. -/
def weigh (k : ℕ) : ℕ := 4 * k + 4
/-- A bound on the calls that the relay makes of its own, beside those that it forwards, for an attacker with M messages. -/
def own (M : ℕ) : ℕ := 2 ^ 40 * (M + 2)
/-- A bound on the messages that the relay sends below for an attacker with M messages. -/
def sent (M : ℕ) : ℕ := 8 * M + 8
/-- An oracle call weighs at most weigh below, and for M messages the relay makes at most own M oracle calls of its own
and sends at most sent M messages. -/
def Relay.Costs (L : Relay G α β) : Prop := L.Profile Move.isOra isOra weigh ∧
  ∀ A M, Sends Move.isOra A M → L.Own Move.isOra (onBelow isOra) A (own M) ∧ Sends isOra (L.run A) (sent M)

/-- The chance that a uniform stream spends a draw below m: for some c below 2^21, fewer than c of its first 2 c + 1,024
words lie below m. -/
def spentChance (m : ℕ) : ℝ := ((PMF.uniformOfFintype MoulinMajority.Stream).toOuterMeasure
  {s | ∃ c < 2 ^ 21, ((s.kept m 0).filter fun x => x.2 < 2 * c + 1024).length < c}).toReal
/-- The chance that 256 uniform bytes do not suffice for SampleInBall. -/
def ballChance : ℝ := ((PMF.uniformOfFintype Out).toOuterMeasure
  {o | ((List.ofFn o).drop 8 |>.foldl (fun i j => if i < 256 ∧ j.val ≤ i then i + 1 else i) 207) ≠ 256}).toReal
/-- The chance that a uniform stream is spent for the audit. -/
def auditChance : ℝ := ((PMF.uniformOfFintype MoulinMajority.Stream).toOuterMeasure {s | AuditSpent s}).toReal
/-- The bound on a blank key of draws, for the gains v and M messages. The points of G at "source" that a message may read
are drawn anew before its step, each of at most 2^43 points read is blank with chance at most 2 / 2^255, and the two
terms of v pay for the reprogramming. -/
def blankB (v : Gains) (M : ℕ) : ℝ :=
  (√(M * (2 ^ 43 * (2 / 2 ^ 255)) + v.freshE 2 (calls (sent M)) M (3 / 2 ^ 512)) + v.freshX 2 (calls (sent M)) M (3 / 2 ^ 512)) ^ 2
/-- The bound on the stops, for the gains v and M messages. It adds a search for a spent stream, a search for a short
answer of H, a collision of the hash, fresh values of zero, and blank keys of draws. -/
def stops (v : Gains) (M : ℕ) : ℝ := let n := calls (sent M)
  max 0 (v.search 2 n (spentChance Moulin.P + spentChance q + auditChance)) + max 0 (v.search 2 n ballChance) +
    max 0 (v.collide 2 n (1 / 2 ^ 512)) + M * (3 / 2 ^ 512) + blankB v M

/-- The seeds of two hosts give one public key. A process at one host could then run as the other's party, which the game
on bytes does not model. -/
def Clash (k : Kit G) (s : Party G → Dig) : Prop :=
  ∃ i j, k.host i = i ∧ k.host j = j ∧ i ≠ j ∧ (k.K.gen (s i)).1 = (k.K.gen (s j)).1
/-- The chance that two independent uniform seeds give one public key under the kit's ML-KEM. -/
def keyClash (k : Kit G) : ℝ :=
  ((PMF.uniformOfFintype (Dig × Dig)).toOuterMeasure {p | (k.K.gen p.1).1 = (k.K.gen p.2).1}).toReal
/-- The bound on a clash: keyClash times the number of ordered pairs of distinct hosts. -/
def clashes (k : Kit G) : ℝ :=
  (Finset.univ.filter fun p : Party G × Party G => k.host p.1 = p.1 ∧ k.host p.2 = p.2 ∧ p.1 ≠ p.2).card * keyClash k

/-- sent M is at most the game's caps on runs and on batches, 32 sent M is at most its cap on attempts, and sent M fits
the code's counters of 64 bits. The game refuses moves past these caps and the game on code does not, so the two would
part there. The caps on key generations, resharings and ciphertexts need no premise, since World.Caps refuses no later
than the game. -/
def Reach (k : Kit G) (M : ℕ) : Prop :=
  sent M ≤ G.maxRuns ∧ sent M ≤ G.maxBatches ∧ 32 * sent M ≤ G.maxAttempts ∧ sent M < 2 ^ 64
end Refine.MoulinMajorityFull
