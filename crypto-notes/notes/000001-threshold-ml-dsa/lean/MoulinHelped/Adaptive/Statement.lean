import MoulinMajority.Statement
import MoulinHelped.Adaptive.Model.Simulator
/-! # Helped Moulin under corruption during the game: the claims

The game is in `Model/Game` of this folder, and the simulator in `Model/Simulator`. A fall is an adaptive corruption. Each committee has the small
parameter set and fixes T and f with f < T and 2 f + 1 ≤ N. Sharings have degree f, so f + 1 parties hold the key whatever T is. A batch has T signers
and may have helpers, and an online phase has four rounds or six. A message is signed once each signer has fallen or has begun one phase on it, so one
signer that stands is enough at f = T - 1, and helpers do not count. The reduction for one key is that of `MoulinMajority/Statement` around this simulator,
and it guesses no set of parties. Theorem 4 of proofs/adaptive-moulin-majority.md carries its Theorems 1 and 2 to helped Moulin. Only a form of the clause of
Theorem 1 on forgery and secrecy is proved here, over ideal streams, in the game of this folder and at the error below.

Two terms grow against the static bound of `MoulinHelped/Statement`. Let s be the most sets of at most f parties that a committee has. For each party's
part in a run the proof pays 2^-329.2 s for the check and 2^-335 s for the tag test, whose sum lies under 2^-329 s. This is at most 2^-202, the figure
at 128 parties with f = 63. It also pays 2^-168, with no factor s, for the MACs and verdicts of four rounds, which covers the at most 32 attempts of a
batch. The static bound has 2^-169 here, and the terms of Theorem 4 of proofs/adaptive-moulin-majority.md add up to less than 2^-170 for a whole batch. This
term also takes up the error of the tag test once
more, which N ≤ 128 allows. The second term leads at all sizes. Both are charged on the setup's cap on these parts (maxRuns), which the sizes below do
not bound. The second term is 2^-161 for a whole run of 128 parties, 2^-104 at a cap of 2^64, 2^-97 for 2^64 batches of 128 and 2^-78 at a cap of
2^90. It passes the term 2^-133 of one key from a cap of 2^35, and the 2^-110 of 2^23 keys from a cap of 2^58. The three errors have claims of their
own in `Proof/Plan`. They speak of parties that never fall, and no witness names their events. The error of the tag test pays for a stored share whose
key part is false (false tags alone are not counted), and for the event Guessed of that file: in a resharing the points of the test do not fit their
degree, or the tag key is opened falsely and the adversary guesses the blinding value. The finer terms of Theorem 4, for each attempt and each test, are
not proved here.

Streams are ideal, so a fall shows no key, seed or commitment that binds streams, dithers or pads, and the simulator rewrites streams, dithers, wide
masks and the streams for pads after their use. The pads of four rounds come from a fresh table for each transcript, where the specification expands the
pairwise keys under the label of the other pads after the commit point. On bytes the bounds need programmed oracles and gain a term for ML-KEM, and
`Adaptive/OnBytes` has such forms, within its limits. Against quantum adversaries Theorems 2 and 4 and Table 2 of
proofs/adaptive-moulin-majority.md estimate 2^-78 to 2^-36 at 2^128 calls in 2^32 layers.

Work is not counted in this file. `Adaptive/Counted` counts it for another class of adversaries, whose moves are readings of finite codes. The step from
the game is by hand, and it leaves out the model's honest coordinator and the relay on bytes. The counted programs take at most 2^134.0 steps of their
own at 2^80 moves and a cap of 2^71 on runs at parties (2^64 batches of 128), and 2^147.5 at 2^90 moves. These figures hold at example prices, beside
the solver and the signatures of the forger against the stock signer, and within the limits of its header. There is no light simulator here, and the
number n of all parties is not capped. As written, each session draws 2 + 128 n tables, each with 38 streams of 2^21 pairs of values for all n² pairs of
parties of the game. Two tables serve the session. The others are drawn ahead for the pads, one for each party, first attempt and round of four, also in
a session that serves no such round. This is 2^54.25 pairs at n = 128 and 2^123.25 with 2^23 committees of 128, so 2^118.25 and 2^187.25 over 2^64
batches. These totals are no bound, since only the caps on runs and moves limit the sessions: 2^89 sessions draw 2^143.25 and 2^212.25 pairs. A round
reads one stream for each pair of its signers, but no claim of this file draws less or later, and a fall shows 38 streams each way with each of the n
parties for each round that was reached. All draws are kept to the end.

The definitions hold tables as functions and search lists. A plain form that stores its tables, indexes tags and builds the view of a session from the runs of this
session alone takes, over all falls, 2^148.5 steps at n = 128 and 2^64 batches (2^143.5 with one pass over the runs) and 2^154.4 over the rounds of 2^64 phases
among 128 signers, or 2^154.6 in all with the test for the last sender (code/calc/security/adaptive-moulin-majority-work.py). Evaluated as written, the count
passes 2^181 there. `Adaptive/Counted/Numbers` reads such counts against the core-SVP estimates for ML-DSA-65
(181.0 bits, and 164.3 with a quantum sieve), with a step as one unit, and sums over the keys. At 181.0 this setting stands only for a stored form. At
164.3 the plain form is void for one key if its steps may run in superposition in full depth. If they are classical, it is void from 2^10 keys on, or from 2^9
for the bounds on keys and shares, while the sizes allow 2^23. At 2^90 moves it is void
for both. For the counted programs the sum over 2^23 keys at 164.3, if their own steps are classical, is 2^-7.2 to 2^-6.2 at 2^80 moves and 2^71 runs.
It is void from 2^83 to 2^88 moves on, at 2^80 moves with 9 more bits for look-ups, and from 2^113 to 2^123 queries of up to 6,670 bits on by the price
of their answers, under a cap on depth. At 181.0 and 2^90 moves these 9 bits (not charged against classical adversaries under the premises of Lemma 4 of
proofs/counted-premises.md) leave 2^-1.3 to 2^-0.3, which a dearer sampler voids. So outside the class
of `Adaptive/Counted` no named form gives the quantum bounds content over 2^23 keys at 2^64 batches of 128. Where the draws or the searches pass the
work that the assumptions resist, the bounds say nothing: for the draws this begins at about 2^21 committees of 128 with 2^64 batches. At one classical step a
pair they void the sum over 2^23 keys sooner, from about 2^13.2 committees on at 181.0 and from 2^7.6 at 164.3 (2^12.9 and 2^7.3 for two advantages). A session
is
patched up to f times. Each patch runs the steps of all its parties again on two tables, forms each share of the deposit twice, and searches about
2^46.5 steps in a packed batch at 128 parties. A fall also passes over the transcripts of all rounds of four and patches those in which the party is a
signer. It makes the calls of each round that closes at it, so the calls of one fall have no fixed bound, and the counts hold for all moves and falls
together. The patch is written out in `Model/Simulator`, `Solver`, `Moves` and `Course`. A search among challenges (an estimate) voids a bound on forgery at the latest once keys times depth times quantum calls near 2^225 (2^113 calls at full depth for one key).

The quantum bounds rest on the claims of `Further` on the calls of the forger, the finder and the game. The last step of the second reduction, up to
2^17 passes of the signer, has no count there, and `Adaptive/Counted` counts it. The static claims do not follow from these, since one kind of move in
a resharing is not played and the errors are larger.

The witnesses reach f = T - 1 at 128 parties with T = 64, where nothing signs, and at three parties with T = 2. Four rounds and the deposit are played
at three parties with one fall alone, with MAC keys and masks of 0 or 1 and with no pad on the deposit, so the MACs are not tested. No control (a run
that must fail) returns a false sum for w or for the test value v. No witness has a packed batch or several falls inside one run, and no packed batch
fits at f = 63. None shows that no honest party reports a key whose holders all fell. The headers in `Witness` list further limits.

Left out: approvals, liveness, correctness, counted steps (see `Adaptive/Counted`), copied processes, a mobile adversary, key consistency, strong
unforgeability, quantum forms of the bounds from the stock signer and from lattices, identification,
the rule for the kind of a phase and for falling back to six rounds, ML-KEM and bytes (see `Adaptive/OnBytes`), the sealed layer, key files, and the
limits that the game lists. The limits of `MoulinHelped/Statement` on ideal draws, on replies of any length, on private oracles and on what is counted
hold here too, but its light simulator has no counterpart. -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Common Finset Shared.Games Moulin.Proof MoulinMajority.Reduction
open Moulin.Proof.Box (X)
variable {G : Setup}

/-- The most sets of at most f parties that a committee has. -/
def Setup.sets (G : Setup) : ℕ := univ.sup fun j : Party G => ∑ i ∈ range (G.f (G.committee j) + 1), (#(G.members (G.committee j))).choose i
/-- The error of the check and of the tag test, and that of the MACs and verdicts of four rounds. Both are charged on the cap on runs, which
count at each party. -/
def fallError (G : Setup) : ℝ := G.maxRuns * G.sets / 2 ^ 329 + G.maxRuns / 2 ^ 168
/-- A win on a new μ, with a key or with a share, costs a win against the ideal signer. -/
def SimulatedFalls : Prop := ∀ (G : Setup) (A : Attacker G Win), G.Fit →
  (gameFalls (Stand.wins true)).chance A ≤ fallError G + samplerFactor G * (IdealSigner.idealGame G.caps).chance ((simulatorFalls G).run A)

/-- A forgery counts with at most 55 hints. A key or a share counts if the flag is set. -/
def Win.Stock (all : Bool) : Win → Prop | .forged _ _ σ => KeyOnly.weight σ.h ≤ 55 | _ => all
/-- The adversary wins, and its output counts. -/
def stock (all onMu : Bool) (o : Win) (z : Stand G) : X Bool := (· && decide (o.Stock all)) <$> z.wins onMu o
/-- An output that does not count becomes a guess out of range. -/
def trim (all : Bool) (o : Win) : Win := if o.Stock all then o else .key 0 (fun _ => 16, 0)
/-- The adversary with the simulator, seen from key number κ. -/
def seenFrom (G : Setup) (all : Bool) (κ : ℕ) (A : Attacker G Win) : IdealSigner.Caller :=
  (oneKey G.caps κ).run ((simulatorFalls G).run fun i => trim all <$> A i)
/-- The reduction for key number κ. It runs the adversary once, makes all other keys as the ideal signer does, and answers for key κ
from ρ, A and t alone. -/
def forgerFalls (G : Setup) (all : Bool) (κ : ℕ) (A : Attacker G Win) : Ladder.KeyOnly .rom := KeyOnly.forger G.caps (seenFrom G all κ A)
/-- The second reduction finds a key among the adversary's outputs, and signs a random message with it. -/
def signerFalls (G : Setup) (κ : ℕ) (A : Attacker G Win) (pre : Bytes) : Ladder.KeyOnly .rom :=
  Common.KeyOnly.signWith .rom pre (2 ^ 17) fun k => KeyOnly.finder G.caps (seenFrom G true κ A) (k.1.2, k.2)
/-- The loss: the error of the checks and MACs, and for each key a factor, the power 511/512 and 2^-133. -/
def lossFalls (G : Setup) (adv : ℕ → ℝ) : ℝ := fallError G + ∑ κ ∈ range G.maxKeys, (1.07 * adv κ ^ (511 / 512 : ℝ) + 1 / 2 ^ 133)
/-- A fit setup with at most 2^23 keys, 2^64 batches, 2^64 attempts and 2^90 moves. -/
def Sized (G : Setup) (M : ℕ) : Prop := G.Fit ∧ G.maxKeys ≤ 2 ^ 23 ∧ G.maxBatches ≤ 2 ^ 64 ∧ G.maxAttempts ≤ 2 ^ 64 ∧ M ≤ 2 ^ 90
/-- A classical adversary with n calls of the oracles and M other moves, falls among them, on a setup of these sizes and with n at most 2^258. The bounds say
nothing from about 2^256 calls on, and the terms of the keys pass 1 sooner (`MoulinHelped/Statement`). -/
def CountedFalls (G : Setup) (A : Attacker G Win) (n M : ℕ) : Prop :=
  Sized G M ∧ n ≤ 2 ^ 258 ∧ (∀ i, Law.Calls Act.isOra (A i) n) ∧ Sends Act.isOra A M

/-- A forgery costs a key-only forgery of stock ML-DSA-65, with t shown. -/
def Unforgeable : Prop := ∀ G A n M, CountedFalls G A n M → (gameFalls (stock false false)).chance A ≤
  lossFalls G (fun κ => World.rom.nma65 true (forgerFalls G false κ A) + fixedPoint n M) + MoulinMajority.collision n M
/-- The same against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (A : Quantum.Attacker Unit (Act G) Act.Reply Win) (n d h M : ℕ), Sized G M →
  n + d + h ≤ 2 ^ 258 → A.Caps Act.isOra 1 n d h → Sends Act.isOra A.shadow M → let v := Gains.quantum n d h
  (gameFalls (stock false false)).chance A.shadow ≤ lossFalls G (fun κ => World.rom.nma65 true (forgerFalls G false κ A.shadow) +
    v.search 1 (4096 * (M + 2)) (1 / 2 ^ 512)) + v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512)
/-- A forgery, a secret for a stored key or the share of a party that never fell costs two key-only forgeries. -/
def Secret : Prop := ∀ G A n M pre, CountedFalls G A n M → (gameFalls (stock true false)).chance A ≤ lossFalls G (fun κ =>
  World.rom.nma65 true (forgerFalls G true κ A) + (World.rom.nma65 true (signerFalls G κ A pre) + 1 / 2 ^ 171) + fixedPoint n M) + MoulinMajority.collision n M
/-- The same against calls in superposition. -/
def SecretQuantum : Prop := ∀ (G : Setup) (A : Quantum.Attacker Unit (Act G) Act.Reply Win) (n d h M : ℕ) pre, Sized G M →
  n + d + h ≤ 2 ^ 258 → A.Caps Act.isOra 1 n d h → Sends Act.isOra A.shadow M → let v := Gains.quantum n d h
  (gameFalls (stock true false)).chance A.shadow ≤ lossFalls G (fun κ => World.rom.nma65 true (forgerFalls G true κ A.shadow) +
    (World.rom.nma65 true (signerFalls G κ A.shadow pre) + 1 / 2 ^ 171) + v.search 1 (4096 * (M + 2)) (1 / 2 ^ 512)) +
    v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512)
end MoulinHelped.Adaptive
