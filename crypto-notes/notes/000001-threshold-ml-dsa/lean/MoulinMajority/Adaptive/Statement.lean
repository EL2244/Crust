import MoulinMajority.Statement
import MoulinMajority.Adaptive.Model.Simulator
/-! # Majority Moulin over ideal channels under corruption during the game: the claims

The game is in `Adaptive/Model/Game`, and the simulator in `Adaptive/Model/Simulator`. A fall is an adaptive corruption. The reduction for one key is
that of `MoulinMajority/Statement` around this simulator, and it guesses no set of parties. Over ideal streams one term grows against the static bound: the
error of the check and of the test of a resharing. The first is multiplied by the number of sets of at most f parties of a committee, and the second
by its square, which still lies under the first since a committee has at most 128 parties. At 128 parties the term is 2^-202 for each party's part in
a run, so 2^-195 for a whole run and 2^-131 for 2^64 batches. It is charged on the setup's cap on these parts (maxRuns), which the sizes below do not
bound. The term is 2^-138 at a cap of 2^64 and 2^-112 at a cap of 2^90.

Streams are ideal, so a fall shows no key, seed or commitment that binds streams or dithers, and the simulator rewrites streams, dithers and wide
masks after their use. On bytes the bounds need programmed oracles and gain a term for ML-KEM, and `Adaptive/OnBytes` has such forms, within its
limits. For this term, against quantum adversaries Theorem 2 and Table 2 of proofs/adaptive-moulin-majority.md estimate
2^-78 to 2^-36 at 2^128 calls in 2^32 layers.

Work is not counted in this file. `Adaptive/Counted` counts it for another class of adversaries, whose moves are readings of finite codes. The step
from the game is by hand, and it leaves out the model's honest coordinator and the relay on bytes (`Adaptive/OnBytes/Counted` has a count on bytes, for
classical calls). The counted programs take at most
2^134.3 steps of their own at 2^80 moves and a cap of 2^71 on runs at parties (2^64 batches of 128), and 2^147.7 at 2^90 moves. These figures hold at
example prices, beside the solver and the signatures of the forger against the stock signer, and within the limits of its header.
The number n of all parties is not capped. `Adaptive/Light` has a simulator that draws for the parties of a session. Here each session draws streams for
all pairs of parties of the game, twice n² times 38 streams of 2^21 pairs of values (2^41.25 pairs at n = 128, and 2^87.25 with 2^23 committees of 128),
and all draws are kept to the end. A session is patched up to f times, and each patch runs the steps of all its parties again on two tables, with a
search of about 2^46.5 steps in a packed batch at 128 parties. The definitions hold tables as functions and search lists. Evaluated as written, the
count passes 2^181 at n = 128 and 2^64 batches (by hand). A plain form that stores its tables, indexes tags and signing runs, and builds the view of a session from the runs of this
session alone takes about 2^148 steps there, or 2^143 with one pass over the runs (code/calc/security/adaptive-moulin-majority-work.py).
`Adaptive/Counted/Numbers` reads such counts against the core-SVP estimates for ML-DSA-65 (181.0
bits, and 164.3 with a quantum sieve), with a step as one unit, and sums over the keys. At 181.0 this setting stands only for a stored form. At 164.3
the plain form is void for one key if its steps may run in superposition in full depth. If they are classical, it is void from 2^17 keys on, or from 2^16 for
the bounds on keys and shares (2^21 and 2^20 with one pass), while the sizes allow 2^23. At 2^90 moves it is void for
both. For the counted programs the sum over 2^23 keys at 164.3, if their own steps are classical, is 2^-6.8 to 2^-5.8 at 2^80 moves and 2^71 runs. It is
void from 2^83 to 2^88 moves on, at 2^80 moves with 9 more bits for look-ups, and from 2^113 to 2^123 queries of up to 6,670 bits on by the price of
their answers, under a cap on depth. At 181.0 and 2^90 moves these 9 bits (not charged against classical adversaries under the premises of Lemma 4 of
proofs/counted-premises.md) leave 2^-1.1 to 2^-0.1, which a dearer sampler voids. So outside the class of
`Adaptive/Counted` no named form gives the quantum bounds content over 2^23 keys at 2^64 batches of 128. The patch is written out in `Model/Simulator`,
`Solver`, `Moves` and `Course`. A search among challenges (an estimate) voids a bound on forgery at the latest once keys times depth times quantum calls near 2^225 (2^113 calls at full depth for one key).

The quantum bounds rest on the claims of `Adaptive/Further` on the calls of the forger, the finder and the game. The last step of the second
reduction, up to 2^17 passes of the signer, has its count in `Adaptive/Signer`. The static claims do not follow from these, since one kind of move in
a resharing is not played.

Left out: approvals, liveness, counted steps (see `Adaptive/Counted`), copied processes, a mobile adversary, key consistency, strong unforgeability,
quantum forms of the bounds from the stock signer and from lattices, identification, ML-KEM and bytes (see `Adaptive/OnBytes`), the sealed layer, key
files, helped Moulin, three rounds, and the limits that the game lists. The limits of `MoulinMajority/Statement` on ideal draws
and on what is counted hold here too. -/
noncomputable section
namespace MoulinMajority.Adaptive
open Classical Common Finset Shared.Games Moulin.Proof MoulinMajority.Reduction
open Moulin.Proof.Box (X)
variable {G : Setup}

/-- The most sets of at most f parties that a committee has. -/
def Setup.sets (G : Setup) : ℕ := univ.sup fun j : Party G => ∑ i ∈ range (G.f (G.committee j) + 1), (#(G.members (G.committee j))).choose i
/-- The error of the check and of the test of a resharing, charged on the cap on runs, which count at each party. -/
def fallError (G : Setup) : ℝ := G.maxRuns * G.sets / 2 ^ 329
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
/-- The loss: the error of the check, and for each key a factor, the power 511/512 and 2^-133. -/
def lossFalls (G : Setup) (adv : ℕ → ℝ) : ℝ := fallError G + ∑ κ ∈ range G.maxKeys, (1.07 * adv κ ^ (511 / 512 : ℝ) + 1 / 2 ^ 133)
/-- A fit setup with at most 2^23 keys, 2^64 batches, 2^64 attempts and 2^90 moves. -/
def Sized (G : Setup) (M : ℕ) : Prop := G.Fit ∧ G.maxKeys ≤ 2 ^ 23 ∧ G.maxBatches ≤ 2 ^ 64 ∧ G.maxAttempts ≤ 2 ^ 64 ∧ M ≤ 2 ^ 90
/-- A classical adversary with n calls of the oracles and M other moves, falls among them, on a setup of these sizes and with n at most 2^258. The bounds say
nothing from about 2^256 calls on, and the terms of the keys pass 1 sooner (`MoulinMajority/Statement`). -/
def CountedFalls (G : Setup) (A : Attacker G Win) (n M : ℕ) : Prop :=
  Sized G M ∧ n ≤ 2 ^ 258 ∧ (∀ i, Law.Calls Act.isOra (A i) n) ∧ Sends Act.isOra A M

/-- A forgery costs a key-only forgery of stock ML-DSA-65, with t shown. -/
def Unforgeable : Prop := ∀ G A n M, CountedFalls G A n M → (gameFalls (stock false false)).chance A ≤
  lossFalls G (fun κ => World.rom.nma65 true (forgerFalls G false κ A) + fixedPoint n M) + collision n M
/-- The same against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (A : Quantum.Attacker Unit (Act G) Act.Reply Win) (n d h M : ℕ), Sized G M →
  n + d + h ≤ 2 ^ 258 → A.Caps Act.isOra 1 n d h → Sends Act.isOra A.shadow M → let v := Gains.quantum n d h
  (gameFalls (stock false false)).chance A.shadow ≤ lossFalls G (fun κ => World.rom.nma65 true (forgerFalls G false κ A.shadow) +
    v.search 1 (4096 * (M + 2)) (1 / 2 ^ 512)) + v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512)
/-- A forgery, a secret for a stored key or the share of a party that never fell costs two key-only forgeries. -/
def Secret : Prop := ∀ G A n M pre, CountedFalls G A n M → (gameFalls (stock true false)).chance A ≤ lossFalls G (fun κ =>
  World.rom.nma65 true (forgerFalls G true κ A) + (World.rom.nma65 true (signerFalls G κ A pre) + 1 / 2 ^ 171) + fixedPoint n M) + collision n M
/-- The same against calls in superposition. -/
def SecretQuantum : Prop := ∀ (G : Setup) (A : Quantum.Attacker Unit (Act G) Act.Reply Win) (n d h M : ℕ) pre, Sized G M →
  n + d + h ≤ 2 ^ 258 → A.Caps Act.isOra 1 n d h → Sends Act.isOra A.shadow M → let v := Gains.quantum n d h
  (gameFalls (stock true false)).chance A.shadow ≤ lossFalls G (fun κ => World.rom.nma65 true (forgerFalls G true κ A.shadow) +
    (World.rom.nma65 true (signerFalls G κ A.shadow pre) + 1 / 2 ^ 171) + v.search 1 (4096 * (M + 2)) (1 / 2 ^ 512)) +
    v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512)
end MoulinMajority.Adaptive
