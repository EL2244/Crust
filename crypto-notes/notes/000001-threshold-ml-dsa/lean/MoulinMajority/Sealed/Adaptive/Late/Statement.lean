import MoulinMajority.Adaptive.Signer
import MoulinMajority.Sealed.Adaptive.Late.Game
/-! # Majority Moulin over ideal channels with falls and late names: the claims

The game is that of `Late/Game`: the game with falls of `Adaptive/Model/Game`, where the adversary may name again, with the reply to round 2 of a key
generation or resharing, the streams that a standing party shares with fallen parties. This is late naming, rule I2' of the base game in
proofs/resets-moulin-majority.md, for majority Moulin with six rounds. The simulator is that of `Adaptive/Model/Simulator`, and it takes
the late names as the game does. The premises, the reductions for one key and the bounds are those of `Adaptive/Statement`, `Further` and `Signer`,
with no added term. No set of parties is guessed. At 128 parties the error of the check and of the test of a resharing is 2^-202 for each party's part
in a run (the figure of `Adaptive/Further`). It is charged on the setup's cap on these parts, which the sizes do not bound: 2^-138 at a cap of 2^64
and 2^-112 at a cap of 2^90.

*Scope.* This game is not the whole base game of Theorem E in proofs/resets-moulin-majority.md, and the reduction of that theorem cannot be played against it. By its rule 10
all standing base parties of a key fall before the key leaves its budget, which copies can cause with no fall past f. Here a fall past f in any committee is refused
and shows nothing. So of Lemma 8 these claims give the part on late naming alone, for forgery and secrecy, while all committees keep their bounds.
They say nothing on a key whose own committees keep their bounds while others pass them, nor up to the time at which a bound is passed. A reduction to
this game is left with plays in which all keys stay covered, as in Corollary G. One reduction for each key, as in Theorem B, may fit too. This is a
guess, and it would repeat terms for each key: the term for collisions, and perhaps the error of the check, which then grows from 2^-131 to 2^-108 at
2^23 keys and a cap of 2^71.

*Further differences from the base game of that file.*
- A late name replaces the streams, where the base game adds a shift. With a party of the session the adversary named the old streams or saw them at the
fall.
- The adversary also names the streams with fallen parties at the first reply of a key run, where the base game has 0 or streams that a fall has shown. In
a key generation this reply may name streams with standing parties too, which rule I2' does not list. Neither point limits the adversary.
- A fall, the audit and a disclosure show dithers as values, and a fall shows wide masks as values. None shows the bytes behind them, as rule I8 does,
so a reduction from bytes must draw bytes for given values.
- A setup may give each key generation committees of its own (rule I0), and the game does not ask for it.
- The caps on key generations, batches, resharings and attempts are read at the end and void a win, and the cap on runs refuses a start. Key generations count
  once they start, passed or not, and the sizes allow 2^23. In that file a copy and
one message make a new one, so a forger above the sealed layer can void its win here with about 2^24 messages, copies among them. The cap is a premise on that forger, as in that file.

Streams are ideal, so a fall shows no key, seed or commitment that binds streams or dithers, and the simulator rewrites streams, dithers and wide
masks after their use. On bytes the bounds need programmed oracles and gain a term for ML-KEM, which leads there. The forms of `Adaptive/OnBytes` rest
on the game without late names.

*Work* is not counted. `Adaptive/Counted` counts it for the game without late names alone. All figures on work below are by hand. They are read as in
`Adaptive/Counted/Numbers`: against the core-SVP estimates for ML-DSA-65 (181.0 bits, and 164.3 with a quantum sieve), with a step as one unit and a
sum over the keys, which is void from 1 on. Figures in brackets hold for the bounds with two advantages, those on keys and shares and from lattices.
The simulator does the work of the simulator of `Adaptive/Statement`. A late name adds two evaluations of one party's deal, which serve the proofs
alone, since no step reads the logged deal.

*One committee of 128 for all keys, at 2^64 batches.* A session is patched up to f times, and each patch runs the steps of all its parties again on
two tables, with a search of about 2^46.5 steps in a packed batch. Evaluated as written, the count passes 2^181. The stored form, which stores its
tables, indexes tags and signing runs, and builds the view of a session from the runs of this session alone, takes about 2^148 steps, in the searches at falls,
or 2^143 with one pass over the runs (code/calc/security/adaptive-moulin-majority-work.py).
It stands at 181.0. At 164.3 it is void for one key if its steps may run in superposition in full depth. If they are classical, as all figures at 164.3 below
take them, it is void from 2^17 (2^16) keys on, or from 2^21 (2^20) with one pass, while the sizes allow 2^23. With no index, the scans of tags at failing
replies take 2^152 to 2^159 steps.

*A committee of 128 for each of K keys, as under rule I0.* There are up to 63 K falls. For each committed session of any committee, a fall searches
all runs before it tests the committee. This makes 63 K · 2^64 · 2^70 tests, so 2^163 at K = 2^23. At one step a test, the stored form is void from
2^21 (2^20) keys on at 181.0, and from 2^13 (2^12) at 164.3. If the whole 2^148 grows with K, it is void from 2^17 and from 2^9 (2^8) keys on. The test may
come first and leaves the same state (CommitteeFirst in `Late/Witness`). A form that does this, and finds a session or a table in one step, spends
under 2^105 steps on the passes of all falls at K = 2^23, and its searches keep the figure for one committee. No definition has this form.

*Draws.* The number n of all parties is not capped. Each session draws streams for all pairs of parties of the game, twice n² times 38 streams of 2^21
pairs of values (2^41.25 pairs at n = 128, and 2^87.25 with 2^23 committees of 128), and all draws are kept to the end. Take 2^23 keys, 2^64 batches
and a pair as one step. The draws times the keys pass 2^181 from 11 committees of 128 for each key on, and 2^165 at two committees of three. Through
the factor and the power of the loss the sum is void a little earlier: at 181.0 from 10 (7) committees of 128, and at 164.3 from 4 (3) parties for
each key. These figures read a batch as one session. A cap of 2^71 on runs allows as many sessions, since no cap on a kind of run counts a first reply at a party
that is not the least. Then the draws times the keys pass 2^181 at one committee of 128 for each key, and the sum is void at 164.3 from three parties. The
stored form does not mend this. `Late/Light` has all six bounds over a simulator that draws for the parties of a session.

*Moves.* The reduction of Theorem E makes up to 2^11 moves for each message. This is 2^90 at the cap of 2^79 messages in proofs/resets-moulin-majority.md, where the stored form
is void at both prices, and 2^84 at the counts of its Tables 1 and 4, for which no count exists. The searches at falls grow with the sessions times
the runs. For one committee they stay at 2^148 under a cap of 2^71 on runs, and reach about 2^169 at 2^84 moves where nothing else bounds sessions and
runs. The latter is void at 164.3, and at 181.0 from 2^12 (2^11) keys on.

So no named form gives the quantum bounds content over 2^23 keys at 2^64 batches of 128. The quantum term for two messages with one μ reaches 1 from
about 2^170 calls, if these are classical or in full depth. The quantum bounds rest on the claims below on the calls of the forger, the finder, the
second reduction and the game. Around a quantum adversary these need quantum-accessible memory, and their private oracles a
quantum-secure pseudorandom function, for which no bound has a term. The clause with one call for each call of the
adversary asks for one group that codes the answers of all oracles.

Left out: the sealed layer with its copies, hits and supplied draws (the reduction to this game is not part of this folder), ML-KEM and bytes,
approvals, liveness, counted steps, a mobile adversary, key consistency, the bounds on a pass that is not good and on a false stored share, strong
unforgeability, quantum forms of the bounds from the stock signer and from lattices, identification, key files, helped Moulin, three and four rounds
with the rule on pads there, and the limits that the two games list. The limits of `Adaptive/Statement` and `MoulinMajority/Statement` hold here too. Checks
on the game are in `Late/Witness`. In `Late/Main`, wins_of is a lemma for reductions to this game and no claim. -/
noncomputable section
namespace MoulinMajority.Adaptive
open Classical Common Finset Shared.Games Moulin.Proof MoulinMajority.Reduction
open Moulin.Proof.Box (X)
variable {G : Setup}

/-- The simulator for falls, which takes the late names as the game does. -/
def simulatorFallsLate (G : Setup) : Layer Unit (Act.Reply (G := G)) Win Unit IdealSigner.Call.Reply Box.Output :=
  { simulatorFalls G with host := fun x z => (simulatorFalls G).host x (z.1.late x, z.2) }
/-- The adversary with the simulator, seen from key number κ. -/
def seenFallsLate (G : Setup) (all : Bool) (κ : ℕ) (A : Attacker G Win) : IdealSigner.Caller :=
  (oneKey G.caps κ).run ((simulatorFallsLate G).run fun i => trim all <$> A i)
/-- The reduction for key number κ. It runs the adversary once, makes all other keys as the ideal signer does, and answers for key κ
from ρ, A and t alone. -/
def forgerFallsLate (G : Setup) (all : Bool) (κ : ℕ) (A : Attacker G Win) : Ladder.KeyOnly .rom := KeyOnly.forger G.caps (seenFallsLate G all κ A)
/-- The second reduction finds a key among the adversary's outputs, and signs a random message with it. -/
def signerFallsLate (G : Setup) (κ : ℕ) (A : Attacker G Win) (pre : Bytes) : Ladder.KeyOnly .rom :=
  Common.KeyOnly.signWith .rom pre (2 ^ 17) fun k => KeyOnly.finder G.caps (seenFallsLate G true κ A) (k.1.2, k.2)
/-- The simulator, which first trims the adversary's output. -/
def trimmedFallsLate (G : Setup) (all : Bool) :=
  ({ simulatorFallsLate G with last := fun o z => (simulatorFallsLate G).last (trim all o) z } : Layer ..)
/-- The forger as one layer. -/
def forgingFallsLate (G : Setup) (all : Bool) (κ : ℕ) := let C := G.caps
  (trimmedFallsLate G all).comp ((oneKey C κ).comp ((KeyOnly.coreFor C).comp (KeyOnly.solverFor C fun o _ => o.1.getD ([], ⟨[], 0, fun _ => false⟩))))
/-- The finder of keys, which the second reduction runs, as one layer. -/
def findingFallsLate (G : Setup) (κ : ℕ) := let C := G.caps
  (trimmedFallsLate G true).comp ((oneKey C κ).comp ((keyFree C).comp (KeyOnly.solver C fun o s => (o.2.find? (Box.Finds s.A s.T ·)).getD 0)))

namespace Late
/-- A win on a new μ, with a key or with a share, costs a win against the ideal signer. -/
def Simulated : Prop := ∀ (G : Setup) (A : Attacker G Win), G.Fit →
  (gameFallsLate (Stand.wins true)).chance A ≤ fallError G + samplerFactor G * (IdealSigner.idealGame G.caps).chance ((simulatorFallsLate G).run A)
/-- A forgery costs a key-only forgery of stock ML-DSA-65, with t shown. -/
def Unforgeable : Prop := ∀ G A n M, CountedFalls G A n M → (gameFallsLate (stock false false)).chance A ≤
  lossFalls G (fun κ => World.rom.nma65 true (forgerFallsLate G false κ A) + fixedPoint n M) + collision n M
/-- The same against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (A : Quantum.Attacker Unit (Act G) Act.Reply Win) (n d h M : ℕ), Sized G M →
  n + d + h ≤ 2 ^ 258 → A.Caps Act.isOra 1 n d h → Sends Act.isOra A.shadow M → let v := Gains.quantum n d h
  (gameFallsLate (stock false false)).chance A.shadow ≤ lossFalls G (fun κ => World.rom.nma65 true (forgerFallsLate G false κ A.shadow) +
    v.search 1 (4096 * (M + 2)) (1 / 2 ^ 512)) + v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512)
/-- A forgery, a secret for a stored key or the share of a party that never fell costs two key-only forgeries. -/
def Secret : Prop := ∀ G A n M pre, CountedFalls G A n M → (gameFallsLate (stock true false)).chance A ≤ lossFalls G (fun κ =>
  World.rom.nma65 true (forgerFallsLate G true κ A) + (World.rom.nma65 true (signerFallsLate G κ A pre) + 1 / 2 ^ 171) + fixedPoint n M) + collision n M
/-- The same against calls in superposition. -/
def SecretQuantum : Prop := ∀ (G : Setup) (A : Quantum.Attacker Unit (Act G) Act.Reply Win) (n d h M : ℕ) pre, Sized G M →
  n + d + h ≤ 2 ^ 258 → A.Caps Act.isOra 1 n d h → Sends Act.isOra A.shadow M → let v := Gains.quantum n d h
  (gameFallsLate (stock true false)).chance A.shadow ≤ lossFalls G (fun κ => World.rom.nma65 true (forgerFallsLate G true κ A.shadow) +
    (World.rom.nma65 true (signerFallsLate G κ A.shadow pre) + 1 / 2 ^ 171) + v.search 1 (4096 * (M + 2)) (1 / 2 ^ 512)) +
    v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512)
/-- From EUF-CMA of the stock signer with the standard's public key and at most L passes of its loop. The reduction first asks for 2^38
signatures and finds t₀ with any solver S of linear inequalities, whose work is not counted. -/
def UnforgeableFromStock : Prop := ∀ G A n M, CountedFalls G A n M → ∀ L pre S, 814 ≤ L → L ≤ 2 ^ 64 → (gameFallsLate (stock false false)).chance A ≤
  lossFalls G (fun κ => World.rom.euf65 false L (LowBits.reduce .rom pre S (2 ^ 38) (LowBits.silent .rom (forgerFallsLate G false κ A))) +
    1 / 2 ^ 199 + fixedPoint n M) + collision n M
/-- From ML-DSA-65's own instances of MLWE and SelfTargetMSIS. -/
def UnforgeableFromLattices : Prop := ∀ G A n M, CountedFalls G A n M → (gameFallsLate (stock false false)).chance A ≤
  lossFalls G (fun κ => World.rom.mlwe65 (Ladder.toMlwe .rom true 55 (forgerFallsLate G false κ A)) +
    World.rom.stmsis65 (Ladder.toStmsis .rom true (forgerFallsLate G false κ A)) + fixedPoint n M) + collision n M
/-- The forger is the run of one layer, which answers an oracle call by a value or by one call and makes at most 4,522 calls of its own
for each move or fall. So around a quantum adversary it is a quantum algorithm with two calls in two layers for each of the adversary's, and
with one where the adversary's register codes the answers of all oracles. -/
def ForgerIsAlgorithm : Prop := ∀ (G : Setup) all κ, ∃ ans, Hop.Reduction (forgingFallsLate G all κ) Act.isOra (fun _ => true)
  (forgerFallsLate G all κ) (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Chain.Written G.caps ·.2.2.2) ans KeyOnly.kinds 1 4522 1
/-- The same holds of the finder. -/
def FinderIsAlgorithm : Prop := ∀ (G : Setup) κ, ∃ ans, Hop.Reduction (findingFallsLate G κ) Act.isOra (fun _ => true)
  (fun A => KeyOnly.finder G.caps (seenFallsLate G true κ A)) (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set))
  (Chain.Written G.caps ·.2.2.2) ans KeyOnly.kinds 1 4522 1
/-- The second reduction is the run of one layer, with the counts of `Adaptive/Signer`. -/
def SignerIsAlgorithm : Prop := ∀ (G : Setup) κ pre, SignsCounted (thenSigning (findingFallsLate G κ) pre) (signerFallsLate G κ · pre)
  (fun s => ((), (), (s.1.2.2.1.1, s.1.2.2.1.2.1), s.1.2.2.2.set)) (Chain.Written G.caps ·.2.2.2)
/-- The game answers an oracle call by one call at the same point, with no draw and no change of state. -/
def OraclesPassed : Prop := ∀ (G : Setup) (α : Type) (last : α → Stand G → X Bool) z s,
  (gameFallsLate last).host (.move (.online (.ora z))) s = .ask (.inr z) fun o => .ret (o, s)
end Late
end MoulinMajority.Adaptive
