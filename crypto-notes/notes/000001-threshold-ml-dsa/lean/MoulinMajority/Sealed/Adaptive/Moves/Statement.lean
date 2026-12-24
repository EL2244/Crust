import MoulinMajority.Sealed.Adaptive.Moves.Relay
import MoulinMajority.Sealed.Adaptive.Moves.Claims
/-! # The sealed game on bytes with key generation, resharing and falls: the claims for classical calls

The game and its limits are in `Moves/Game`. While the budget, the caps and the trust of new parties hold for all keys, a forgery costs one key-only forgery of stock ML-DSA-65 with t shown for each key, the terms of the layer, the terms of
the KEM and the terms of the step to bytes. A key or a share costs one such forgery too, by a forger that signs a random message with the found key and fails with chance at most 2^-171. This bound has no term for two messages with one μ,
and a share counts only whole. The claims are a weaker form of the part of Theorem E of proofs/resets-moulin-majority.md on forgery and secrecy. Rule 10 there, which gives up one key alone, is missing, and so are the first bytes behind seeds and
hedges. `Moves/Game` lists further limits. The forms from EUF-CMA of the stock signer and from MLWE and SelfTargetMSIS are absent. `Moves/Quantum` has the claims for calls in superposition. The tie to the Rust code lies apart, in
`ties/Refine/MoulinSealedBound/AdaptiveMoves`, with limits of its own.

All solvers run the relay of `Moves/Relay` around the adversary, and then the reduction of `Moves/Reduction` or the code of `Moves/Solver`. The counts and the terms are those of `Moves/Claims`, beside those of the relay. The notes of
`Sealed/Adaptive/Keys/Statement` hold here, but for its figures, its free set of pairs and its free start of a new party.

*Premises.* Each committee of the set-up, used or not, has 3 ≤ T ≤ N ≤ 128, the small parameter set and indices that rise within 1 to 128. Public keys of the KEM have 1,568 bytes, and so have ciphertexts under each byte string as key. Each
committee has 96 free bytes. All calls of oracles, with those of honest code and of the reductions, number at most 2^258. In the headers n counts machines (G.n), and in the definitions it counts the calls of the adversary.

*Programmed oracles.* All oracles are random, and the reductions program some of them. So the solvers against ML-DSA guess no set of parties and no good party. Falls cost a larger error of the check (2^-202 against 2^-329), a guessed
ordered pair in the solver against the KEM, and one term for equal keys. A fall sets values after their use: under the pair keys and run keys of the fallen machine, its late pads, the streams behind its dithers, the key and the streams
behind its wide integers, the coins of its ciphertexts, the streams under seals and the hashes of tags. Calls under shown hedges, draws, secrets, seeds and secrets of the KEM go to private oracles. With no fall the reduction sets streams
under seals and hashes of tags as tags leave, streams under run keys at a disclosure, and streams behind dithers at a disclosure or an audit. The forger writes points of H and answers ExpandA at its seed. The KEM calls none of the oracles.
For ML-KEM this is a heuristic. Its G is SHA3-512, as Hash is, its SampleNTT reads SHAKE128 on 34 bytes, as ExpandA does, and its J and PRF are SHAKE256, as H is. That the inputs lie apart is part of the heuristic.

*Counts.* M counts approvals, bids, falls and reads of the directory. The relay adds one read and one call for each of the n machines, at most four calls for each step, and one private call for each call. So the caps are read at M + n, and
they allow M + n ≤ 2^59. Nothing else caps n. Theorem E of proofs/resets-moulin-majority.md allows 2^79 messages. In honest use 2^59 steps give at most 2^49.2
online phases of 128 signers, at seven steps for each signer.

*Settings.* All figures below are by hand: a script evaluates the terms, and counts of work come from reading the definitions. They take committees of 128 with f = 63, M + n = 2^59 and 2^128 calls. A move needs two committees. The
specification gives each description of a committee one key and new KEM keys, so there 256 machines hold one key and one move, 2^15 machines hold 256 descriptions, and 2^23 keys take 2^30 machines. Here each committee may make any number of keys.

*The terms of the KEM.* A move may go to any committee, so these terms run over all n (n - 1) ordered pairs, also of machines that never step or never meet. The number r bounds the bids that open a key run at one machine, also those that
are refused or go to a fallen machine. No machine enforces r. Approvals would not give it, since a copy that is taken after an approval and before the draw resumes at will. Only r = M holds for each adversary. One key with one move needs
r = 2. At r = 1 no key moves, but for tags that the network guesses or gets through the KEM. This is by reading, since no claim under falls ties a store at a new committee to steps of the old parties. There are m = r n (n - 1) places for
ciphertexts (a pair and a number up to r), made or not, though a play makes at most 2^67 ciphertexts. The bound holds the failure rate times m, the rate of two equal ciphertexts times m (m + r), and for each pair an advantage in IND-CCA2
with one key and r challenges and the guess 4 c / 2^256 at c calls. No claim computes a rate or an advantage for ML-KEM. Table 1 takes failures at 2^-174.8 and equal ciphertexts at 2^-256. The second rate is the least that a KEM can have.
For ML-KEM it is a heuristic, which neither IND-CCA2 nor FIPS 203 gives.

Table 1. Failed and repeated ciphertexts, by hand.

| Machines | r | Places | Failures | Repeats |
|-|-|-|-|-|
| 256 | 1 | 2^16 | 2^-158.8 | 2^-224 |
| 256 | 2^23 | 2^39 | 2^-135.8 | 2^-178 |
| 256 | 2^59 | 2^75 | 2^-99.8 | 2^-106 |
| 2^15 | 1 | 2^30 | 2^-144.8 | 2^-196 |
| 2^15 | 2^23 | 2^53 | 2^-121.8 | 2^-150 |
| 2^15 | 2^59 | 2^89 | 2^-85.8 | 2^-78 |
| 2^30 | 1 | 2^60 | 2^-114.8 | 2^-136 |
| 2^30 | 2^59 | 2^119 | 2^-55.8 | 2^-18 |

Table 2 sums the advantages and guesses, with one advantage for each place, on two readings. Both are conventions. The first reads work against the core-SVP estimate of 252.6 bits for ML-KEM-1024 (security/margins.md, Table 2), with a
step as one unit. ML-DSA-65 has 181.0 bits in this model, and is read so below. The second takes a search on the 32 bytes of coins, at 2^-256 for each trial and place and 2^18 steps for a trial. It prices a ciphertext at 2^274 steps and
leaves out the lattice problem. At equal work the first reading leads by 21.4 bits. Each reading has three columns: a call as one trial, the work of the solver with indexed tables, and its work as written (below).

Table 2. The advantages and guesses at 2^128 calls, by hand.

| Machines | r | At 252.6 bits: a call as a trial | Indexed | As written | By the search: a call as a trial | Indexed | As written |
|-|-|-|-|-|-|-|-|
| 256 | 1 | 2^-90.6 | 2^-67.4 | 2^-49.6 | 2^-109.7 | 2^-88.8 | 2^-71 |
| 256 | 2^23 | 2^-67.6 | 2^-44.4 | 2^-9 | 2^-89 | 2^-65.8 | 2^-30.4 |
| 256 | 2^59 | 2^-31.6 | 2^-8.4 | void | 2^-53 | 2^-29.8 | void |
| 2^15 | 1 | 2^-76.6 | 2^-53.4 | 2^-35.6 | 2^-95.7 | 2^-74.8 | 2^-57 |
| 2^15 | 2^23 | 2^-53.6 | 2^-30.4 | void | 2^-75 | 2^-51.8 | 2^-2.4 |
| 2^15 | 2^59 | 2^-17.6 | void | void | 2^-39 | 2^-15.8 | void |
| 2^30 | 1 | 2^-46.6 | 2^-23.4 | void | 2^-65.7 | 2^-44.8 | 2^-11.4 |
| 2^30 | 2^59 | void | void | void | 2^-9 | void | void |

The advantages and guesses lead all other terms but those for ML-DSA. At equal work the first reading passes the term for one key of ML-DSA from about 2^72 places on, so at r = M, and the sum over 2^23 keys from about 2^95 places on.
At r = 2 the places double, so the first rows become 2^-157.8 and 2^-222 in Table 1, and 2^-89.6, 2^-66.4, 2^-48.6, 2^-109.4, 2^-87.8 and 2^-70 in Table 2. Other conventions move the first reading. The rough setting of the estimator
gives 241.8 bits, at the same 181.0 for ML-DSA-65, and each cell loses 10.8 bits more. At 262.3 bits in gates the lattice problem leads the search by 11.7 bits. With a call as one unit, as in Table 1 of security/margins.md, its first
column gains about 18 bits. With one advantage for each pair and no factor r, which no claim gives, it leads up to r = 2^21 alone. The first reading passes 1 from 2^252.6 / m steps, and the search from 2^256 / m trials.

The guesses alone pass 1 once n^2 c reaches 2^254: from 2^238 calls among 256 machines and from 2^224 among 2^15. Repeats pass 1 once n^2 r reaches 2^128: from 2^34.5 machines at r = 2^59 and from 2^52.5 at r = 2^23. With the failure rate
in place of 2^-256 they pass 1 from 2^87.4 places, so among 2^15 machines at r = 2^59, and give 2^-24.8 among 256.

The game of the solver has two phases and r challenges. `Adaptive/OnBytes/Single` bounds its advantage by r advantages with one challenge, so the loss against one key and one challenge is the factor m. `MoulinMajority/StandardKem` leads on to the
usual game under a heuristic premise on the spread of ciphertexts, at the count of Decaps times the spread for each place. At a spread of 2^-255 this is 2^-172 to 2^-113 among 256 machines and 2^-158 to 2^-99 among 2^15, from r = 1 to r =
2^59. No claim joins these steps. The solver calls Encaps and Decaps at most 2^8 (M + n) times, which passes the usual cap of 2^64 for one key from 2^56 steps on.

*The other terms.* The error of the check is at most 2^-202 for each part in a run, the figure at T = N = 128. It is charged on a cap that no premise bounds from above and that is at least min(n, 256) (M + n). At this least cap it is
about 2^-135 at T = 128 and 2^-255 at T = 3. Each key costs 1.07 times the power
511/512 of the advantage, with the terms for fixed points and for failed signing inside the power, plus 2^-133, which sums to 2^-110 over 2^23 keys. The terms of the layer are 2^-189 among 256 machines and 2^-182 among 2^15, and those for
collisions pass 1 from about 2^255 calls on. The step to bytes pays n^2 times the chance of two seeds with one public key or of two committees with one hash, and 2^-1900 for streams whose words are spent. For ML-KEM the first chance is near
2^-256, which no claim computes. This gives 2^-240 and 2^-226.

*What voids or excuses.* `Moves/Game` has the rules. With no approval, the claims on all keys are void for good after one start of a new party on another public part, four steps at each member of one committee, f + 1 falls in any committee,
or about 2^24 steps at one machine. A lower cap on keys lowers the sum over keys, and about twice as many steps pass it. The cap cannot be lifted, since 2^59 steps make 2^58 identifiers, and 2^58 times the term for one key below passes 1.
The cap on resharings stands in the goal, and no premise or term reads it. T - f approvals and f falls in the weakest committee of the set-up excuse a message under a key that the network has moved there and that they name.

*The work of the solvers against ML-DSA* is not counted, and it voids the bounds long before the terms of the layer do. They carry the relay, the reduction and the simulator. `Moves/Algorithm/Statement` counts their calls and derives these
figures, which are read at the core-SVP estimate of 181.0 bits for ML-DSA-65.
- With indexed tables, a form that is not written, a solver takes about 2^124.1 steps of its own among 256 or 2^15 machines. This rests on the example prices of `Adaptive/Counted`, which counts for another game and another class of
  adversaries and is not joined. It leaves 2^-56.7 for one key and 2^-33.7 over 2^23 keys, or 2^-30.3 to 2^-28 by the formula of that file, beside the answers to calls, which lead from about 2^105 calls of H on. Among 2^30 machines the sum
  is 2^-28.5 or more over the light simulator, and 2^-12.6 over the full one, which the bounds name, at one step for each pair of values that it draws (2^-6.5 at one step for each bit).
- The answers to calls void the sum over 2^23 keys from about 2^138.7 short calls of H or Hash, 2^118.9 to 2^121.9 calls of XOF or PRF, 2^117.5 calls of XOF for streams of pairs, or 2^116.6 calls on the spare table. One key is void from
  2^23 times as many calls. At 2^128 calls the sum is 2^-10.7 for short calls, 2^-3.6 for ExpandA (at 2^26.3 steps, `Adaptive/Counted/Numbers`) and void for the others, where one key keeps 2^-17 to 2^-11.6. So Table 2 stands at a count at
  which the whole bound may say nothing.
- As written the reduction takes over 2^186 steps of its own from r = 1 on, and about 2^235 from r = 2^49 on among 256 machines. Both void one key. So do its answers to 2^48 calls of the PRF after 2^59 starts. The relay as written voids the
  sum from 2^110.8 calls on streams, with no step. The simulator as written has no figure at these counts, so no range is given in which the solvers as written have content.
- No code is given for the choices of the relay, for the cut of strings into parts, for the direction of a pair under its labels, or for tests of equality on infinite lists of values. No sampler is joined for the draws of streams that give
  a shown dither or shown wide integers, so these draws have no price as written.

*The work of the solver against the KEM* is not counted either, nor are its calls beside Encaps and Decaps. It runs the relay, all honest code and the replay at falls, answers each call whole, and logs each call of the PRF at the label of
pair keys. The search takes a trial at the price of one permutation, which is low for a trial. With indexed tables 2^128 calls on the spare table cost 2^169.2 steps, which pay for 2^151.2 trials. Calls of XOF for streams give 1 bit less,
and other calls of XOF or PRF 2 to 5 bits less. At r = 2^59 the indexed columns are void from 2^136.3 calls among 256 machines and from 2^122.3 among 2^15 at 252.6 bits, and from 2^157.7 and 2^143.7 by the search. The solver's own steps
are about 2^114 and 2^116 if a step of a machine has the price of a move in `Adaptive/Counted`. As written each call scans up to 2^59 shown draws, or searches the shown ciphertexts with an index inside the scan. At r = 2^59 the solver's
own searches then void the term with no call at 252.6 bits. By the search they bring it near 1 among 256 machines, where 2^66 calls void it, and they void it among 2^15. Work on the KEM is free code, so it passes into all solvers as work
of the adversary. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
open Classical Common Common.Threshold Finset Moulin.Proof
variable {G : Setup} {α : Type} {T : Site} {K : MoulinMajority.Kem}

/-- Committees have 96 free bytes, and public keys have 1,568 bytes. -/
def Site.Even (T : Site) (K : MoulinMajority.Kem) : Prop := (∀ ρ, (T.context ρ).length = 96) ∧ ∀ x, (K.gen x).1.length = 1568
/-- The chance that two seeds give one public key. -/
def sameKey (K : MoulinMajority.Kem) : ℝ := ((unif (Dig × Dig)).toOuterMeasure {x | (K.gen x.1).1 = (K.gen x.2).1}).toReal
/-- The terms of the step to bytes: two machines with one key, two committees with one hash, and streams whose words are spent. -/
def byteTerm (K : MoulinMajority.Kem) (G : Setup) : ℝ := G.n ^ 2 * (sameKey K + 1 / 2 ^ 512) + 1 / 2 ^ 1900
/-- The starts of key generations and resharings at machine i. -/
def keyStart (i : Party G) : Threshold.Move (onBytes T K G) → Bool
  | .step j _ (.inr (.open _ task ..)) => decide (j = i) && ((decodeParts task).getD []).getD 1 [] ∈ [[1], [3]]
  | _ => false
/-- At most M steps, falls and reads of the directory. Each machine starts at most r key runs. -/
def Paced (A : Threshold.Adversary (onBytes T K G) α) (M r : ℕ) : Prop := Sends Threshold.Move.isOracle A M ∧ ∀ y i, Law.Calls (keyStart i) (A y) r
/-- All ordered pairs of two machines. -/
def pairs (G : Setup) : Finset (Party G × Party G) := univ.offDiag

/-- A forgery, against a classical adversary with n calls. -/
def Unforgeable : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n M r A, T.Even K → Fits (gear K G) (n + 4 * M + G.n) (M + G.n) →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Paced A M r → let m := M + G.n; let c := n + 4 * M + G.n + own G m; let B := (relay T K G _).run A
  reach T K forged A ≤ lossFalls G (fun κ => World.rom.nma65 true (forgerFallsLate G false κ ((unlayer (gear K G) (forging G)).run B)) + fixedPoint c (moves m)) +
    collision c (moves m) + addedTerm (.counted (n + 4 * M + G.n)) G (own G m) m + kemTerm judged (pairs G) r B c + byteTerm K G
/-- A key, or the share of a party that never fell. -/
def Secret : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n M r pre A, T.Even K → Fits (gear K G) (n + 4 * M + G.n) (M + G.n) →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Paced A M r → let m := M + G.n; let c := n + 4 * M + G.n + own G m; let B := (relay T K G _).run A
  reach T K exposed A ≤ lossFalls G (fun κ => resigned G ((unlayer (gear K G) (naming G)).run B) pre κ + fixedPoint c (moves m)) +
    addedTerm (.counted (n + 4 * M + G.n)) G (own G m) m + kemTerm sighted (pairs G) r B c + byteTerm K G
/-- The relay answers a call by one call below and one private call at most, with no draw and no change of state, and keeps the counts. -/
def Relays : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (α : Type),
  Law.Pointwise Threshold.Move.isOracle (Sum.elim Threshold.Move.isOracle fun _ => true) 2 (relay T K G α).host ∧
  (relay T K G α).Profile Threshold.Move.isOracle Threshold.Move.isOracle (· + 1) ∧
  ∀ n M r A, Paced A M r → (relay T K G α).Own Threshold.Move.isOracle (onBelow Threshold.Move.isOracle) A (4 * M + G.n) ∧
    Moves.Paced ((relay T K G α).run A) (M + G.n) (pairs G) r ∧
    ((∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → ∀ i, Law.Calls Threshold.Move.isOracle ((relay T K G α).run A i) (n + 4 * M + G.n))
/-- What is won on bytes is won by the relay. -/
def ToProcess : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem), G.Fit → T.Even K →
  (∀ A, reach T K forged A ≤ chance (gear K G) forged ((relay T K G _).run A) + byteTerm K G) ∧
  ∀ A, reach T K exposed A ≤ chance (gear K G) exposed ((relay T K G _).run A) + byteTerm K G
/-- The game answers a call of an oracle by one call at the same point, with no draw and no change of state. -/
def OraclesPassed : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) x g, (modelOnBytes T K G).answer (.oracle x) g = .ask x fun y => .ret (y, g)
/-- With at most f falls in each committee and e forked parties in each session, where f + e is below the threshold, the budget holds on each path. -/
def Borne : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (α : Type) (e : ℕ → ℕ) (o : (z : Octet G) → Octet.Ans G z) (A : Threshold.Adversary (onBytes T K G) α), G.Fit →
  (∀ ρ, (G.members ρ).Nonempty → G.f ρ + e ρ < G.threshold ρ) → ∀ y ∈ (fixed o ((modelOnBytes T K G).play ∅ A)).support, Forked (asRead y.2).log e → Budget (asRead y.2).log
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
