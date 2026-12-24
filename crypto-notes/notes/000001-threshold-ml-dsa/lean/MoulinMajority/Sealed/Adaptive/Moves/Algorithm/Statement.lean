import MoulinMajority.Sealed.Adaptive.Moves.Statement
import MoulinMajority.Sealed.Adaptive.Late.Light
import MoulinMajority.Sealed.Adaptive.OnBytes.Algorithm.Statement
/-! # The solvers for the sealed game on bytes with key runs and falls, as quantum algorithms

A fall is an adaptive corruption, and a standing machine has not fallen. The bounds of `Moves/Statement` and `Moves/Quantum/Statement` name two solvers against ML-DSA: the forger in the bounds on forgery, and the signer in the bounds on
keys and shares. The finder of keys is the signer without its last step. Each of the three is the run of one composed reduction: the relay, the part that forms the state of a fallen machine, the reduction to the game with late names, and a
solver for this game, over the full simulator and over the light one (`Late/Statement`, `Late/Light`). The routine is the code that answers a call of an oracle, here by at most two calls. Around an adversary with q calls in superposition in
depth d and h classical calls, the solver is a named circuit with 4 q calls in depth 4 d and with 2 h classical calls beside its own. This holds under some one-to-one code of the answers in a finite group, and for the forger and the signer
under each such code. `ForgerInBound` and `SignerInBound`, read at N = M, say that the terms of the quantum bounds are the advantages of these circuits. The count does not tell calls of H from private calls, so each such term is to be read
at four calls of H for each call in superposition. The solvers against the KEM are not covered here. `Moves/Statement` and `Moves/Quantum/Statement` price their work by hand.

One private oracle of the reduction is not uniform: it gives streams that yield the wide integers which a fall has shown. The layer `even` draws these streams in a classical step and keeps them, and `SameProgram` says that nothing else
changes. No sampler is joined for this draw or for the draw of streams that give a shown dither, so as written they have no code and no price. With the exact samplers that the two files below name they would take under 2^100 steps.

The headers of `Sealed/Adaptive/Keys/Algorithm/Statement` (key runs under falls) and of `Sealed/Adaptive/OnBytes/Algorithm/Statement` (bytes under falls) hold here too, but for the set-up, the head of the input of the PRF and the figures
that this header replaces. The solvers need quantum-accessible memory with an index and exact draws. They keep private random oracles, which no lemma trades for a standard assumption. An answer of up to 670 MB counts as one call. The KEM is
free code whose hashes count apart from H. No claim gives code for the choice of the point that an input names (a parse where keys and hashes of committees differ, `InputsApart`), for the cut of strings into parts, for tests of equality on
infinite lists of values, or for the test that gives the direction of a pair from its labels, which ranges over all sets of new parties and has five cases by hand.

Calls are counted. Work and memory are not. All figures on them are by hand, for committees of 128 and M = 2^59 steps of machines and falls, the most that the caps allow. Work is counted in steps of the solver. A resharing needs two
committees, so the first figure of a pair is for 256 machines and the second for 2^15. A permutation costs 2^18 steps. `Adaptive/Counted/Numbers` reads work against the core-SVP estimates for ML-DSA-65, 181.0 bits and 164.3 bits with a
quantum sieve. One key is void from about 2^180.9 and 2^164.2 steps on, and the sum over 2^23 keys from about 2^157.9 and 2^141.2, rounded as there. Below, counts of steps or calls from which a term is void are rounded down.

*Calls.* One fall can cost calls in proportion to all steps before it, so the count holds in sum over the game. The solver's own calls are about 2^82.2 and 2^84.9.

*Memory.* The routine reads no seed of a key of the KEM and runs no code of the KEM. Beside the data that the two files list, it reads the public keys, the hashes of the committees, the late pads and the keys of wide integers that falls
have set, and for each hash the parties that seal on it with their numbers. No claim bounds these lists. A copy and one reply open a session of a key run. As written the fall of its machine then stores four entries of 670 MB that the
routine reads for each standing machine of the game, each with a late pad of 17.6 MB. After 2^58 sessions these are 2^97.3 and 2^104.3 bytes, beside about 2^101 and 2^103 for the streams of batches. A resharing has 256 parties, so among 256
machines both simulators keep 2^101.3 pairs of values, which are 2^104.3 bytes. Among 2^15 machines the light one keeps 2^110.3 bytes and the full one 2^118.3. The bytes that standing machines were fed come on top, and no cap bounds their
length. Without quantum-accessible memory a call on streams scans up to 2^104 and 2^107.3 bits, and a circuit runs twice, so the sum is then void at 164.3 from 2^36.2 and 2^32.8 such calls on.

*Own work with indexed tables,* a form that is not written. The solver over ideal channels leads, and no counted program follows it for the game with late names. Take the example prices of `Adaptive/Counted` for the game without them:
2^53.9 steps for a move, 2^54.7 for a run at a party, and 2^61.4 more for a run with 16 replies. The proof counts 1,935 moves in that game for a step of a machine, where `Counted` states 2^13. Then 2^69.9 moves and 2^67 runs cost about
2^124.1 steps, since at most 2^55 runs get 16 replies. The formula of `Adaptive/Counted` does not use this. At the least cap on runs it gives 2^127.5 at 2^70 moves and 2^128.7 at 2^72, and at a larger cap up to 2^129.7. The other parts are
smaller. Inner steps that run again at falls take 2^118 steps. A process of a key run reads streams toward all machines, which takes 2^107.3 and 2^114.3. The replay of a fallen machine forms up to 2^10.3 pair keys in a step, which takes
2^106.2 steps for the PRF and 2^94.5 for Decaps. Two readings of each input and the hashes of tasks and keys take under 2^97 for short inputs. The signer adds 2^17 passes of the stock signer. Among 2^15 machines the full simulator draws
2^115.3 pairs of values, which adds nothing at one step for a pair and 0.2 bits at one step for each bit.

*The code as written* scans its lists and keeps processes as nested functions. Each figure takes strict evaluation, a test as one step, and a test of existence as a scan of the list with its repeats. It is the cost of one strategy within
the budget, the caps and the trust, so the worst case is no lower. Four onsets in a row are the values of M that void one key at 181.0 and at 164.3, and the sum at 181.0 and at 164.3.
- The test of a new name in a key run (`Chest.Hint`) nests three scans, over logged identifiers, logged nonces and sent ciphertexts. Let each machine start one key run (r = 1), let an old party start 2^58 batches on one draw, and let 2^57
  copies of a new party take a reply under one identifier with this nonce and new bytes as its ciphertext. This costs 2^186.5 and 2^193.9 tests with no fall. The onsets are 2^57.1, 2^51.5, 2^49.4 and 2^43.8 among 256 machines, and 2^54.6,
  2^49.0, 2^46.9 and 2^41.3 among 2^15. With a quarter of the steps as starts of new parties (r = 2^49 and 2^42) it costs about M^4 / 2 = 2^235, with the onsets 2^45.4, 2^41.3, 2^39.7 and 2^35.5.
- The search among the shown ciphertexts (`Ring.point` in `Adaptive/OnBytes/Model/Game`) indexes a list inside its scan. It runs up to ten times for a new name of a pair key, and twice for each pair key in the replay at a fall. Take 2^58
  starts of new parties, spread over all machines (2^66 ciphertexts, r = 2^50 and 2^43), and 63 falls in each committee. A search then costs up to 2^130.6 tests. Now 2^57 copies of a new party take a reply to round 1 under one identifier,
  each with new ciphertexts, and this machine falls last. This costs 2^197.8 to 2^198.8 tests.
- Each step wraps the processes of its machine once more, each wrap scans a list, and a refused input evaluates its process five times. Half of the steps on copies and first replies and half on refused inputs cost 2^175.3 tests with no
  fall.
- A call of the PRF at the label of pair keys runs the search among ciphertexts, at up to 2^133 tests among 2^67 shown ones. That is 2^261 at 2^128 calls. It voids one key at 181.0 from 2^47.9 calls on, and the sum from 2^24.8.
- A call on streams scans up to 2^71.6 and 2^75 entries. A call under a pair key finds its name by the value alone, among up to 2^66 shown keys. A call on a seal or on the hash of a tag scans up to 2^59 records, and the second also up to
  2^66 tags that have left.
- The relay takes over 2^47 steps to set a stream of a pair or a late pad into a private string, with no step and no fall. This voids the sum from 2^110.8 classical calls at 181.0, and from 2^93.1 in superposition at 164.3.

The simulator as written has no figure at these counts. `Late/Statement` has it past 2^181 steps at 2^64 batches, with a search at falls that grows with the number of committees. So no range is given in which the solvers as written have
content.

*Against the estimates.* Each of the four bounds has one advantage for each key. Table 1 gives the term of the loss if this advantage is the solver's own work over the price. It leaves out the run of the adversary, the answers to its calls
and the other terms. The columns at 164.3 take the solver's own steps as classical.

Table 1. The term for one key and its sum over 2^23 keys, among 256 or 2^15 machines, by hand.

| Own steps | One key, at 181.0 | The sum | One key, at 164.3 | The sum |
|-|-|-|-|-|
| 2^124.1, with indexed tables | 2^-56.7 | 2^-33.7 | 2^-40.0 | 2^-17.0 |
| 2^127.5, by the formula of `Adaptive/Counted` at 2^70 moves | 2^-53.3 | 2^-30.3 | 2^-36.6 | 2^-13.6 |
| 2^128.7, the same at 2^72 moves | 2^-52.1 | 2^-29.1 | 2^-35.4 | 2^-12.4 |
| 2^133.1, the first row with 9 bits for look-ups | 2^-47.7 | 2^-24.7 | 2^-31.0 | 2^-8.0 |
| over 2^186, as written, from r = 1 on | void | void | void | void |

Table 2 prices the answer to one classical call with indexed tables and a short input. A circuit runs twice, so a call in superposition costs twice as much, but for the first row, which is from Table 3 of `Adaptive/Counted/Numbers`. The
other columns give the numbers of calls from which the answers void the sum over 2^23 keys or one key. The adversary needs no secret for such a call. The spare
table is an artefact of the model, and `Sealed/Adaptive/OnBytes/Algorithm/Statement` has rows for seals, the
audit and dithers.

Table 2. The price of a call and the numbers of calls that void the term, by hand.

| Call | What the routine reads | Steps | The sum, classical, at 181.0 | One key | The sum, in superposition, at 164.3 | One key |
|-|-|-|-|-|-|-|
| H on 600 bits | the answer | 2^19.1 | 2^138.7 | 2^161.8 | 2^122.0 | 2^145.1 |
| PRF for a half of a pair key, or XOF or PRF at another label | one string of 2^25 bytes | 2^35.9 | 2^121.9 | 2^144.9 | 2^104.2 | 2^127.2 |
| PRF for a late pad | the pad and one such string | 2^36.5 | 2^121.3 | 2^144.3 | 2^103.6 | 2^126.6 |
| XOF for a stream of wide integers | four such strings | 2^37.9 | 2^119.9 | 2^142.9 | 2^102.2 | 2^125.2 |
| XOF for a stream of a pair | all streams of the pair and one such string | 2^40.3 | 2^117.5 | 2^140.6 | 2^99.8 | 2^122.9 |
| the spare table, for the streams of a pair | all streams of the pair, twice | 2^41.2 | 2^116.6 | 2^139.6 | 2^98.9 | 2^121.9 |

At 164.3 the sum is void at 2^128 calls of any kind. In full depth the search among challenges voids it from about 2^99 calls on, at four calls of H for each
and with constants left out (2^98 at the price of security/margins.md). A keyed function with a key of 256 bits in place of the private oracles costs
about 2^-7.8 for each key at 2^124.1 steps, which voids the sum. No bound has this term.

*More machines.* The claims here do not cap the number n of machines, and the bounds ask only for M + n ≤ 2^59. The specification ties a description of a committee to one key, so 2^23 keys of committees of 128 take 2^30 machines. These figures are lower
bounds there. Over the light simulator the work is 2^129.3 steps, which leaves sums of 2^-28.5 at 181.0 and 2^-11.8 at 164.3. The full simulator, which the four bounds name, draws 2^145.3 pairs of values. This leaves 2^-12.6 at 181.0 at one
step for a pair, or 2^-6.5 at one step for each bit, and voids the sum at 164.3. The own calls are about 2^99.7. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves
open Classical Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Late
open MoulinMajority.Sealed.OnBytes (Circuit)
variable {G : Setup} {α I' β D : Type} {W : Gear G}

/-! ## The reduction on uniform private oracles -/
/-- The streams that were drawn for shown wide integers, by party, draw, hash and integers. -/
abbrev Widened (G : Setup) := List ((Party G × Source × Dig × Vals) × (Fin 4 → Stream))
abbrev Beneath (G : Setup) := Prog (Act G ⊕ Cell G ⊕ Extra G) (Two Act.Reply (Two Cell.Ans Extra.Ans))
/-- Streams that give shown wide integers are drawn once and kept. All other calls pass. -/
def keeping : (y : Act G ⊕ Cell G ⊕ Extra G) → Widened G → Beneath G (Two Act.Reply (Two Cell.Ans Extra.Ans) y × Widened G)
  | .inr (.inr (.given i u th w)), l => (l.lookup (i, u, th, w)).elim ((fun v => (v, ((i, u, th, w), v) :: l)) <$> sample (Extra.given i u th w).law) fun v => pure (v, l)
  | y, l => .ask y fun r => .ret (r, l)
/-- Each private oracle is uniform. -/
def Extra.even : (c : Extra G) → PMF c.Ans | .given .. => unif _ | c => c.law
/-- The inner layer of the reduction, with these draws. -/
def even (W : Gear G) (pick : Pick G α) : Common.Layer (Start W) (Threshold.Move.Reply (S := layered W)) α Unit (Act.Reply (G := G)) Win where
  σ := (direct W pick).σ × Widened G
  Z := Cell G ⊕ Extra G
  V := Two Cell.Ans Extra.Ans
  ν := laws Cell.law Extra.even
  first i := (fun r => (r.1.1, r.1.2, r.2)) <$> ((direct W pick).first i).serve keeping []
  host x s := (fun r => (r.1.1, r.1.2, r.2)) <$> ((direct W pick).host x s.1).serve keeping s.2
  last a s := Prod.fst <$> ((direct W pick).last a s.1).serve keeping s.2
/-- Both layers. -/
def evenly (W : Gear G) (pick : Pick G α) := (replayer W α).comp (even W pick)
/-- What the routine reads of the state of the reduction. The seeds of the keys of the KEM are not among it. -/
def seen {pick : Pick G α} (s : (evenly W pick).σ) := let b := s.2.1.1.1; let c := b.chest
  ((c.vault, c.ring.made, c.ring.shown, c.opened, c.names, c.flows, c.lates, c.wides), b.who, b.pads, b.left, s.2.1.2)

/-! ## The claims -/
namespace Making
/-- Around each adversary the two forms of the reduction are one program. -/
def SameProgram : Prop := ∀ (G : Setup) (α : Type) (W : Gear G) (pick : Pick G α) A, (evenly W pick).run A = (unlayer W pick).run A
/-- The types of the answers of all oracles. -/
def kinds : List Type := OnBytes.kinds ++ [Short, Fin 4 → Stream, Pad]
/-- The calls of the reduction and of the solver below it, in the sum over the game, for a step, a fall or a read of the directory: 1,656 for each machine, 511,598 more, and 4,522 for each of
1,935 acts. One fall alone can cost more. -/
def stride (G : Setup) : ℕ := 1656 * G.n + 511598 + 4522 * 1935
/-- The solver's own calls for N steps, falls and reads of the directory. The first and last steps cost three charges of 4,522. The relay adds one call and one read for each machine, and
eight calls for each step. -/
def calls (G : Setup) (N : ℕ) : ℕ := 4522 * 3 + (1 + stride G) * G.n + (8 + stride G) * N
/-- The solver F around the relay and the reduction is the run of both over the layer L, and it makes own N calls of its own. Its routine reads the public keys, the hashes of the committees, the data
above, and the matrix, the coins of the seed and the written points of H, which low gives of L. The caps bound the written points. -/
def Solves (T : Site) (K : MoulinMajority.Kem) (pick : Pick G α) (L : Common.Layer Unit (Act.Reply (G := G)) Win I' (fun _ : Bytes => Out) β)
    (F : Attacker G Win → I' → Prog Bytes (fun _ => Out) β) (low : L.σ → D × (Bytes → Option Out)) (own : ℕ → ℕ) : Prop :=
  ∃ ans, Hop.Growing ((relay T K G α).comp ((evenly (gear K G) pick).comp L)) Threshold.Move.isOracle (fun _ => true)
    (fun A => F ((unlayer (gear K G) pick).run ((relay T K G α).run A))) (fun s => ((s.1.1, s.1.2.1), seen s.2.1, low s.2.2))
    (fun _ d => Chain.Written G.caps d.2.2.2) ans kinds 2 own 4
/-- The forger around the relay and the reduction for forgeries is an algorithm, over each of the two simulators. -/
def ForgerIsAlgorithm : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) κ, G.Fit →
  Solves T K (forging G) (forgingFallsLate G false κ) (forgerFallsLate G false κ) (fun s => ((s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (calls G) ∧
  Solves T K (forging G) (forgingLightLate G false κ) (forgerLightLate G false κ) (fun s => ((s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (calls G)
/-- So are the finder and the signer around the relay and the reduction for keys and shares. The signer makes 2^18 + 2 more calls. -/
def SolversAreAlgorithms : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) κ pre, G.Fit → let U := naming G; let n := calls G
  (Solves T K U (findingFallsLate G κ) (fun B => KeyOnly.finder G.caps (seenFallsLate G true κ B)) (fun s => ((s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) n ∧
    Solves T K U (thenSigning (findingFallsLate G κ) pre) (signerFallsLate G κ · pre) (fun s => ((s.1.2.2.1.1, s.1.2.2.1.2.1), s.1.2.2.2.set)) (n · + (2 ^ 18 + 2))) ∧
  Solves T K U (findingLightLate G κ) (fun B => KeyOnly.finder G.caps (seenLightLate G true κ B)) (fun s => ((s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) n ∧
    Solves T K U (thenSigning (findingLightLate G κ) pre) (signerLightLate G κ · pre) (fun s => ((s.1.2.2.1.1, s.1.2.2.1.2.1), s.1.2.2.2.set)) (n · + (2 ^ 18 + 2))
/-- The term for key-only forgery in the quantum bound on forgery is the advantage of the named circuit, over each of the two simulators. -/
def ForgerInBound : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) κ (A : Quantum.Attacker _ (Threshold.Move (onBytes T K G)) Threshold.Move.Reply Claim) q d h N, G.Fit →
  Sends Threshold.Move.isOracle A.shadow N → A.Caps Threshold.Move.isOracle 1 q d h →
  let R := relay T K G Claim; let U := evenly (gear K G) (forging G); let B := (unlayer (gear K G) (forging G)).run (R.run A.shadow)
  let n := calls G N + 2 * h; let P (C) := World.rom.nma65 true (forgerFallsLate G false κ B) = World.rom.nma65 true C
  Circuit (R.comp (U.comp (forgingFallsLate G false κ))) A q d n (forgerFallsLate G false κ B) P ∧
  Circuit (R.comp (U.comp (forgingLightLate G false κ))) A q d n (forgerLightLate G false κ B) P
/-- The term in the quantum bound on keys and shares is the advantage of the named circuit of the signer, over each of the two simulators, and the chance that signing fails. -/
def SignerInBound : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) κ pre (A : Quantum.Attacker _ (Threshold.Move (onBytes T K G)) Threshold.Move.Reply (Guess G)) q d h N, G.Fit →
  Sends Threshold.Move.isOracle A.shadow N → A.Caps Threshold.Move.isOracle 1 q d h →
  let R := relay T K G (Guess G); let U := evenly (gear K G) (naming G); let B := (unlayer (gear K G) (naming G)).run (R.run A.shadow)
  let n := calls G N + (2 ^ 18 + 2) + 2 * h; let P (C) := resigned G B pre κ = World.rom.nma65 true C + 1 / 2 ^ 171
  Circuit (R.comp (U.comp (thenSigning (findingFallsLate G κ) pre))) A q d n (signerFallsLate G κ B pre) P ∧
  Circuit (R.comp (U.comp (thenSigning (findingLightLate G κ) pre))) A q d n (signerLightLate G κ B pre) P
/-- The choice of the relay is a parse. If the keys have 1,568 bytes and differ, and the hashes v that it reads differ from committee to committee, then an input names one atom at most. -/
def InputsApart : Prop := ∀ (G : Setup) (T : Site) (pk : Party G → Bytes) (v : Party G → Dig), G.Fit → (∀ j, (pk j).length = 1568) → Function.Injective pk →
  (∀ i j, v i = v j → G.committee i = G.committee j) → let cx (ρ : ℕ) : Bytes := (G.members ρ).min.elim [] fun j => List.ofFn (v j)
  ∀ (a a' : Atom G) f, a.input T pk cx = some f → a'.input T pk cx = some f → a = a'
end Making
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves
