import MoulinMajority.Sealed.Adaptive.OnBytes.Statement
import MoulinMajority.Sealed.OnBytes.Algorithm.Statement
/-! # The solvers for the sealed game on bytes with falls, as quantum algorithms

A fall is an adaptive corruption, and a standing machine has not fallen. The bounds of `OnBytes/Statement` name the forger and the signer in key-only forgery of stock ML-DSA-65 with t shown, and the finder of keys is the signer without its last step.
Each of them is the run of one composed reduction: the relay, the part that forms the processes of a fallen machine, the reduction to the game over ideal channels, and a solver for this game. This holds over the
full simulator, which draws streams for all pairs of machines, and over the light one, which draws them for the parties of a session. The routine is the code that answers a call of an oracle, here by at most two calls.
Around an adversary with q calls in superposition in depth d and h classical calls, the solver is a named circuit with 4q calls in depth 4d and with 2h classical calls beside its own. This holds under some one-to-one
code of the answers in a finite group, and for the forger and the signer under each such code. `ForgerInBound` and `SignerInBound`, read at K = M, say that the terms of the quantum bounds are the advantages of these
circuits. The count does not tell calls of H from private calls, so each term for key-only forgery is to be read at four calls of H for each call in superposition. Under a code that does not write the bits of H in one
factor of the group, the standard oracle for H costs a further factor 2 by hand.

The headers of `Sealed/OnBytes/Algorithm/Statement` (what bytes change) and of `Sealed/Adaptive/Algorithm/Statement` (what falls change, with the derivation of the figures) hold here too. The solvers need quantum-accessible
memory with an index and exact draws. They keep private random oracles, which no lemma trades for a standard assumption. An answer of up to 670 MB counts as one call. The set-up and the maps `level` and `name` are free code
inside the solver. No claim gives code for the choice of the point that an input names (a parse where keys differ, `InputsApart`), for the cut of tasks and requests into parts, or for the draw of streams that give a stated dither.

Calls are counted. Work and memory are not counted. All figures on them are by hand, for 128 machines and 2^59 steps and falls, the most that the caps allow, with counters and indexed tables, unless a sentence says otherwise.
`Adaptive/Counted/Numbers` reads work against the core-SVP estimates for ML-DSA-65: the sum over 2^23 keys is void from 2^141.2 steps on at 164.3 bits, the figure for quantum solvers, and from 2^157.9 on at 181.0 bits.
The specified committee keeps one key, and at a cap of one key the bound is void from 2^164.2 and 2^180.9 steps on. This holds for forgery and for keys and shares alike. The figures leave out the acts of the set-up. The bounds allow nearly 2^90 of these, and the answers to them alone take up to 2^145.4 steps, which voids the sum at 164.3 bits.

*Calls.* One fall can cost calls in proportion to all steps before it, so the count holds in sum over the game. The relay passes a fall on, so the calls for a fall are not doubled. The solver's own calls are about 2^79.9
beside those for the set-up, which these claims do not cap.

*Memory.* The routine reads the keys with the list of fallen machines and their draws, the streams that open seals, the tags that were sent, the run keys and seeds with the values set under them, and the data of the solver over
ideal channels. It reads nothing of the state of the relay. No claim bounds these lists. 63 falls after 2^58 sessions bring them to about 2^101 bytes, within the budget. Without quantum-accessible memory a call for a stream
scans up to 2^104 bits, twice in a circuit, so the sum is then void at 164.3 bits from about 2^36.3 such calls on, and one key from 2^59.3. Beside these lists both simulators keep 2^99 pairs of values, which is 2^102 bytes, and the reduction keeps all bytes that
standing machines were fed, whose length no cap bounds.

*Own work.* The solver over ideal channels leads, with about 2^122.3 steps at the example prices of `Adaptive/Counted` and for messages of at most 2^24 bits, which no cap here demands. That count is not joined here, its
formula gives up to 2^127.5, and look-ups can add 9 bits. Inner steps that run again at falls take 2^118 steps if each has the price of a move, and they read 2^95 bytes of streams. Dithers take under 2^99 steps with a
sampler that is not joined, and the signer adds 2^17 passes of the stock signer. Bytes add two readings of each input, one when it comes and one at the fall of its machine, each with at most one stream of 2^25 bytes for
the audit. The relay reads a task once more and hashes its key and its committee, about 2^89 steps in all.

*The code as written* scans its lists and keeps processes as nested functions. Each figure here is the cost of one strategy, under strict evaluation and with a test as one step, so the worst case is no lower. Each step wraps the processes
of its machine once more, and each wrap scans a list. A feed that the process refuses writes nothing, is no step of a session, and reads the nested process five times. So M/2 steps of copies and first replies, and then M/2 refused
feeds, cost (5/16 + 1/192) M^3 tests, with no fall and within the budget. That is 2^175.3 at 2^59 steps and 2^166.3 at 2^56, and half a bit more if the nested phases are counted too. At 2^59 steps it voids one key at 164.3 bits, and the sum at
181.0 bits from 2^5.5 keys on. Copies of a ready batch with 32 requests each fill the list faster, which gives 2^176.3, or 2^177.1 with refused requests and the nested phases (2^168.1 at 2^56 steps). At this figure the sum over 2^23 keys is void from 2^52.6 steps
at 181.0 bits and from 2^47.0 at 164.3, and one key from 2^54.7 at 164.3. After 63 falls a call for a stream scans 2^70.6 to 2^71.6 entries,
both lists in a circuit, so up to 2^199.6 at 2^128 calls. This voids one key at 181.0 bits from 2^109.3 calls on. At each call for a stream the relay takes over
2^47 steps to set the stream into a private string, also with no step and no fall. For calls that read a whole stream, this voids the sum from 2^110 classical
calls at 181.0 bits, and from 2^92.3 calls in superposition at 164.3. It voids one key from 2^133 and 2^115.3 such calls
(code/calc/security/resets-moulin-majority-work.py). No figure is given for the simulator as written (`Adaptive/Statement`).

*Work for the calls of the adversary.* A circuit runs twice, and a permutation costs 2^18 steps. The last two columns give the number of calls in superposition from which the sum over 2^23 keys, and a single key, are void at 164.3 bits.

| Call | What the routine reads | Steps | The sum is void from | One key is void from |
|-|-|-|-|-|
| PRF, or XOF at another label | a private string of 2^25 bytes | 2^36.9 | 2^104.3 | 2^127.3 |
| XOF for the stream of a seal or of the audit | two such strings | 2^37.9 | 2^103.3 | 2^126.3 |
| XOF for a stream of a dither | all eight streams of the dither | 2^39.9 | 2^101.3 | 2^124.3 |
| XOF for a stream of a pair | all streams of the pair and one such string | 2^41.3 | 2^99.9 | 2^122.9 |
| the spare table, for the streams of a pair | all streams of the pair, twice | 2^42.2 | 2^99.0 | 2^122.0 |

The last row is 2^23.3 blocks of 256 bytes, so 2^151.3 blocks at 2^128 calls. No real attacker has the spare table, so the row above it leads for the scheme. Any 64 bytes serve as the run key or the seed in such a call, so the adversary needs no secret for it.
The prices take short inputs and a label that is fixed classically. A call of XOF with its label in superposition costs 2^41.3 steps, a longer input costs more, and Table 3 of `Adaptive/Counted/Numbers` prices H and ExpandA. The columns take the solver's own steps
as classical. In full depth the search among challenges voids the sum from about 2^99 calls on and one key from 2^110.7 on, at four calls of H for each and read
as n² / 2^225.3 for n calls, with constants left out. At the 4n² / 2^225.3 of security/margins.md these are 2^98 and 2^109.6. A classical call runs once, at
half the price. So classical calls of the last two rows void the sum in the
quantum bounds from 2^100.9 and 2^100.0 on. In the classical bounds, read at 181.0 bits, they void the sum from 2^117.6 and 2^116.7 on, and one key from 2^140.6 and 2^139.7 on.

*Private oracles.* A keyed function with a key of 256 bits in their place costs about 2^-11.4 for each key at 2^122.3 steps, which voids the sum. No bound has this term. Functions of limited independence need a cut
on lengths first, and would then cost about 2^160 products for the own calls and 2^260 at 2^128 calls.

No cap bounds the number of machines. At 2^30 of them the reads of streams at falls take about 2^129 steps and lead over the light simulator, which draws 2^121 pairs of values. The full one draws 2^145, which voids the sum
at 164.3 bits. The lists reach about 2^118 bytes and the own calls 2^97. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes
open Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Sessions (types Room)
open MoulinMajority.Sessions (Mac)
open MoulinMajority.Sealed.OnBytes (Circuit)
variable {G : Setup} {V α I' β T : Type}

/-- The types of the answers of all oracles. -/
def kinds : List Type := KeyOnly.kinds ++ [Dig, Mac, Mark, Bind, Stream, PairStreams, Fin 64 → Dig, Eight]
/-- The solver's own calls for K steps and falls. The set-up costs its calls and 4,522 for each of its other acts, once, with four more such charges for the
first and last steps. In sum over the game, a step or a fall is charged 276 for each machine, 138,219 more, and 4,522 for each of 391 acts in the game. -/
def calls (G : Setup) (n₀ M₀ K : ℕ) : ℕ := n₀ + 4522 * (M₀ + 4) + (276 * G.n + 138219 + 4522 * 391) * K
/-- What the routine reads of the state of the reduction. -/
def kept {D : Form G V} (s : (unlayer D).σ) := (s.2.1.vault, s.2.1.pads, s.2.1.left, s.2.2)
/-- The solver F around the relay and the reduction U is the run of both over the layer L, and it makes own K calls of its own. Its routine reads what view gives of U and the
matrix, the coins of the seed and the written points of H, which low gives of L. The caps bound the written points. -/
def Solves (N : Setting G V) (U : Common.Layer (Start N.form) (Threshold.Move.Reply (S := layered N.form)) α Unit (Act.Reply (G := G)) Win) (view : U.σ → (unlayer N.form).σ)
    (L : Common.Layer Unit (Act.Reply (G := G)) Win I' (fun _ : Bytes => Out) β) (F : Attacker G Win → I' → Prog Bytes (fun _ => Out) β)
    (low : L.σ → T × (Bytes → Option Out)) (own : ℕ → ℕ) : Prop :=
  ∃ ans, Hop.Growing ((relay N α).comp (U.comp L)) Threshold.Move.isOracle (fun _ => true) (fun A => F (U.run ((relay N α).run A)))
    (fun s => (kept (view s.2.1), low s.2.2)) (fun _ d => Chain.Written G.caps d.2.2) ans kinds 2 own 4
/-- The forger around the relay and the reduction for forgeries is an algorithm, over each of the two simulators. -/
def ForgerIsAlgorithm : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) n₀ M₀ S₀ M κ, G.Fit → Room N.form.driver n₀ M₀ S₀ M →
  Solves N (unlayer N.form) id (forgingFalls G false κ) (forgerFalls G false κ) (fun s => ((s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (calls G n₀ M₀) ∧
  Solves N (unlayer N.form) id (forgingLight G false κ) (forgerLight G false κ) (fun s => ((s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (calls G n₀ M₀)
/-- So are the finder and the signer around the relay and the reduction for keys and shares. The signer makes 2^18 + 2 more calls. -/
def SolversAreAlgorithms : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) n₀ M₀ S₀ M κ pre, G.Fit → Room N.form.driver n₀ M₀ S₀ M →
  let U := exposing N.form; let n := calls G n₀ M₀
  (Solves N U id (findingFalls G κ) (fun B => KeyOnly.finder G.caps (seenFrom G true κ B)) (fun s => ((s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) n ∧
    Solves N U id (thenSigning (findingFalls G κ) pre) (signerFalls G κ · pre) (fun s => ((s.1.2.2.1.1, s.1.2.2.1.2.1), s.1.2.2.2.set)) (n · + (2 ^ 18 + 2))) ∧
  Solves N U id (findingLight G κ) (fun B => KeyOnly.finder G.caps (seenLight G true κ B)) (fun s => ((s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) n ∧
    Solves N U id (thenSigning (findingLight G κ) pre) (signerLight G κ · pre) (fun s => ((s.1.2.2.1.1, s.1.2.2.1.2.1), s.1.2.2.2.set)) (n · + (2 ^ 18 + 2))
/-- The term of `BytesUnforgeableQuantum` is the advantage of the named circuit, over each of the two simulators. -/
def ForgerInBound : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) n₀ M₀ S₀ M κ
  (A : Quantum.Attacker _ (Threshold.Move (onBytes N)) Threshold.Move.Reply (Forgery (types G V))) q d h K, G.Fit → Room N.form.driver n₀ M₀ S₀ M →
  Sends Threshold.Move.isOracle A.shadow K → A.Caps Threshold.Move.isOracle 1 q d h →
  let U := unlayer N.form; let B := U.run ((relay N _).run A.shadow); let n := calls G n₀ M₀ K + 2 * h
  let P (C) := World.rom.nma65 true (forgerFalls G false κ B) = World.rom.nma65 true C
  Circuit ((relay N _).comp (U.comp (forgingFalls G false κ))) A q d n (forgerFalls G false κ B) P ∧
  Circuit ((relay N _).comp (U.comp (forgingLight G false κ))) A q d n (forgerLight G false κ B) P
/-- The term of `BytesSecretQuantum` is the advantage of the named circuit of the signer, over each of the two simulators, and the chance that signing fails. -/
def SignerInBound : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) n₀ M₀ S₀ M κ pre
  (A : Quantum.Attacker _ (Threshold.Move (onBytes N)) Threshold.Move.Reply Guess) q d h K, G.Fit → Room N.form.driver n₀ M₀ S₀ M →
  Sends Threshold.Move.isOracle A.shadow K → A.Caps Threshold.Move.isOracle 1 q d h → let U := exposing N.form; let B := U.run ((relay N _).run A.shadow)
  let n := calls G n₀ M₀ K + (2 ^ 18 + 2) + 2 * h; let P (C) := resigned G B pre κ = World.rom.nma65 true C + 1 / 2 ^ 171
  Circuit ((relay N _).comp (U.comp (thenSigning (findingFalls G κ) pre))) A q d n (signerFalls G κ B pre) P ∧
  Circuit ((relay N _).comp (U.comp (thenSigning (findingLight G κ) pre))) A q d n (signerLight G κ B pre) P
/-- Where the keys of the committee differ, an input of Hash, XOF or PRF names one point at most. -/
def InputsApart : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V), G.Fit → N.Apart → ∀ (a a' : Atom G) f, a.input N = some f → a'.input N = some f → a = a'
end MoulinMajority.Adaptive.Sealed.OnBytes
