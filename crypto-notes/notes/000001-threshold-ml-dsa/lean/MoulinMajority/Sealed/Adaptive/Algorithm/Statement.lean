import MoulinMajority.Sealed.Adaptive.Statement
import MoulinMajority.Sealed.Algorithm.Statement
/-! # The solvers for the sealed layer with falls, as quantum algorithms

A fall is an adaptive corruption, and a standing machine has not fallen. The bounds of `Sealed/Adaptive/Statement` name two solvers: the forger in the bounds on forgery, and the
signer in the bounds on keys and shares. The finder of keys is the signer without its last step. Each of the three is one program that runs the adversary once, over the full simulator, which draws
streams for all pairs of machines, and over the light one, which draws them for the parties of a session. Its routine, the code that answers the adversary's
calls of oracles, gives a value from its data or makes one call. Around an adversary with q calls in superposition in depth d and h classical calls, the solver
is a named circuit with 2 q calls in depth 2 d, and with h classical calls beside its own, under some one-to-one code of the answers.
`ForgerInBound` and `SignerInBound` say that the terms of the quantum bounds are the advantages of these circuits.

The header of `Sealed/Algorithm/Statement` holds here too: on codes of answers, on private oracles at uncountably many points, which no lemma trades for a standard
assumption, on answers of up to 670 MB that count as one call, and on free code (the set-up, the code of messages and the map `level`). Its figure for the code as written, over 2^172,
is that of the nested processes below. This header gives what falls change. Its figures on work and memory are by hand. Unless a sentence says otherwise they
are for 128 machines and 2^59 steps and falls, the most that the
caps allow, with counters and indexed tables. They leave out the acts of the set-up. The bounds allow nearly 2^90 of these. At the prices of `Adaptive/Counted` the solver's answers to
them cost up to 2^145.4 steps (its formula gives 2^147.7 with patches, which a set-up with no batch causes for at most 2^23 key generations, in under 2^92
steps) and keep up to 2^132 pairs of values. A record is the reduction's note of one sealed message. It is shut until each standing party has sent its tag on
it.

*Calls.* One fall can cost calls in proportion to all steps before it. The claims bound the sum, since a machine falls once, a record opens once and a step
runs again once. The solver's own calls are about 2^79.9 beside those for the set-up, which these claims do not cap.

*Memory.* The routine reads the pair keys and hedges with the list of fallen machines and their draws, the streams that open sealed messages, the tags that parties have
sent, the shown run keys and seeds with the values set under them, and the data of the solver over ideal channels. This needs quantum-accessible memory with
an index, and no claim bounds the lists. A copy and one reply open a session, and a fall stores two entries of 670 MB for each standing partner in each session of
the fallen machine. So 63 falls after 2^58 sessions bring the lists to about 2^101 bytes, within the budget, where static corruption gives 2^95. Without such
memory a call on streams scans up to 2^104 bits, 2^72 times the length of its answer, and a short call under a run key scans 2^81 bits. Beside the data,
the reduction keeps all inputs of standing machines and the replies behind each record, and both simulators keep 2^99 pairs of values. These are 2^102 bytes, the
larger part of the memory.

*Work.* Calls are counted, and work is not. The solver over ideal channels leads. `Adaptive/Counted` counts programs that follow it, for another class of
adversaries, and is not joined here. Its example prices are 2^53.9 steps for a move, 2^54.7 for a run at a party, and 2^61.4 more for a run with 16 replies. They hold for
strings of at most 2^24 bits, which no cap here demands of messages, and for a setup whose text inverts the map of committees. The
reduction makes 2^67.6 moves (391 for a step by the proof, where `Counted` states 2^11) and 2^66 runs. A reply to a run needs a step of its party, so at most 2^55 runs get
16 replies, and the sum is about 2^122.2 steps. The formula of `Adaptive/Counted` does not use this and gives 2^125.2, or 2^127.5 at 2^70 moves. Look-ups can add 9 bits.
The reduction runs each step of a party once with no secrets and once more after the fall of its machine, and up to 33 inner steps again for a record that is
shut at this fall. That is at most 2^118 steps if an inner step has the price of a move. Each such record needs a copy and a reply, and reads the streams of two pairs for each machine,
about 2^95 bytes in all. Three steps can cause 64 draws of streams for a stated dither, under 2^99 steps with the exact sampler of `MoulinMajority/Counted`, which is not joined. The signer
adds 2^17 passes of the stock signer. In sum a solver takes about 2^122.3 steps.

*The code as written* scans its lists and keeps processes as nested functions. Three costs lead, under strict evaluation and with a test as one step. Each is the cost of one strategy, so
the worst case is no lower.
- Each step wraps the processes of its machine once more, and each wrap scans the list of open messages. A copy of one process and a first reply, repeated over M steps, cost M^3 / 24
  tests with no fall. That is 2^172.4 at 2^59 steps. A refused input reads the nested process three times, so M/2 such steps and then M/2 refused inputs cost (3/16 + 1/192) M^3 tests, or 2^174.6.
- 63 falls after 2^58 sessions show 2^70.6 run keys. Each is put at the end of a list, which takes 2^140.2 steps in all.
- A call on streams then scans this list, or under the oldest key the list of set streams, which is twice as long. That is 2^198.6 to 2^199.6 tests at 2^128 calls. A circuit scans both
  lists, 2^72.2 entries.

The simulator as written passes 2^181 steps at 2^64 batches (`Adaptive/Statement`), more batches than this game allows, and no figure is given for it here.

*Against the estimates.* `Adaptive/Counted/Numbers` reads work against the core-SVP estimates for ML-DSA-65, 181.0 bits and 164.3 bits with a quantum sieve. Each of the four bounds has one
advantage for each key. Table 1 gives the term of the loss if this advantage is the solver's own work over the price. It leaves out the run of the adversary, the answers to its
calls and the other terms, among them 2^-133 for each key, or 2^-110 over 2^23 keys. The columns at 164.3 take the solver's own steps as classical. In superposition
the steps of the first row would pay for 2^104.3 calls of H, which search the 2^225.3 challenges with a chance of about 2^-16.7 for each key, and this voids the sum.

Table 1. The term for one key and its sum over 2^23 keys, by hand.

| Own steps | One key, at 181.0 | The sum | One key, at 164.3 | The sum |
|-|-|-|-|-|
| 2^122.3, with indexed tables | 2^-58.5 | 2^-35.5 | 2^-41.8 | 2^-18.8 |
| 2^127.5, by the formula of `Adaptive/Counted` at 2^70 moves | 2^-53.3 | 2^-30.3 | 2^-36.6 | 2^-13.6 |
| 2^131.3, the first row with 9 bits for look-ups | 2^-49.5 | 2^-26.5 | 2^-32.8 | 2^-9.8 |
| over 2^174.6, as written | 2^-6.3 or more | void | void | void |

The sum is void from 2^157.9 steps at 181.0 and from 2^141.2 at 164.3. A call on streams is answered whole, in about 2^40 steps at 2^18 for a permutation, and a circuit runs twice. So
the sum is void from about 2^118 classical calls on streams at 181.0, and from about 2^100 in superposition at 164.3 (2^117 at 181.0). At 164.3 one key is void from about 2^123 such
calls, and the sum at 2^128 calls of any kind. In full depth about 2^100 calls of H void the sum too, with constants left out (2^99 at the price of
security/margins.md), since the circuit makes two for each, and so do 2^90 acts of the set-up at 164.3.
As written, the nested processes void one key at 164.3 from about 2^55.5 steps of the adversary on, and the sum from 2^47.8 steps at 164.3 and 2^53.4 at 181.0. The scans void one key at
181.0 from about 2^109.3 calls on streams on, and the sum from 2^86.3.
A keyed function with a key of 256 bits in place of the private oracles costs about 2^-11.4 for each key at 2^122.3 steps, which voids the sum. If the exchange is made
once for all keys, it costs 2^-20 at the 2^118 steps of the layer alone, and about 2^-12.7 with the 2^67.6 moves of the game at the price of a move. These figures leave out the run of the
adversary and the answers to its calls. The term is 1 at 2^128 steps, so from about 2^88 calls on streams. No bound has this term.

No cap bounds the number of machines. At 2^23 committees of 128 the reads of streams after falls take about 2^129 steps, and lead over the light simulator. This one draws 2^121 pairs
of values at the falls in one committee. The full one draws 2^145, which voids the sum at 164.3 bits. The lists reach about 2^118 bytes, and the own calls 2^97. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed
open Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Sessions (types Room)
open MoulinMajority.Sessions (Mac)
open MoulinMajority.Sealed (Circuit)
variable {G : Setup} {V α I' β T : Type} {D : Form G V}

/-- The types of the answers of all oracles. -/
def kinds : List Type := KeyOnly.kinds ++ [Dig, Mac, Mark, Bind, Stream, PairStreams, Fin 64 → Dig, Eight]
/-- The solver's own calls for N steps and falls. The set-up costs its calls and 4,522 for each of its other acts, once, with four more such charges for the
first and last steps. In the sum over the game a step or a fall is charged 276 for each machine, 138,208 more, and 4,522 for each of 391 acts. One fall alone can cost more. -/
def calls (G : Setup) (n₀ M₀ N : ℕ) : ℕ := n₀ + 4522 * (M₀ + 4) + (276 * G.n + 138208 + 4522 * 391) * N
/-- What the routine reads of the state of the reduction. -/
def kept (s : (unlayer D).σ) := (s.2.1.vault, s.2.1.pads, s.2.1.left, s.2.2)
/-- The solver F around the reduction U is the run of U over the layer L, and it makes own N calls of its own. Its routine reads what view gives of U and the
matrix, the coins of the seed and the written points of H, which low gives of L. The caps bound the written points. -/
def Solves (U : Common.Layer (Start D) (Threshold.Move.Reply (S := layered D)) α Unit (Act.Reply (G := G)) Win) (view : U.σ → (unlayer D).σ)
    (L : Common.Layer Unit (Act.Reply (G := G)) Win I' (fun _ : Bytes => Out) β) (F : Attacker G Win → I' → Prog Bytes (fun _ => Out) β)
    (low : L.σ → T × (Bytes → Option Out)) (own : ℕ → ℕ) : Prop :=
  ∃ ans, Hop.Growing (U.comp L) Threshold.Move.isOracle (fun _ => true) (fun A => F (U.run A)) (fun s => (kept (view s.1), low s.2))
    (fun _ d => Chain.Written G.caps d.2.2) ans kinds 1 own 1
/-- The forger around the reduction for forgeries is an algorithm, over each of the two simulators. -/
def ForgerIsAlgorithm : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) n₀ M₀ S₀ M κ, G.Fit → Room D.driver n₀ M₀ S₀ M →
  Solves (unlayer D) id (forgingFalls G false κ) (forgerFalls G false κ) (fun s => ((s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (calls G n₀ M₀) ∧
  Solves (unlayer D) id (forgingLight G false κ) (forgerLight G false κ) (fun s => ((s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (calls G n₀ M₀)
/-- So are the finder and the signer around the reduction for keys and shares. The signer makes 2^18 + 2 more calls. -/
def SolversAreAlgorithms : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) n₀ M₀ S₀ M κ pre, G.Fit → Room D.driver n₀ M₀ S₀ M →
  let U := exposing D; let n := calls G n₀ M₀
  (Solves U id (findingFalls G κ) (fun B => KeyOnly.finder G.caps (seenFrom G true κ B)) (fun s => ((s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) n ∧
    Solves U id (thenSigning (findingFalls G κ) pre) (signerFalls G κ · pre) (fun s => ((s.1.2.2.1.1, s.1.2.2.1.2.1), s.1.2.2.2.set)) (n · + (2 ^ 18 + 2))) ∧
  Solves U id (findingLight G κ) (fun B => KeyOnly.finder G.caps (seenLight G true κ B)) (fun s => ((s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) n ∧
    Solves U id (thenSigning (findingLight G κ) pre) (signerLight G κ · pre) (fun s => ((s.1.2.2.1.1, s.1.2.2.1.2.1), s.1.2.2.2.set)) (n · + (2 ^ 18 + 2))
/-- The term of `UnforgeableQuantum` is the advantage of the named circuit, over each of the two simulators. -/
def ForgerInBound : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) n₀ M₀ S₀ M κ
  (A : Quantum.Attacker _ (Threshold.Move (layered D)) Threshold.Move.Reply (Forgery (types G V))) q d h N, G.Fit → Room D.driver n₀ M₀ S₀ M →
  Sends Threshold.Move.isOracle A.shadow N → A.Caps Threshold.Move.isOracle 1 q d h → let B := (unlayer D).run A.shadow; let n := calls G n₀ M₀ N + 1 * h
  let P (C) := World.rom.nma65 true (forgerFalls G false κ B) = World.rom.nma65 true C
  Circuit ((unlayer D).comp (forgingFalls G false κ)) A q d n (forgerFalls G false κ B) P ∧
  Circuit ((unlayer D).comp (forgingLight G false κ)) A q d n (forgerLight G false κ B) P
/-- The term of `SecretQuantum` is the advantage of the named circuit of the signer, over each of the two simulators, and the chance that signing fails. -/
def SignerInBound : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) n₀ M₀ S₀ M κ pre
  (A : Quantum.Attacker _ (Threshold.Move (layered D)) Threshold.Move.Reply Guess) q d h N, G.Fit → Room D.driver n₀ M₀ S₀ M →
  Sends Threshold.Move.isOracle A.shadow N → A.Caps Threshold.Move.isOracle 1 q d h → let U := exposing D; let B := U.run A.shadow
  let n := calls G n₀ M₀ N + (2 ^ 18 + 2) + 1 * h; let P (C) := resigned G B pre κ = World.rom.nma65 true C + 1 / 2 ^ 171
  Circuit (U.comp (thenSigning (findingFalls G κ) pre)) A q d n (signerFalls G κ B pre) P ∧
  Circuit (U.comp (thenSigning (findingLight G κ) pre)) A q d n (signerLight G κ B pre) P
end MoulinMajority.Adaptive.Sealed
