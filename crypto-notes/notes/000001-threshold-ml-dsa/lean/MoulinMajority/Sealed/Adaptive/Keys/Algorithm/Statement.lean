import MoulinMajority.Sealed.Adaptive.Keys.Statement
import MoulinMajority.Sealed.Adaptive.Late.Light
import MoulinMajority.Sealed.Adaptive.Algorithm.Statement
/-! # The solvers for key runs under the sealed layer with falls, as quantum algorithms

A fall is an adaptive corruption, and a standing machine has not fallen. The bounds of `Keys/Statement` and `Keys/Quantum/Statement` name two solvers against ML-DSA: the forger in the bounds on forgery, and the signer in the bounds on keys and shares. The finder of keys is
the signer without its last step. Each of the three is one program that runs the adversary once, over the full simulator with late names and over the light one (`Late/Statement`, `Late/Light`). Its routine, the code
that answers the adversary's calls of oracles, gives a value from its data or makes one call. Around an adversary with q calls in superposition in depth d and h classical calls, the solver is a named circuit with 2 q calls
in depth 2 d, and with h classical calls beside its own, under some one-to-one code of the answers. `ForgerInBound` and `SignerInBound` say that the terms of the quantum bounds are the advantages of these circuits.
The solvers against the KEM are not covered here. `Keys/Statement` and `Keys/Quantum/Statement` price their work by hand.

One private oracle of the reduction is not uniform: it gives streams that yield the wide integers which a fall has shown. The layer `even` draws these streams in a classical step and keeps them, so all its private oracles are uniform,
and `SameProgram` says that nothing else changes. The draw is uniform among the streams that give the shown integers, and rejection is not feasible for it. The proof of `Adaptive/OnBytes/Counted` has an exact sampler
(tables of 2^96.4 steps once, and at most 2^35 steps for a draw), which is not joined.

The header of `Sealed/Adaptive/Algorithm/Statement` holds here too, but for the set-up: on codes of answers, on private oracles at uncountably many points, which no lemma trades for a standard assumption, on answers of up to
670 MB that count as one call, on free code, to which the KEM and the head of the input of the PRF belong here, and on the estimates for ML-DSA-65. This header gives what key runs change. Its figures on work and memory are by hand, for 128
machines and 2^59 steps, the most that the caps allow, with counters and indexed tables.

*Calls.* One fall can cost calls in proportion to all steps before it. The claims bound the sum, since a machine falls once, a name, a draw and a record open once, and a step runs again once. The solver's own calls are about 2^82.3.

*Memory.* The routine reads no seed of a key of the KEM and runs no code of the KEM. Beside the data of the file above it reads the encapsulations between standing machines with their secrets, the numbers of those that falls have shown, the
shown pair keys with their names, the names under which run keys of batches were read, and the streams under shown run keys of key runs and under shown seeds of wide integers. This needs quantum-accessible memory with an index, and
no claim bounds the lists. The first four lists stay below 2^81 bytes. A copy and one reply open a session of a key run, and as written the fall of its machine stores four entries of 670 MB for each standing machine, 2^96.3 bytes after 2^58
such sessions. So the streams of batches still lead, at about 2^101 bytes, and with the inputs, the records and the state of the simulator the memory is about 2^103 bytes. Without such memory a call of the PRF under a secret of the KEM scans
up to 2^66 shown encapsulations, and as written it indexes a list of this length inside the scan.

*Work.* Calls are counted, and work is not. The solver over ideal channels leads. No counted program follows it for the game with late names. At the example prices of `Adaptive/Counted` for the game without them (2^53.9 steps for a move, 2^54.7 for
a run at a party, and 2^61.4 more for a run with 16 replies), the 2^69.9 moves that the proof counts (1,935 for a step, where `Counted` states 2^13) and 2^66 runs cost about 2^124 steps, since at most 2^55 runs get 16 replies.
The formula of `Adaptive/Counted` does not use this. At the least cap on runs it gives 2^127.5 at 2^70 moves and 2^127.9 at the 2^72 moves that `Counted` states, and at a larger cap up to 2^129.7. The reduction runs each step of a party once with no secrets and
once more after the fall of its machine, then with up to 2^10.3 runs of Decaps. Each run forms the key from its seed again, so it takes some 2^7.2 permutations, and all take 2^94.5 steps at 2^18 for a permutation. The reduction
runs up to 33 inner steps again for a record that is shut at this fall, now also in key runs. The signer adds 2^17 passes of the stock signer.

*The code as written* has the three costs that the file above lists: the nested processes of a machine (2^174.6 tests at 2^59 steps), the appends of shown run keys (2^140.2 steps) and the scans for calls on streams (up to 2^199.6 tests at 2^128 calls).
Here the lists of names, of ciphertexts and of names read in key runs are also scanned and appended to at each use, with up to 2^66 entries each. A fourth cost leads. The search among the shown ciphertexts (`Ring.point` in
`Adaptive/OnBytes/Model/Game`) indexes the list of all encapsulations inside its scan, and the reduction runs it at each new name of a pair key and at each call of the PRF. Each figure is the cost of one strategy, so the worst case is no lower.
- Take 2^58 starts (2^65 ciphertexts, r = 2^51) and 63 falls. A search then costs 2^128.6 tests. Now 2^57 copies of a process take a reply to round 1 under one identifier, each with new ciphertexts in the names of the fallen machines. This costs
  2^191.5 tests, within the budget and the caps. With all other steps spent in this way, the cost leads from about r = 2^41 on, and voids one key at 181.0 from about r = 2^45 on (2^194 tests and r = 2^44 with the searches of steps that run again after a fall). With half of the steps as starts it voids one key
  from 2^55.5 steps on at 181.0 and from 2^49.9 at 164.3, and the sum from 2^47.8 and 2^42.2.
- The test of a new name in a key run (`Chest.Hint`) nests three scans, over logged identifiers, logged nonces and sent ciphertexts. Let each machine start one key run (r = 1), let one machine start 2^58 batches on one draw,
  and let 2^57 copies of a key run take new bytes as its ciphertext. This costs about 2^185 tests with no fall, and about 2^234 with a quarter of the steps as starts (by reading). So one key is void at 181.0 at each r.
- A call of the PRF costs up to 2^131 tests, at 2^66 shown ciphertexts. That is 2^259 at 2^128 calls. It voids one key at 181.0 from 2^50 calls on and the sum from 2^27 on, or from 2^52 and 2^29 after the starts and falls above.

*Against the estimates.* Each of the four bounds has one advantage for each key. Table 1 gives the term of the loss if this advantage is the solver's own work over the price, as in the file above and with its limits. The columns at 164.3 take the
solver's own steps as classical.

Table 1. The term for one key and its sum over 2^23 keys, by hand.

| Own steps | One key, at 181.0 | The sum | One key, at 164.3 | The sum |
|-|-|-|-|-|
| 2^124, with indexed tables | 2^-56.8 | 2^-33.8 | 2^-40.1 | 2^-17.1 |
| 2^127.5, by the formula of `Adaptive/Counted` at 2^70 moves | 2^-53.3 | 2^-30.3 | 2^-36.6 | 2^-13.6 |
| 2^127.9, the same at 2^72 moves | 2^-52.9 | 2^-29.9 | 2^-36.2 | 2^-13.2 |
| 2^133, the first row with 9 bits for look-ups | 2^-47.8 | 2^-24.8 | 2^-31.1 | 2^-8.1 |
| about 2^185, as written, at each r | void | void | void | void |
| over 2^191, as written, from r = 2^51 on | void | void | void | void |
| 2^259, as written, with the answers to 2^128 calls of the PRF | void | void | void | void |

The sum is void from 2^157.9 steps at 181.0 and from 2^141.2 at 164.3: from about 2^118 classical calls on streams at 181.0, and from about 2^100 in superposition at 164.3, where 2^128 calls of any kind void it. A call of the PRF under a secret of the KEM is answered by a whole stream of
2^25 bytes, in about 2^36 steps, so 2^122 such calls, or 2^104 in superposition, void the sum too. A keyed function with a key of 256 bits in place of the private oracles costs about 2^-8 for each key at 2^124 steps, which voids the sum. No bound has
this term.

No cap bounds the number of machines. No resharing fits in one committee of 128, and the specification gives a committee one key, so 2^23 keys at 128 parties take 2^30 machines. The figures of the file above for this setting are lower bounds here.
Over the light simulator the work is 2^129 steps, which leaves sums of 2^-28.8 at 181.0 and 2^-12.1 at 164.3. The full simulator, which the four bounds name, draws 2^145 pairs of values. This leaves 2^-12.8 at 181.0 and voids the sum at 164.3. The solver's own calls are about 2^100. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys
open Classical Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Late
open MoulinMajority.Sealed (Circuit)
variable {G : Setup} {α I' β T : Type} {W : Gear G}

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
  σ := (bare W pick).σ × Widened G
  Z := Cell G ⊕ Extra G
  V := Two Cell.Ans Extra.Ans
  ν := laws Cell.law Extra.even
  first i := (fun r => (r.1.1, r.1.2, r.2)) <$> ((bare W pick).first i).serve keeping []
  host x s := (fun r => (r.1.1, r.1.2, r.2)) <$> ((bare W pick).host x s.1).serve keeping s.2
  last a s := Prod.fst <$> ((bare W pick).last a s.1).serve keeping s.2
/-- Both layers. -/
def evenly (W : Gear G) (pick : Pick G α) := (replayer W α).comp (even W pick)
/-- Around each adversary the two forms of the reduction are one program. -/
def SameProgram : Prop := ∀ (G : Setup) (α : Type) (W : Gear G) (pick : Pick G α) A, (evenly W pick).run A = (unlayer W pick).run A

/-! ## The claims -/
/-- The types of the answers of all oracles. -/
def kinds : List Type := Sealed.kinds ++ [Short, Fin 4 → Stream]
/-- The solver's own calls for N steps, falls and reads of the directory: three charges of 4,522 for the first and last steps, and in the sum over the game, for each
step, 2^11 for each machine, 2^19 more, and 4,522 for each of 2^11 acts. One fall alone can cost more. -/
def calls (G : Setup) (N : ℕ) : ℕ := 4522 * 3 + (2 ^ 11 * G.n + 2 ^ 19 + 4522 * 2 ^ 11) * N
/-- What the routine reads of the state of the reduction. The seeds of the keys of the KEM are not among it. -/
def seen {pick : Pick G α} (s : (evenly W pick).σ) := let b := s.2.1.1.1; let c := b.chest
  ((c.vault, c.ring.made, c.ring.shown, c.opened, c.names, c.flows, c.wides), b.pads, b.left, s.2.1.2)
/-- The solver F around the reduction is the run of the reduction over the layer L, and it makes own N calls of its own. Its routine reads the data above and the
matrix, the coins of the seed and the written points of H, which low gives of L. The caps bound the written points. -/
def Solves (W : Gear G) (pick : Pick G α) (L : Common.Layer Unit (Act.Reply (G := G)) Win I' (fun _ : Bytes => Out) β)
    (F : Attacker G Win → I' → Prog Bytes (fun _ => Out) β) (low : L.σ → T × (Bytes → Option Out)) (own : ℕ → ℕ) : Prop :=
  ∃ ans, Hop.Growing ((evenly W pick).comp L) Threshold.Move.isOracle (fun _ => true) (fun A => F ((unlayer W pick).run A)) (fun s => (seen s.1, low s.2))
    (fun _ d => Chain.Written G.caps d.2.2) ans kinds 1 own 1
/-- The forger around the reduction for forgeries is an algorithm, over each of the two simulators. -/
def ForgerIsAlgorithm : Prop := ∀ (G : Setup) (W : Gear G) κ, G.Fit →
  Solves W (forging G) (forgingFallsLate G false κ) (forgerFallsLate G false κ) (fun s => ((s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (calls G) ∧
  Solves W (forging G) (forgingLightLate G false κ) (forgerLightLate G false κ) (fun s => ((s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (calls G)
/-- So are the finder and the signer around the reduction for keys and shares. The signer makes 2^18 + 2 more calls. -/
def SolversAreAlgorithms : Prop := ∀ (G : Setup) (W : Gear G) κ pre, G.Fit → let U := naming G; let n := calls G
  (Solves W U (findingFallsLate G κ) (fun B => KeyOnly.finder G.caps (seenFallsLate G true κ B)) (fun s => ((s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) n ∧
    Solves W U (thenSigning (findingFallsLate G κ) pre) (signerFallsLate G κ · pre) (fun s => ((s.1.2.2.1.1, s.1.2.2.1.2.1), s.1.2.2.2.set)) (n · + (2 ^ 18 + 2))) ∧
  Solves W U (findingLightLate G κ) (fun B => KeyOnly.finder G.caps (seenLightLate G true κ B)) (fun s => ((s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) n ∧
    Solves W U (thenSigning (findingLightLate G κ) pre) (signerLightLate G κ · pre) (fun s => ((s.1.2.2.1.1, s.1.2.2.1.2.1), s.1.2.2.2.set)) (n · + (2 ^ 18 + 2))
/-- The term for key-only forgery in the quantum bound on forgery is the advantage of the named circuit, over each of the two simulators. -/
def ForgerInBound : Prop := ∀ (G : Setup) (W : Gear G) κ (A : Quantum.Attacker _ (Threshold.Move (layered W)) Threshold.Move.Reply Claim) q d h N, G.Fit →
  Sends Threshold.Move.isOracle A.shadow N → A.Caps Threshold.Move.isOracle 1 q d h → let U := evenly W (forging G); let B := (unlayer W (forging G)).run A.shadow
  let n := calls G N + 1 * h; let P (C) := World.rom.nma65 true (forgerFallsLate G false κ B) = World.rom.nma65 true C
  Circuit (U.comp (forgingFallsLate G false κ)) A q d n (forgerFallsLate G false κ B) P ∧
  Circuit (U.comp (forgingLightLate G false κ)) A q d n (forgerLightLate G false κ B) P
/-- The term in the quantum bound on keys and shares is the advantage of the named circuit of the signer, over each of the two simulators, and the chance that signing fails. -/
def SignerInBound : Prop := ∀ (G : Setup) (W : Gear G) κ pre (A : Quantum.Attacker _ (Threshold.Move (layered W)) Threshold.Move.Reply (Guess G)) q d h N, G.Fit →
  Sends Threshold.Move.isOracle A.shadow N → A.Caps Threshold.Move.isOracle 1 q d h → let U := evenly W (naming G); let B := (unlayer W (naming G)).run A.shadow
  let n := calls G N + (2 ^ 18 + 2) + 1 * h; let P (C) := resigned G B pre κ = World.rom.nma65 true C + 1 / 2 ^ 171
  Circuit (U.comp (thenSigning (findingFallsLate G κ) pre)) A q d n (signerFallsLate G κ B pre) P ∧
  Circuit (U.comp (thenSigning (findingLightLate G κ) pre)) A q d n (signerLightLate G κ B pre) P
end MoulinMajority.Adaptive.Sealed.Keys
