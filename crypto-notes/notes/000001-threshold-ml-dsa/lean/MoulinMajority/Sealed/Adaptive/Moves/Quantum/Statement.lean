import MoulinMajority.Sealed.Adaptive.Moves.Quantum.Player
import MoulinMajority.Adaptive.OnBytes.Quantum.Statement
/-! # The sealed game on bytes with key generation, resharing and falls: the claims for queries in superposition

The game is that of `Moves/Game`, and the adversary now calls all oracles in superposition (H, ExpandA, the tie weights, Hash, XOF, PRF and the spare tables): q queries in d layers, beside h classical calls and M other moves.
A bound has the form √p ≤ √(x + rest) + root, where p also counts a ciphertext with two secrets that one machine made for one party. It follows the quantum part
of Theorem E of proofs/resets-moulin-majority.md on forgery and secrecy with six rounds, for plays in which
all keys stay covered. The step for the KEM is that of `Adaptive/OnBytes/Quantum/Statement`, which lists how it differs from Theorem 2′ of
proofs/adaptive-quantum-kem.md, and whose Void and Figure hold for these bounds. Spread is a premise on the KEM that nobody can test. Each solver
against the KEM runs the player of `Player` for one ordered pair of machines, against one key with r challenges. The bounds end in key-only forgery with t shown. Forms from the stock signer's own security or from lattice problems are absent.

*What bytes change* against `Sealed/Adaptive/Keys/Quantum/Statement`. The relay adds a private call to each query, so the terms of the layer count each call twice. The step for the KEM keeps q and d, since the player answers each query by one call.
There is no named set of pairs, so n machines have m = r n (n - 1) places for ciphertexts, made or not. Further terms pay for a ciphertext that a machine makes twice, for equal keys and equal hashes of committees, and for spent streams.

*The pace r* counts each request to start a key run at a machine, also one that is refused or that repeats a draw. It is a premise on the adversary that the game does not enforce, and that approvals do not give where processes can be copied.
Each adversary meets it at r = M (`Witness`). Only the figures at r = M are free of it. One key with one move needs r = 2. At r = 1 no key moves, but for tags that the network guesses or gets through the KEM (by reading).

*Sizes.* The figures are by hand: a script evaluates all terms with key-only advantages 0, the least cap on runs, ciphertexts and keys equal or spread at 2^-255, secrets at 2^-249 and failures at 2^-174.8. The setting has 256 machines in two
committees of 128, 2^23 keys, q = h = 2^128 and M + n = 2^59, the most that the caps allow. `Witness` proves bounds on the terms at 2^17, 2^39 and 2^75 places and leaves the advantages open, so no claim gives a cell of the tables.
The advantage against the KEM has two readings for each place, and both are conventions. Table 1 reads the gates of all queries against the quantum core-SVP estimate of 229.2 bits for ML-KEM-1024 (security/margins.md, Table 2), with a gate
as one unit and no limit on depth, or takes the search where it leads. ML-DSA-65 has 164.3 bits in this model, and is read so below. Table 2 takes a search on the 32 bytes of a ciphertext alone (4 d q / 2^256 for each place), and leaves
out the lattice problem. The first two rows count a query as one trial of 2^21 gates. The last three rows read it at the price of the solver's answer instead (the first two at the prices that `Moves/Algorithm` names),
with no growth in depth. If the answer adds depth, 2^16 trials in sequence for the PRF and 2^18 for streams, the search leads in both tables. Rows 3 and 4 are then 2^-36.9 and 2^-29.7 at r = 1, and 2^-13.9 and 2^-6.7 at r = 2^23.
A scan in sequence is void.

Table 1. The bound at 229.2 bits, by hand.

| Reading | r = 1 | 2 | 2^21 | 2^23 | 2^35 | r = M |
|-|-|-|-|-|-|-|
| d = 2^32 | 2^-55.1 | 2^-54.1 | 2^-34.1 | 2^-32.1 | 2^-20.1 | void |
| d = 2^64, where the search leads | 2^-34.7 | 2^-33.7 | 2^-13.7 | 2^-11.7 | void | void |
| d = 2^32, queries of the PRF at 2^37 gates | 2^-39.1 | 2^-38.1 | 2^-18.1 | 2^-16.1 | 2^-4.1 | void |
| d = 2^32, queries for the streams of a pair at 2^42.2 gates | 2^-33.9 | 2^-32.9 | 2^-12.9 | 2^-10.9 | void | void |
| d = 2^32, a scan of 2^59 shown draws at 2^9 gates each | 2^-8.1 | 2^-7.1 | void | void | void | void |

Table 2. The bound by the search alone, by hand.

| Reading | r = 1 | 2 | 2^21 | 2^23 | 2^35 | r = M |
|-|-|-|-|-|-|-|
| d = 2^32 | 2^-68.2 | 2^-67.2 | 2^-47.2 | 2^-45.2 | 2^-33.2 | 2^-9.2 |
| d = 2^64 | 2^-34.7 | 2^-33.7 | 2^-13.7 | 2^-11.7 | void | void |
| d = 2^32, queries of the PRF at 2^37 gates | 2^-52.9 | 2^-51.9 | 2^-31.9 | 2^-29.9 | 2^-17.9 | void |
| d = 2^32, queries for the streams of a pair at 2^42.2 gates | 2^-47.7 | 2^-46.7 | 2^-26.7 | 2^-24.7 | 2^-12.7 | void |
| d = 2^32, a scan of 2^59 shown draws at 2^9 gates each | 2^-21.9 | 2^-20.9 | 2^-0.9 | void | void | void |

So at 229.2 bits no figure that is free of the premise on r says anything in this setting. The lattice problem leads the search up to d = 2^45.8, and by 13.8 bits for each place at d = 2^32. The answers to the classical calls add up to
0.6 bits to Table 1. At the estimate of 245.5 bits for a quantum sieve in depth times width (about 2 bits above its count of gates) the search leads at d =
2^32, but ML-DSA-65 then has 191.8 bits and not 164.3.

The bound grows with m. Take Table 1 and d = 2^32 first. Among 2^15 machines the first row is 2^-41.1, 2^-40.1, 2^-20.1, 2^-18.1, 2^-6.1 and void, and the fourth is 2^-19.9 and 2^-18.9 and then void. The first row is void from 2^71
places on, that is from r = 2^55 among 256 machines and from 67 machines at r = M. At r = M among 256 machines 2^-40 needs M ≤ 2^15. With one key for each committee, as in the specification, 2^23 keys of 128 take 2^30 machines, where the
bound is 2^-11.1 at r = 1 and void from r = 2^11. Two committees of 25 have 2^-59.8 at r = 1 and 2^-39.8 at r = 2^20.
Now take Table 2. Among 2^15 machines the first row is 2^-54.2, 2^-53.2, 2^-33.2, 2^-31.2, 2^-19.2 and void, the second is 2^-20.7 and 2^-19.7 and then void, and the fourth is 2^-33.7, 2^-32.7, 2^-12.7, 2^-10.7, void and void.
Among 256 machines at r = M it is void from d = 2^40.8 on by the search and from d = 2^45.9 on at any advantages (2^46.9 at any spread), and 2^-40 needs M ≤ 2^28. At d = 2^32 it is void from 2^84.3 places on, that is from about 6,400 machines at r = M, and from
2^14.9 machines at any advantages (2^15.4 at any spread). Among 2^30 machines it is 2^-24.2 at r = 1 and void from r = 2^24.3. Two committees of 25 have 2^-73.0 at r = 1 and 2^-53.0 at r = 2^20.
With all advantages 0 the floor at r = 1 is 2^-72.9, from unused places. The layer adds 2^-97.5 to the root and 2^-117.8 under it. The term for unused places takes the factor d on classical calls too, so each bound is void once 48 d q m or 12 d h m reaches 2^256. Among 256 machines this is from q = d = 2^49.4 on at h = 2^128 and r = M, and at q = d = 2^64 from h = 2^113.4 on at r = M and from 2^149.4 at r = 2^23. The calls of the relay and the code count beside h: among 2^30 machines at r = M they alone void it from d = 2^30.4. At a spread of 2^-175 each bound is void from 23 machines on at r = 1. Four terms for collisions are cubic in classical calls too. They are
2^-119.4 each at these sizes (2^-118.0 in full depth), give 2^-21.3 at q = h = 2^160, and void the bound from q = h = 2^167.1 on, and from h = 2^168 on with no query, where the classical claim still holds. The bound on keys and shares has three of these terms. A search among challenges (an estimate) voids a bound on forgery at the latest once keys times depth times quantum calls near 2^225 (2^113 calls at full depth for one key).

*Costs.* Calls are counted, and gates, time and memory are not. The solvers against the KEM draw all places, compare each query with their secrets, keep a private table, and run the relay, the outer layer, all honest code and the verdict,
whose output they drop (by reading). A query to an oracle other than the PRF at the label of pair keys hands the environment the whole state of this code. By reading, the answer depends on the public keys, the hashes of the committees and
the lists of fallen machines, their hedges and spare keys, shown draws and shown coins. The point that an input names and the direction of a pair are found by choices with no code. The environment holds random oracles on infinitely many
points. A quantum-secure PRF would stand for the private ones, at a term that no bound has. So the first four rows of both tables assume indexed tables in memory with quantum addresses, and without it the scan of places costs as in the file
on the step for the KEM. The player calls Decaps at most 2^8 (M + n) times on live branches, which reaches the usual cap of 2^64 at M + n = 2^56. No claim counts all calls of the solvers, so their own count of Decaps follows from the
player's by reading. The key-only advantages are those of programs around the adversary's shadow. `Moves/Algorithm` names their circuits, with four calls for each query, and prices their work by hand. With indexed tables their own work
leaves 2^-17.0 in sum over 2^23 keys at the estimate of 164.3 bits, if these steps are classical, beside the answers to queries. About 2^99 queries on streams void this sum, and so do 2^128 queries of any kind. A keyed function with a key
of 256 bits in place of the private oracles voids it too, at about 2^-7.8 for each key. So at q = 2^128 the whole bound over 2^23 keys says nothing on this reading. As written the solvers void one key.

All limits of `Moves/Game`, `Moves/Statement` and `Late/Statement` hold here too. One budget ranges over all keys. So four steps at each member of any one committee, with no fall and no approval, void the claims on all keys (`Spoilt` and `Lasts` in `Moves/Witness`). So do one start of a new party on a public part that nobody stored, and 2^24 steps that pass the cap on keys.
An old committee stays under its bound after a move, and a key is no safer than the weakest committee of the set-up. Seeds and hedges are drawn directly, and the first bytes behind them are left out (`Moves/Game`). Honest parties get classical messages alone, and the KEM calls none of the oracles. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Superposed
open Classical Common Common.Threshold Finset Moulin.Proof
open _root_.Adaptive.Tables (Box)
open _root_.Adaptive.Tables.Box (symbols Passes)
open MoulinMajority.Adaptive.OnBytes.Superposed (Walk Spread box pairCells opens)
open Moulin.Proof.Box (X)
variable {G : Setup} {α : Type} {T : Site} {K : MoulinMajority.Kem}

/-- An adversary with q queries in superposition in d layers, h classical calls of the oracles and M other moves. Each machine starts at most r key runs. -/
def Caps (A : Foe T K G α) (r q d h M : ℕ) : Prop := A.Caps Threshold.Move.isOracle 1 q d h ∧ Paced A.shadow M r
/-- A bound on the classical reads of the PRF under secrets of the KEM: the calls of the adversary, of the relay and of the code below it. -/
def reads (G : Setup) (h M : ℕ) : ℕ := h + (4 * M + G.n + own G (M + G.n))
/-- The bounds of the walk hold for the solvers around A, where n counts these reads. -/
def Holds (w : Walk) (k : Adaptive.OnBytes.Kit G) (fin : α → Seats (gear K G) → X Bool) (A : Foe T K G α) (q n : ℕ) : Prop :=
  let U := above T fin; let C := pairCells k; let E := side U; let B := player U k A n; let e := Box.State.entry (M := box k)
  (0 < w.s ∧ 0 ≤ w.B ∧ 0 ≤ w.B') ∧ C.Walks symbols E B w.s w.J w.B ∧ C.Walks e E B w.s w.J w.B ∧ C.AtCalls e E B w.B ∧
  (Passes w.s w.J fun y => C.Reads symbols E B q n (Real.tanh y) w.B' ∧ C.Reads e E B q n (Real.tanh y) w.B') ∧ C.Reads e E B q n 1 w.B'
/-- The premises. -/
def Met (w : Walk) (fin : α → Seats (gear K G) → X Bool) (r : ℕ) (A : Foe T K G α) (c s : ℝ) (q d h M : ℕ) : Prop := let n := reads G h M
  T.Even K ∧ Fits (gear K G) (2 * (q + d + h) + 4 * M + G.n) (M + G.n) ∧ Caps A r q d h M ∧ Spread K c s ∧ Holds w (kit (gear K G) (pairs G) r) fin A q n ∧
    (8 * d * q + n : ℝ) * (2 / 2 ^ 256) < 1
/-- The chance p is near the bound of the game with falls and late names, where x gives the key-only terms for each key, and the flag adds the term for two messages with one μ.
The further terms are those of the classical claims at the quantum gains behind the relay, those of the step for the KEM, one for a ciphertext that a machine makes twice, and those of the step to bytes. -/
def Close (w : Walk) (K : MoulinMajority.Kem) (G : Setup) (r : ℕ) (c s : ℝ) (q d h M : ℕ) (p : ℝ) (two : Bool) (x : ℕ → ℝ) : Prop :=
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum q d h).under (· + 1) (4 * M + G.n); let o := own G m; let k := kit (gear K G) (pairs G) r; let n := reads G h M
  Near p (lossFalls G (fun κ => x κ + v.search 1 (o + 4096 * N) (1 / 2 ^ 512)) + if two then v.collide 1 (o + 1024 * N) (1 / 2 ^ 512) else 0)
    (rootTerm v G o m + w.root k c q d n) (addedTerm v G o m + w.rest k c s q d n + #(pairs G) * r ^ 2 * K.clash + byteTerm K G)

/-- A forgery costs a key-only forgery of stock ML-DSA-65 with t shown. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) r (A : Foe T K G Claim) w c s q d h M, Met w judged r A c s q d h M →
  Close w K G r c s q d h M (reach T K forged A.shadow) true fun κ =>
    World.rom.nma65 true (forgerFallsLate G false κ ((unlayer (gear K G) (forging G)).run ((relay T K G _).run A.shadow)))
/-- A key, or the share of a party that never fell, costs one such forgery, by the forger that signs with the found key. -/
def SecretQuantum : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) r (A : Foe T K G (Guess G)) w c s q d h M pre, Met w sighted r A c s q d h M →
  Close w K G r c s q d h M (reach T K exposed A.shadow) false (resigned G ((unlayer (gear K G) (naming G)).run ((relay T K G _).run A.shadow)) pre)
/-- The player has the adversary's slots and layers, and one call of the box or the environment for each query, so the solvers against the KEM have them too.
The count of classical calls, here and in SolverCalls, is the cut in the player's definition, and the two bounds show that the cut loses nothing. -/
def PlayerCounts : Prop := ∀ (G : Setup) (α : Type) (T : Site) (K : MoulinMajority.Kem) (fin : α → Seats (gear K G) → X Bool) k r (A : Foe T K G α) q d h M, G.Fit → Caps A r q d h M →
  (player (above T fin) k A (reads G h M)).Meets Box.strings (Law.Plain (Box.queried fun _ => true) · 1) q d (reads G h M) ∧ Quantum.Tabled (side (above T fin)) fun _ => true
/-- The player calls Decaps outside its queries alone (PlayerCounts): at most reads G h M times on each branch, and at most 2^8 (M + n) times on each branch that some answers make possible.
The environment answers each call by at most two calls of the private oracles, with no draw. -/
def SolverCalls : Prop := ∀ (G : Setup) (α : Type) (T : Site) (K : MoulinMajority.Kem) (fin : α → Seats (gear K G) → X Bool) k r (A : Foe T K G α) q d h M, G.Fit → Caps A r q d h M →
  let B := player (above T fin) k A (reads G h M)
  B.Meets opens (fun _ => True) q d (reads G h M) ∧ (∀ pub, (B.tree pub).Live opens B.start (2 ^ 8 * (M + G.n))) ∧
    Law.Pointwise (fun _ => true) (fun _ => true) 2 (Side.answer (above T fin))
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Superposed
