import MoulinMajority.Sealed.Adaptive.Keys.Quantum.Player
import MoulinMajority.Adaptive.OnBytes.Quantum.Statement
/-! # Key runs under the sealed layer with falls and a real KEM: the claims for queries in superposition

The game is that of `Keys/Layer`, and the adversary now calls all oracles in superposition: q queries in d layers, beside h classical calls and M other moves. A bound has the form
√p ≤ √(x + rest) + root. It is the quantum part of Theorem E of proofs/resets-moulin-majority.md on forgery and secrecy with six rounds, for plays in which all keys stay covered, with the step for the KEM of
`Adaptive/OnBytes/Quantum/Statement`. The form of this step in Theorem 2′ of proofs/adaptive-quantum-kem.md is not proved in Lean.
`Adaptive/OnBytes/Quantum/Statement` lists the changes, which hold here too: the step is taken on both sides, a walk of J steps has 6 J + 9 families of solvers,
places of
ciphertexts that are drawn at the start and not in use have a term, and Spread is a further premise on the KEM that nobody can test. Each solver runs the player of `Player` for one ordered pair of machines, against one key with r
challenges. Void and Figure of that file hold for each kit, and so for these bounds.

*Places.* There are m = r · #P places, made or not. Here the game refuses nothing: P and r are a premise on the adversary. It counts each request to start a key
run at a machine, also one that is refused or that repeats a draw, where Theorem E counts distinct ciphertexts. Approvals are left out, and under copies they
would not give the premise: a copy that is taken after an approval and before the draw resumes at will on fresh draws, so only M bounds r. Each adversary meets
the premise at all pairs and r = M (`Witness`), and all figures below at fewer places rest on the bare premise. At 128 machines and M = 2^59 there are 2^73 places, and the bound below at q = 2^128 and d = 2^32 is void at the estimate for
the lattice problem, and 2^-11.2 by the search alone. It is 1 from d = 2^42.6 on by the search, with the best walk for each depth, from d = 2^47.9 on with all advantages 0 at the sizes below, and void from d = 2^48.9 on at any spread. At d
= 2^32 a bound of 2^-40 needs M ≤ 2^30 by the search.

*Sizes*, computed from all terms with key-only advantages 0, the least cap on runs, ciphertexts spread at 2^-255, secrets at 2^-249, failures at 2^-174.8, and a search on the 32 bytes of a ciphertext for the advantage against the KEM
(4 d q / 2^256 for each place). At 128 machines, 2^23 keys, q = h = 2^128, d = 2^32 and M = 2^59, the most that the caps allow, the bound is 2^-70.2, 2^-47.2, 2^-45.2 and 2^-33.2 at 2^14, 2^37, 2^39 and 2^51 places, and 1
from 2^84.3 on. At d = 2^64 the four figures are 2^-36.7, 2^-13.7, 2^-11.7 and 1. With all advantages 0 the floor at 2^14 places is 2^-74.8, from unused places. The layer adds 2^-98 to the root and 2^-122 under it. For one
committee of 25 the bound is 2^-75.0 at r = 1 and 2^-55.0 at r = 2^20, where Table 4 of proofs/resets-moulin-majority.md has 2^-77.7 and 2^-57.8. The terms for
the KEM keep this gap at q = h = 2^160 and 2^180. Each bound is void once 48 d q m or 12 d h m reaches 2^256, since the term for unused places takes the factor d on classical calls too: at q = d = 2^64 among 128 machines from h = 2^115.4 on at r = M and from 2^151.4 at r = 2^23. Three
terms for collisions are cubic in classical calls too, unlike the term in that file. They are 2^-123 each at these sizes, give 2^-25.4 at q = h = 2^160, and
void the bound from q = h = 2^168.5 on, and from h = 2^169.2 on with no query, where the classical claim still holds. The bound on keys and shares has two of
these terms. At a spread of 2^-175 the bound is void from 2^9 places on. A search among challenges (an estimate) voids a bound on forgery at the latest once keys times depth times quantum calls near 2^225 (2^113 calls at full depth for one key).

*The lattice problem.* The search leaves it out. The quantum core-SVP estimate for ML-KEM-1024 is 229.2 bits (security/margins.md, Table 2), in the model in which ML-DSA-65 has the 164.3 bits that are used below. Read 2^128 queries of 2^21
gates against it, with a gate as one unit, no limit on depth and one advantage for each place. This reading is a convention too, and its figures are by hand. At d = 2^32 it leads the search by 13.8 bits for each place. The bound is then 1
from 2^71 places on, so at r = M from 66 machines on, and 2^-57.1, 2^-34.1, 2^-32.1 and 2^-20.1 at 2^14, 2^37, 2^39 and 2^51 places. At 128 machines and r = M a bound of 2^-40 needs M ≤ 2^17. One committee of 25 has 2^-61.8 at r = 1 and
2^-41.8 at r = 2^20. At the prices below the figures at 2^14 and 2^37 places are 2^-41 and 2^-18 for the PRF, 2^-37 and 2^-14 for streams, and 2^-10 and void with no quantum addresses. At d = 2^64 the search leads. At d = 2^32 it leads the
estimate of 245.5 bits for a quantum sieve in depth times width (about 2 bits above its count of gates), where ML-DSA-65 has 191.8 bits.

*More machines.* No resharing fits in one committee of 128. Two such committees give 2^-68.2 at r = 1 and 2^-9.2 at r = M by the search, and 2^-55.1 and void at 229.2 bits. At all pairs and r = M = 2^59 the bound is 1 from about 6,300
machines on by the search, from 2^14.9 machines on with all advantages 0, and void from 2^15.4 on at any spread. The specification gives a committee one key, so 2^23 keys at 128 parties take 2^30 machines. There r = 1 inside the committees
gives 2^-47.2 at 2^37 places, or 2^-34.1 at 229.2 bits.

*Costs.* Calls are counted, and gates, time and memory are not. The solvers against the KEM draw all places, compare each query with their secrets, keep a private table, and run all honest code, the outer layer and the verdict, whose output
they drop by reading. The oracles of the service are random oracles of their environment, on infinitely many points. A quantum-secure PRF would stand for the private ones, at a term that no bound has. The sizes take a query of the adversary
as one query of the search, at 2^21 gates, but the solver answers it by a whole stream and runs twice. Take 2^37 gates for a query of the PRF and 2^41 for a query on streams, with indexed memory and no growth in depth. Then 2^-70, 2^-47 and
2^-11 at 2^14, 2^37 and 2^73 places become 2^-55, 2^-32 and void for the PRF, and 2^-51, 2^-28 and void for streams (by hand). A query to an oracle of the service also searches the lists of fallen machines, shown draws and shown coins, with
up to 2^59 draws. So the sizes assume indexed tables in memory with quantum addresses. Without it, at 2^9 gates for a test and 2^21 for a query, this search turns 2^-70 into 2^-24 and 2^-47 into 2^-1, and the scan of places costs as in the
file above (by hand). The player calls Decaps at most 2^8 M times on live branches, which reaches the usual cap of 2^64 at M = 2^56. No claim counts all calls of the solvers, so their own count of Decaps follows from the player's by
reading. The key-only advantages are those of programs around the adversary's shadow. Counted in `Keys/Statement` and the claims of `Late/Statement` count their calls, `Keys/Algorithm` names their circuits, and the headers there price their
work by hand. At 128 machines and 2^59 steps it is about 2^124 steps with indexed tables, which leaves 2^-17.1 in sum over 2^23 keys at the estimate of 164.3 bits if these steps are classical (2^-13 by the formula of `Adaptive/Counted`),
and as written about 2^185 at r = 1 and over 2^191 from r = 2^51 on, which voids one key. The answers to about 2^100 queries on streams void this sum, and so do those to 2^128 queries of any kind. So does a keyed function with a key of 256
bits in place of the private oracles, at about 2^-8 for each key. So the sizes above stand at a setting where the whole bound over 2^23 keys says nothing. At 2^30 machines the sum is 2^-12.1 or more over the light simulator, and void over
the full one, which the bounds name.

All limits of `Keys/Layer`, `Keys/Statement` and `Late/Statement` hold here too. Five steps at each member of one committee, or about 2^24 steps that pass the cap on keys, void the claims on all keys with no fall and no approval, and the
approvals of the weakest committee excuse a message under each key. Seeds and hedges are drawn directly, and the first bytes behind them are left out. Honest parties get classical messages alone, and the KEM calls none of the oracles, which
is a heuristic for ML-KEM (`Keys/Statement`). -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Superposed
open Classical Common Common.Threshold Finset Moulin.Proof
open _root_.Adaptive.Tables (Box)
open _root_.Adaptive.Tables.Box (symbols Passes)
open MoulinMajority.Adaptive.OnBytes.Superposed (Walk Spread box pairCells opens)
open Moulin.Proof.Box (X)
variable {G : Setup} {α : Type} {W : Gear G}

/-- An adversary with q queries in superposition in d layers, h classical calls of the oracles and M other moves, with key runs paced as in the classical claims. -/
def Caps (A : Foe W α) (P : Finset (Party G × Party G)) (r q d h M : ℕ) : Prop := A.Caps Threshold.Move.isOracle 1 q d h ∧ Paced A.shadow M P r
/-- The bounds of the walk hold for the solvers around A, where n counts the classical reads of the PRF under secrets of the KEM. -/
def Holds (w : Walk) (k : OnBytes.Kit G) (fin : α → Seats W → X Bool) (A : Foe W α) (q n : ℕ) : Prop :=
  let C := pairCells k; let E := side fin; let B := player fin k A n; let e := Box.State.entry (M := box k)
  (0 < w.s ∧ 0 ≤ w.B ∧ 0 ≤ w.B') ∧ C.Walks symbols E B w.s w.J w.B ∧ C.Walks e E B w.s w.J w.B ∧ C.AtCalls e E B w.B ∧
  (Passes w.s w.J fun y => C.Reads symbols E B q n (Real.tanh y) w.B' ∧ C.Reads e E B q n (Real.tanh y) w.B') ∧ C.Reads e E B q n 1 w.B'
/-- The premises. -/
def Met (w : Walk) (fin : α → Seats W → X Bool) (P : Finset (Party G × Party G)) (r : ℕ) (A : Foe W α) (c s : ℝ) (q d h M : ℕ) : Prop := let n := h + own G M
  Fits W (q + d + h) M ∧ Caps A P r q d h M ∧ Spread W.K c s ∧ Holds w (kit W P r) fin A q n ∧ (8 * d * q + n : ℝ) * (2 / 2 ^ 256) < 1
/-- The chance p is near the bound of the game with falls and late names, where x gives the key-only terms for each key, and the flag adds the term for two messages with one μ.
The further terms are those of the classical claims at quantum gains, and those of the step for the KEM. -/
def Close (w : Walk) (k : OnBytes.Kit G) (c s : ℝ) (q d h M : ℕ) (p : ℝ) (two : Bool) (x : ℕ → ℝ) : Prop :=
  let N := moves M + 2; let v := Gains.quantum q d h; let o := own G M
  Near p (lossFalls G (fun κ => x κ + v.search 1 (o + 4096 * N) (1 / 2 ^ 512)) + if two then v.collide 1 (o + 1024 * N) (1 / 2 ^ 512) else 0)
    (rootTerm v G o M + w.root k c q d (h + o)) (addedTerm v G o M + w.rest k c s q d (h + o))

/-- A forgery costs a key-only forgery of stock ML-DSA-65 with t shown. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (W : Gear G) P r (A : Foe W Claim) w c s q d h M, Met w judged P r A c s q d h M →
  Close w (kit W P r) c s q d h M (chance W forged A.shadow) true fun κ => World.rom.nma65 true (forgerFallsLate G false κ ((unlayer W (forging G)).run A.shadow))
/-- A key, or the share of a party that never fell, costs one such forgery, by the forger that signs with the found key. -/
def SecretQuantum : Prop := ∀ (G : Setup) (W : Gear G) P r (A : Foe W (Guess G)) w c s q d h M pre, Met w sighted P r A c s q d h M →
  Close w (kit W P r) c s q d h M (chance W exposed A.shadow) false (resigned G ((unlayer W (naming G)).run A.shadow) pre)
/-- The player has the adversary's slots and layers, and at most one call of the box or the environment for each query, so the solvers against the KEM have them too.
The count of classical calls, here and in SolverCalls, is the cut in the player's definition, and the two bounds show that the cut loses nothing. -/
def PlayerCounts : Prop := ∀ (G : Setup) (α : Type) (W : Gear G) (fin : α → Seats W → X Bool) k P r A q d h M, G.Fit → Caps A P r q d h M →
  (player fin k A (h + own G M)).Meets Box.strings (Law.Plain (Box.queried fun _ => true) · 1) q d (h + own G M) ∧ Quantum.Tabled (side fin) fun _ => true
/-- The player calls Decaps outside its queries alone (PlayerCounts): at most h + own G M times on each branch, and at most 2^8 M times on each branch that some answers make possible. -/
def SolverCalls : Prop := ∀ (G : Setup) (α : Type) (W : Gear G) (fin : α → Seats W → X Bool) k P r A q d h M, G.Fit → Caps A P r q d h M →
  let B := player fin k A (h + own G M); B.Meets opens (fun _ => True) q d (h + own G M) ∧ ∀ pub, (B.tree pub).Live opens B.start (2 ^ 8 * M)
end MoulinMajority.Adaptive.Sealed.Keys.Superposed
