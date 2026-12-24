import MoulinHelped.Adaptive.OnBytes.Quantum.Player
/-! # Helped Moulin on bytes under corruption during the game, against quantum queries

The game is that of `OnBytes/Statement`, and the adversary now calls H, ExpandA, the hash, G and the PRF in superposition: q queries in d layers, beside h
classical calls and M other moves. A decapsulation key may open later, so the secrets of ML-KEM cannot be replaced first. The step to tables asks that no
query met a secret before it opened, and weak tests show this at a factor of the order of log d (`Adaptive/Tables/Statement/CellsNamed`). The solvers are
named there. They run the player of `Player`, each for one ordered pair of hosts, against one key with r challenges. CHybrid in
`Adaptive/Tables/Statement/Cells` splits such an advantage into r advantages in the standard game.

A bound has the form √p ≤ √(x + rest) + root. It follows Theorem 2′ of proofs/adaptive-quantum-kem.md, and the form of that theorem is not proved here. Let c_D be the
constant of the walk, which Figure proves to be 11.26 at d = 2^32 alone, and let m count the places of ciphertexts, made or not. The changes are these.
- The step is taken on both sides, and the advantages stand in rest too. So their factor is (2 c_D + 1)², or 2^9.1, where that theorem has c_D², or 2^7.
- There are 6 J + 9 families of solvers for a walk of J steps, and two places may stand in one input. The search that does not grow with m costs 2^-87,
  where the terms of that theorem give 2^-91.
- A term for places that are drawn at the start and not in use takes the full factor 4 d, over all places. That theorem has no such term. Equal secrets
  stand under the root.
- Spread is a further premise on ML-KEM, beside IND-CCA2: under each seed of a key, no ciphertext has a chance above c and no secret one above s. It is
  a statistical premise on fixed hash functions at all keys, which nobody can test, and no standard assumption. With these functions taken as random, c
  is about 2^-255 and s about 2^-249 (by hand). No claim proves these figures. At c = 2^-175 the bound below is void from 2^9 places on.

Sizes, computed from the terms at x = 0, q = h = 2^128, d = 2^32 and M = 2^64, with a search on the 32 bytes of a ciphertext for the advantage (4 d q / 2^256
for each place). The bound is 2^-70.2, 2^-47.2, 2^-45.2 and 2^-33.2 at 2^14, 2^37, 2^39 and 2^51 places, and 1 from 2^84.3 on. Table 3 of proofs/adaptive-quantum-kem.md has 2^-48 and 2^-36
for the last two. At d = 2^64 the four figures are 2^-36.7, 2^-13.7, 2^-11.7 and 1. At d = 2^32 and h = 2^128 they reach 1 from q = 2^188.4, 2^175.3, 2^173.3
and 2^161.3, and at q = h the first three from about 2^167.7. At q = 2^128 and d = 2^32 a search among challenges, near d q / 2^225 for each key by estimate, puts x at 2^-65 or more for one key, above 2^-70.2, and at 2^-42 or more if it is read at each of 2^23 keys, above 2^-47.2 and 2^-45.2. It puts x at 1 by d q = 2^225 and 2^202. By the linear rule in gates, lattice attacks on ML-DSA-65 put x near 2^-42 for one key and 2^-19 for 2^23 keys at q = 2^128 (`MoulinMajority/AnyDepth/Terms`).
The search on ciphertexts leaves out the lattice problem of ML-KEM-1024 (security/margins.md, Table 2). Take queries of 2^21 gates and one advantage for each place. At the quantum core-SVP estimate of 229.2 bits, with a gate as
one unit (security/margins.md counts a query as one unit, and the search then leads by 7.2 bits at d = 2^32), this problem leads up to d = 2^45.8, and by 13.8 bits for each place at d = 2^32. The four figures are then 2^-57.1, 2^-34.1, 2^-32.1 and 2^-20.1, and the
bound is 1 from 2^71.1 places on, or, at h = 2^128, from q = 2^184.9, 2^162.1, 2^160.1 and 2^148.1. The chances on scans below lose as much. At the estimate of
245.5 bits for a quantum sieve in depth times width (about 2 bits above its count of gates) the search leads
by 2.5 bits at d = 2^32, and ML-DSA-65 has 191.8 bits (by hand).
With all advantages 0 the floor at 2^14 places is 2^-74.8, from unused places. This term takes the factor d on classical calls too, so each bound is void once 48 d q m or 12 d h m reaches 2^256 (Void). At q = d = 2^64 this is from h = 2^151.4 on at 2^37 places and from 2^137.4 at 2^51, and at h = 2^128 and 2^79 places from q = d = 2^45.4. The calls of honest code count beside h: at M = 2^64 and 2^79 places they alone void it from d = 2^69.4. Each bound is also void from h = 2^169 on, even with
no query, where the classical claim still holds. In the bounds on forgery and secrecy two cubic terms for collisions are 2^-119.4 each at these sizes, and
void the bound from q = h = 2^167.5 on, inside the premise of 2^256. Against the level of
ML-DSA-65, Table 4 of proofs/adaptive-quantum-kem.md, for a step on both sides, lets the reserve of ML-KEM-1024 bear 2^43.4 places at circuit depth 2^40 and 2^20.6 at 2^64. With the term for
unused places these are about 2^42.9 and 2^20.2 (by hand).

These sizes rest on the cap r, which only the game keeps, and which stands for a count of approved key runs. The adversary starts key runs at will, and approvals, which bound r at a real party, are left
out. Where the refusal should not bite (all pairs of 128 hosts and r = 2 M) there are 2^79 places and the bound is 2^-5.2. There 2^-40 needs M ≤ 2^29. At 229.2 bits, with a query as 2^21 units, the bound is void there, and 2^-40 needs M ≤ 2^16.

Calls are counted, and gates, time and memory are not. The solvers against ML-KEM draw all places, compare each query with their secrets, keep a private
table (a quantum-secure PRF would stand for it, at a term that no bound has), and run all honest code and the verdict. By reading, they drop
its output, so it need not be run, and no claim here says so. As written it tests the caps at all subsets of the fallen places, 2^126 sets at 63 hosts in two
committees. A query to another oracle hands
the environment the whole state of the wire, the steps and the safe. It makes up to two calls, and for G it searches the opened calls of the source,
up to 2^64 of them. So the sizes assume indexed tables in memory with quantum addresses. Without it, at 2^9 gates for a test and 2^21 for a query, this
search turns 2^-70 into 2^-19 and voids 2^37 places, and the scan of places alone gives 2^-23 at 2^37 places and is void from 2^48.5 (by hand). The count of
Decaps in SolverCalls is h + 2^40 (M + 2), far above the usual cap of 2^64. The key-only advantages are those of programs around the adversary's shadow, and have
content through `Circuits`, which names their circuits and their work. As written they pass the quantum price of ML-DSA-65 (2^164.3) from about 2^23 moves at
q = 2^128, or about 2^11.3 moves once the number of pairs times r reaches about 2^19, as at r = 2^5 among 128 hosts (by hand). No claim counts all calls of the
solvers, so their own count of Decaps follows from the player's by reading. The sizes above leave out x, which
also holds 2^-168 for the MACs for each party's part in a run.

All limits of `OnBytes/Statement` hold here too, but the first of its list of what is left out. Honest parties get classical messages alone. -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Superposed
open Classical Common Finset Shared.Games Moulin.Proof MoulinMajority.Reduction
open _root_.Adaptive.Tables (Box)
open _root_.Adaptive.Tables.Box (symbols Passes)
open Common (Gains Sends)
open Moulin.Proof.Box (X)
variable {G : Setup} {α : Type}

/-- Under each key, no ciphertext has a chance above c and no secret a chance above s. -/
def Spread (K : Kem) (c s : ℝ) : Prop := ∀ x : Dig, let p := (unif MoulinMajority.Coins).map (K.enc (K.gen x).1)
  (∀ y, Quantum.Textbook.pr p (·.1 = y) ≤ c) ∧ ∀ y, Quantum.Textbook.pr p (·.2 = y) ≤ s
/-- An adversary with q queries in superposition in d layers, h classical calls of the oracles and M other moves, falls among them. -/
def Caps (A : Foe G α) (q d h M : ℕ) : Prop := A.Caps ByteMove.isOra 1 q d h ∧ Sends ByteMove.isOra A.shadow M
/-- The walk of weak tests, of J steps of length s, with bounds on the advantages against ML-KEM. Each family of solvers has one member for each
ordered pair of hosts, against one key with r challenges. B bounds the sum of the advantages in each of the 2 J + 3 families that look for a secret,
and B' in each of the 4 J + 6 families that read which ciphertext a query names. -/
structure Walk where (s : ℝ) (J : ℕ) (B B' : ℝ)
/-- The bounds of the walk hold for the solvers around A, where n counts the classical calls. -/
def Walk.Holds (w : Walk) (k : Kit G) (last : α → Stand G → X Bool) (A : Foe G α) (q n : ℕ) : Prop :=
  let U := upper k last; let C := pairCells k; let E := side U; let P := player k U A n; let e := Box.State.entry (M := box k)
  (0 < w.s ∧ 0 ≤ w.B ∧ 0 ≤ w.B') ∧ C.Walks symbols E P w.s w.J w.B ∧ C.Walks e E P w.s w.J w.B ∧ C.AtCalls e E P w.B ∧
  (Passes w.s w.J fun y => C.Reads symbols E P q n (Real.tanh y) w.B' ∧ C.Reads e E P q n (Real.tanh y) w.B') ∧ C.Reads e E P q n 1 w.B'
/-- The number of places of ciphertexts. -/
def places (k : Kit G) : ℝ := #k.pairs * k.r
/-- Twice the birthday bound on the chance that two uniform secrets among all places are equal. -/
def equalKeys (k : Kit G) : ℝ := places k * (places k - 1) / 2 ^ 256
/-- The weight with which one query meets uniform secrets, summed over all pairs. -/
def Walk.rate (w : Walk) (k : Kit G) (q d n : ℕ) : ℝ := Box.rate q d n (2 / 2 ^ 256) (2 * (2 + w.B') + equalKeys k)
/-- A search for the ciphertext of a place that is not in use. -/
def unused (k : Kit G) (c : ℝ) (q n : ℕ) : ℝ := (√((q + n) * (3 * places k * c)) + √(q * (3 * places k * c))) ^ 2
/-- The part of the step for ML-KEM that adds to the root of a chance. -/
def Walk.root (w : Walk) (k : Kit G) (c : ℝ) (q d n : ℕ) : ℝ :=
  2 * Box.reach w.s w.J d (w.B + equalKeys k) (q * w.rate k q d n) + 2 * √(d * unused k c q n)
/-- The part that adds to the chance: the advantages once more, classical searches, failures, and equal ciphertexts or secrets. -/
def Walk.rest (w : Walk) (k : Kit G) (c s : ℝ) (q d n : ℕ) : ℝ := let m := places k
  w.B + equalKeys k + n * w.rate k q d n + unused k c q n + m * k.K.fail + m * (3 * m + n) * c + m ^ 2 * s
/-- The premises of the step for ML-KEM. -/
def Met (w : Walk) (k : Kit G) (last : α → Stand G → X Bool) (A : Foe G α) (c s : ℝ) (q d h M : ℕ) : Prop :=
  k.Ok ∧ Caps A q d h M ∧ Spread k.K c s ∧ w.Holds k last A q (h + calls M) ∧ (8 * d * q + (h + calls M : ℕ) : ℝ) * (2 / 2 ^ 256) < 1
/-- The chance of a win on bytes is near x. The further terms pay for searches for values of 64 bytes, collisions, guessed tags and spent streams. -/
def Close (w : Walk) (k : Kit G) (last : α → Stand G → X Bool) (A : Foe G α) (c s : ℝ) (q d h M : ℕ) (x : ℝ) : Prop :=
  let v := Gains.quantum q d h; let n := calls M
  Near ((onBytes k last).chance A.shadow) x (w.root k c q d (h + n) + 3 * v.hideX 2 n (n / 2 ^ 512))
    (w.rest k c s q d (h + n) + 3 * v.hideE 2 n (n / 2 ^ 512) + v.collide 2 n (1 / 2 ^ 512) + n / 2 ^ 256 + 3 * n ^ 2 / 2 ^ 512)

/-- Each win on bytes is near the same win over ideal channels. -/
def ChannelsIdeal : Prop := ∀ (G : Setup) (k : Kit G) (α : Type) (last : α → Stand G → X Bool) A w c s q d h M, Outward last →
  Met w k last A c s q d h M → Close w k last A c s q d h M ((gameFalls last).chance (reduced (k := k) A.shadow))
/-- The gains of the reduced adversary, which answers a query by at most two calls. -/
def below (q d h M : ℕ) : Gains := (Gains.quantum q d h).under (2 * ·) (8 * (M + 2))
/-- A forgery on bytes costs a key-only forgery of stock ML-DSA-65 with t shown. -/
def Unforgeable : Prop := ∀ (G : Setup) (k : Kit G) A w c s q d h M, Met w k (stock false false) A c s q d h M → Sized G (moves k M) → q + d + h ≤ 2 ^ 256 →
  let v := below q d h M; let N := moves k M
  Close w k (stock false false) A c s q d h M (lossFalls G (fun κ => World.rom.nma65 true (forgerFalls G false κ (reduced (k := k) A.shadow)) +
    v.search 1 (4096 * (N + 2)) (1 / 2 ^ 512)) + v.collide 1 (1024 * (N + 2)) (1 / 2 ^ 512))
/-- A forgery, a secret for a stored key or the share of a party that never fell costs two key-only forgeries. -/
def Secret : Prop := ∀ (G : Setup) (k : Kit G) A w c s q d h M pre, Met w k (stock true false) A c s q d h M → Sized G (moves k M) → q + d + h ≤ 2 ^ 256 →
  let v := below q d h M; let N := moves k M; let B := reduced (k := k) A.shadow
  Close w k (stock true false) A c s q d h M (lossFalls G (fun κ => World.rom.nma65 true (forgerFalls G true κ B) +
    (World.rom.nma65 true (signerFalls G κ B pre) + 1 / 2 ^ 171) + v.search 1 (4096 * (N + 2)) (1 / 2 ^ 512)) + v.collide 1 (1024 * (N + 2)) (1 / 2 ^ 512))
/-- The player has the adversary's slots and layers, and one call of the box for each query, so the solvers against ML-KEM have them too. The count of
classical calls, here and in SolverCalls, is the cut in the player's definition, and ChannelsIdeal shows that the cut loses nothing. -/
def PlayerCounts : Prop := ∀ (G : Setup) (k : Kit G) (α : Type) (last : α → Stand G → X Bool) A q d h M, k.Ok → Caps A q d h M →
  (player k (upper k last) A (h + calls M)).Meets Box.strings (Law.Plain (Box.queried Sum.isRight) · 1) q d (h + calls M) ∧
    Quantum.Tabled (side (upper k last)) Sum.isRight
/-- The calls of Decaps. -/
def opens {S : Type} {k : Kit G} : (box k).Call S → Bool | .open .. => true | _ => false
/-- The player calls Decaps at most h + 2^40 (M + 2) times outside its queries, which hold no such call by PlayerCounts. The environment answers a query from the state that it is handed, by at most two
calls of the other oracles, with no draw. -/
def SolverCalls : Prop := ∀ (G : Setup) (k : Kit G) (α : Type) (last : α → Stand G → X Bool) A q d h M, k.Ok → Caps A q d h M →
  (player k (upper k last) A (h + calls M)).Meets opens (fun _ => True) q d (h + calls M) ∧
    Law.Pointwise Sum.isRight (fun _ => true) 2 (Side.answer (upper k last))
/-- The game answers a call of an oracle from at most two points of its tables, with no draw and no change of state. -/
def OraclesPassed : Prop := ∀ (G : Setup) (k : Kit G) (α : Type) (last : α → Stand G → X Bool),
  (onBytes k last).Profile ByteMove.isOra (fun _ => false) fun _ => 2
/-- No KEM on 32 bytes of coins is spread below 2^-256, so the bounds say nothing once 12 d (√(q + n) + √q)² m reaches 2^256, whatever the
advantages are. Here n counts the classical calls, so this holds once 48 d q m or 12 d n m reaches 2^256. -/
def Void : Prop := ∀ (G : Setup) (k : Kit G) (w : Walk) c s (q d n : ℕ), 0 < w.s → Spread k.K c s →
  1 / 2 ^ 256 ≤ c ∧ (2 ^ 256 ≤ 12 * d * (√(q + n) + √q) ^ 2 * places k → 1 ≤ w.root k c q d n) ∧
  (2 ^ 256 ≤ 48 * d * q * places k ∨ 2 ^ 256 ≤ 12 * d * n * places k → 1 ≤ w.root k c q d n)
/-- At depth 2^32, seven steps give the factor 2 · 11.26 on the root of the advantages. -/
def Figure : Prop := ∀ B W : ℝ, 0 ≤ W → Box.reach (Real.log (2 ^ 32) / 14) 7 (2 ^ 32) B W ≤ 11.26 * √B + 4 * √(2 ^ 32 * W)
end MoulinHelped.Adaptive.OnBytes.Superposed
