import MoulinMajority.Adaptive.OnBytes.Counted.Kem
import MoulinMajority.Adaptive.OnBytes.Counted.Numbers
/-! # The numbers of the counted solver against ML-KEM

The proofs give the numbers as upper bounds, most of them rounded up. Rows evaluates the formulas in the setting and at the example prices of
MoulinMajority/Adaptive/OnBytes/Counted/Numbers and adds no premise: B = 2^33 bits, σ = γ = 2^24, g = 2^18, up to 2^32 parties and up to 2^16 places at a host. A figure
that no row holds has a mark. T is a bound on the own steps and tolls of the solver for one pair of hosts, and it leaves out η and ζ. Each program has under
2^37 bits, which count as advice against ML-KEM.

Table 1. Own steps.

| Moves | T with no logged query | T with 2^128 logged queries of at most 2^15 bits | Uses of η | Uses of ζ |
|-|-|-|-|-|
| 2^64 | 2^122.8 | 2^152.4 | 2^103.6 | 2^77.1 |
| 2^72 | 2^130.8 | 2^152.4 | 2^111.6 | 2^85.1 |

A move costs at most 2^58.8 steps and 2^36.1 more for each place of a host, a party 2^56.3, and the fixed part 2^56.3. At η = 2^16 the first column grows to
2^123.0 and 2^131.0. The uses of ζ are a loose cap, since each call that may reach the game pays for it. They pass the 2^64 chosen ciphertexts of the usual
model. The bound on the bits of a reply to a fall is 2^78.4 times the number of moves, far above T, so the rows rest on the stop of the adversary by hand.

A logged query costs at most 2^24.4 steps if no logged query has more than 2^15 bits, and 77 permutations are the main part. All are priced at the length of the
longest, so one of 2^21 bits raises the price of each to 2^30, and one of 2^33 bits to 2^42. Such a query may lie on any path and costs the adversary little. At 2^128 logged queries it
voids the term, from the last row of Table 2 to the first, from 2^51, 2^59, 2^99 and 2^124 bits on in the fourth column, and from 2^29, 2^37, 2^77 and 2^102 bits on in the last (computed). The other queries have their prices apart: at most 2^26.3 steps for
ExpandA, and 2^24.7 for H, the hash, G or the PRF with at most 2^15 bits. So 2^128 queries of these kinds and lengths cost at most 2^154.3 steps together with
the moves. B does not bound queries, and honest inputs of the hash have up to 2^26.4 bits in a plain batch (computed).

MoulinMajority/Adaptive/OnBytes/Statement reads the advantage for each ciphertext that the game allows as the search on its 32 bytes, at one trial for each call. The
third column of Table 2 gives the term on this reading (by hand). The fourth column reads the work of 2^154.3 steps as trials of one permutation each, at
g = 2^18, which prices a ciphertext at 2^274 steps and leaves out the lattice problem. Each halving of the price of a trial costs one bit. The last column reads the same work against the core-SVP estimate
of 252.6 bits for ML-KEM-1024 (security/margins.md, Table 2), with a step as one unit as in Numbers and one advantage for each ciphertext (computed). It leads by 21 bits. In gates, at 2^155.7 against
262.3 bits, each cell of the fourth column loses 13 bits (by hand). Both readings are conventions. They leave out the adversary's run, η, ζ, the step to one challenge, the 9 bits for look-ups and the advice, which is
picked after the fixed hashes of the KEM. The proved step from the game multiplies calls of the PRF by 2^14. So 2^128 such calls at the label of pair keys give 2^-68.6 and 2^-47.2 in the second row, and 2^-20.6 and
void in the last row (computed). No row evaluates a whole bound.

Table 2. The term for ML-KEM at 2^128 queries.

| Pairs of hosts and the cap r | Ciphertexts | By calls alone | At the counted work, by the search | The same at 252.6 bits |
|-|-|-|-|-|
| 2^14 pairs, r = 1 | 2^14 | 2^-110.7 | 2^-105.6 | 2^-84.3 |
| 2^16 pairs, r = 2^23 | 2^39 | 2^-88 | 2^-80.7 | 2^-59.3 |
| 2^14 pairs, r = 2 M at 2^64 moves | 2^79 | 2^-48 | 2^-40.7 | 2^-19.3 |
| 2^14 pairs, r = 2 M at 2^72 moves | 2^87 | 2^-40 | 2^-32.7 | 2^-11.3 |
-/
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Counted.Kem.Numbers
open MoulinMajority.Counted (Forgery.steps)
open MoulinMajority.Adaptive.OnBytes.Counted.Numbers (Priced)

/-- The entries are those of MoulinMajority/Adaptive/OnBytes/Counted/Numbers. 34, 35: calls of the game for each move and for each party. -/
def place : ℕ → ℕ
  | 0 => 49 * 2 ^ 29 | 1 => 5 * 2 ^ 76 | 2 => 5 * 2 ^ 37 | 3 => 2 ^ 18 | 7 => 2 ^ 38
  | 8 | 16 => 45 * 2 ^ 47 | 9 | 17 => 59 * 2 ^ 16 | 10 | 18 => 41 * 2 ^ 30 | 11 | 19 => 33 * 2 ^ 9 | 12 | 20 => 11 * 2 ^ 34
  | 24 => 45 * 2 ^ 48 | 25 => 59 * 2 ^ 18 | 26 => 55 * 2 ^ 31 | 27 => 37 * 2 ^ 12 | 28 => 45 * 2 ^ 34
  | 34 => 8196 | 35 => 4 | 40 => 35 * 2 ^ 18 | 41 => 8 | 44 => 49 * 2 ^ 13 | _ => 0
/-- The numbers for a query of H, ExpandA, the hash, G or the PRF, and for a logged query: steps, steps for each bit, and permutations beside twice the
full blocks of 1,088 bits of the query. -/
def calls : List (List ℕ) := [[12544, 3, 3], [192864, 0, 300], [4964, 3, 2], [1124564, 34, 28], [84414, 3, 17], [205400, 21, 17]]
def c (j : ℕ) : ℕ := if j < 48 then place j else (calls.getD ((j - 48) / 16) []).getD ((j - 48) % 16) 0

/-- The term for ML-KEM at 2^p pairs and 2^r challenges for a pair, on the reading of the fourth column of Table 2. The work of 77 · 2^148 steps buys one trial for each 2^18
steps, and the guess is read at 2^128 queries and 2^72 moves. -/
noncomputable def reading (p r : ℕ) : ℝ := 2 ^ p * (2 ^ r * (77 * 2 ^ 148 / 2 ^ 18) + 4 * (2 * 2 ^ 128 + 2 ^ 40 * (2 ^ 72 + 2))) / 2 ^ 256
/-- The entries of Table 1, the parts of T, the prices of queries, the sums with 2^128 queries, T at η = 2^16, the bound on replies for each move, the bits
of text, the price of long logged queries, and the fourth column of Table 2. -/
def Rows : Prop :=
  (∀ G (k : Kit G) x y η, Priced x y → G.n ≤ 2 ^ 32 → width k ≤ 2 ^ 16 → ∀ m ∈ [64, 72], x.M ≤ 2 ^ m → ∀ n, ∀ ℓ ≤ 2 ^ 15,
    spent k x y η c n ℓ ≤ 111 * 2 ^ (m + 52) + n * (81 * 2 ^ 18) + 47 * 2 ^ (m + 34) * η + 8197 * 2 ^ m * y.ζ) ∧
  (∀ x y, Priced x y → bill x y 0 c 8 ≤ 39 * 2 ^ 51 ∧ bill x y 0 c 16 ≤ 39 * 2 ^ 51 ∧ bill x y 0 c 24 ≤ 109 * 2 ^ 52 ∧ bill x y 0 c 40 ≤ 17 * 2 ^ 32) ∧
  (∀ y : MoulinMajority.Counted.Prices, y.g ≤ 2 ^ 18 → (∀ ℓ < 1088, Forgery.steps y c 1 ℓ ≤ 19 * 2 ^ 22) ∧
    (∀ j ∈ [0, 2, 3, 4], ∀ ℓ ≤ 2 ^ 15, Forgery.steps y c j ℓ ≤ 25 * 2 ^ 20) ∧ ∀ ℓ ≤ 2 ^ 15, Forgery.steps y c 5 ℓ ≤ 81 * 2 ^ 18) ∧
  (111 * 2 ^ 124 + 2 ^ 128 * (81 * 2 ^ 18) ≤ 41 * 2 ^ 147 ∧ 111 * 2 ^ 124 + 2 ^ 128 * (19 * 2 ^ 22) ≤ 77 * 2 ^ 148 ∧
    111 * 2 ^ 52 + 47 * 2 ^ 34 * 2 ^ 16 ≤ 123 * 2 ^ 52 ∧ c 1 + c 2 * 2 ^ 33 ≤ 41 * 2 ^ 73 ∧ c 32 = 0 ∧ c 33 = 0 ∧ 5 * c 0 < 2 ^ 37 ∧
    ∀ a ∈ [(21, 30), (33, 42)], let q := Forgery.steps ⟨0, 0, 0, 2 ^ 18, 0⟩ c 5 (2 ^ a.1); 31 * 2 ^ a.2 < 32 * q ∧ q ≤ 2 ^ a.2) ∧
  reading 14 0 ≤ 1.24 / 2 ^ 106 ∧ reading 16 23 ≤ 1.21 / 2 ^ 81 ∧ reading 14 65 ≤ 1.21 / 2 ^ 41 ∧ reading 14 73 ≤ 1.21 / 2 ^ 33
/-- The counted claim at these numbers, and the rows. -/
def Claims : Prop := Kem.Claims c ∧ Rows
end MoulinMajority.Adaptive.OnBytes.Counted.Kem.Numbers
