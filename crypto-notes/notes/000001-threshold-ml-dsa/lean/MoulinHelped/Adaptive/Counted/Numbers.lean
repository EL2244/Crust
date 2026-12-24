import MoulinHelped.Adaptive.Counted.Statement
/-! # Helped Moulin: the numbers of the counted reductions under corruption during the game

The proofs give the numbers as upper bounds, most of them rounded up. Rows evaluates the formulas at example prices and adds no premise. In
this file T is a bound on own steps and tolls.

The tables read T against two prices of ML-DSA-65. These are the core-SVP estimates of its MLWE instance in security/margins.md (Table 2):
181.0 bits with a classical sieve and 164.3 bits with a quantum sieve. Their unit is an operation of a sieve, which is no step of the
machine. The tables keep one convention. A step counts as one such unit, a unit of a circuit counts as one step, and a Keccak permutation
costs g = 2^18 steps wherever it runs, in T and in the answers to queries. (security/margins.md counts a call of a hash as one unit, and the
tables here do not.) proofs/counted-reductions.md turns steps into gates only at g = 2^13, at 72 gates a step. The two rows then take about
2^140.0 and 2^153.6 gates (computed), against an estimate of 203.8 bits in classical gates. These figures are a convention that is low at
the memory of these programs. An address there has over 100 bits and a new pair writes two, so 72 gates do not cover a step, before any
price for access.

Table 1. Own steps at B = 2^24 bits and the example prices σ = 2^20, γ = 2^24 and g = 2^18.

| Caps | T | Under 181.0 | Under 164.3 | Error of the checks and MACs |
|-|-|-|-|-|
| 2^80 moves, 2^71 runs at parties (2^64 batches of 128) | 2^134.0 | 47.0 bits | 30.3 bits | 2^-97 |
| 2^90 moves, 2^90 runs at parties | 2^147.5 | 33.5 bits | 16.8 bits | 2^-78 |

The last column is fallError, whose leading term is the cap on runs at parties over 2^168. It reaches 1 at a cap of 2^168, which the
premises allow. A move costs at most 2^53.6 steps, a run at a party with a reply 2^56.9, a run with 16 replies 2^60.7 more, and the fixed
part 2^79. The moves lead in the first row, and the runs with 16 replies in the second. The forger against the stock signer also pays 2^56
κ + 2^38 ζ, which no row bounds. Two parts are read from the proof at the example prices and are in no row. Each move pays about 2^52.9 steps
for the patches of one round of four at up to 63 falls and for what these falls show of it, and about 2^50.3 more for the one fall at which
the round may close. Each run with a reply pays about 2^56.8 for the draws of a whole session, most of them made ahead for the rounds of
four of 128 signers. The price σ = 2^20 needs a setup whose text inverts the map of committees. At σ = 2^35, which is 32 steps for each of
2^30 parties, the first row grows to at most 2^138.6 (computed).

The plateau is the term of the loss for one key if each solver with work T has the advantage T / 2^price. The two bounds on forgery alone
and the bound from the stock signer have one advantage for each key. The two bounds on keys and shares and the bound from lattices add two,
and Table 2 reads both at the same price. The plateau leaves out the adversary's run, the answers to queries (Table 3), twice the upkeep,
the 2^56 κ + 2^38 ζ above and the other terms of the bounds. The last two columns add the 9 bits by which the second limit in the header of
MoulinHelped/Counted/Forgery can raise T. A sum of 1 or more is void. For one advantage the sum over 2^23 keys is void from the work 2^157.9
at 181.0 and from 2^141.2 at 164.3, and for two from half this work.

The two bounds against calls in superposition are read at 164.3 alone, since their solvers are quantum, and under a finer premise. They end
at key-only forgery, whose price also holds a search among the 2^225.3 challenges (security/margins.md). With no cap on depth a quantum
solver ends this search in about 2^112.7 calls. This is 2^130.7 steps at one permutation a call, and 2^133.5 at the seven of H on μ and w₁,
which is about T of the first row. So the advantage T / 2^164.3 is false for a solver that may spend T in superposition. The columns at
164.3 assume that the own steps, with their at most T / g (2^116.0 in the first row) calls of H, are classical (Cost.Superposed.Row). The
search then gains only from the adversary's queries and their depth, and the plateau leaves this term out. Key-only forgery ends at MLWE and
at SelfTargetMSIS (169.1 bits with a quantum sieve), by a step that no claim here makes against quantum calls. So the rows with two
advantages cover the bound on forgery, and the bound on keys and shares within 0.1 bit (computed).

Table 2. The plateau for one key and its sum over 2^23 keys.

| Moves | Advantages | At 181.0 | At 164.3 | The sum with 9 more bits on T, at 181.0 | The same at 164.3 |
|-|-|-|-|-|-|
| 2^80 | one | 2^-46.8 and 2^-23.8 | 2^-30.2 and 2^-7.2 | 2^-14.8 | void |
| 2^80 | two | 2^-45.8 and 2^-22.8 | 2^-29.2 and 2^-6.2 | 2^-13.8 | void |
| 2^90 | one | 2^-33.3 and 2^-10.3 | 2^-16.7 and void | 2^-1.3 | void |
| 2^90 | two | 2^-32.3 and 2^-9.3 | 2^-15.7 and void | 2^-0.3 | void |

The void at 164.3 begins before 2^90 moves. The sum passes 1 from 2^88 moves on at each cap on runs, and from 2^84 on where the cap reaches
the moves. With two advantages it does so from half as many moves. At 2^80 moves and such a cap T is at most 2^137.5 (computed). The first
row is void at 164.3 once σ or γ reaches 2^38, or 2^37 with two advantages (computed).

Each advantage gains 4 ε T for the sampler. Two such terms add at most 2^-133 for each key, after the factor 1.07 and the power 511/512, if
ε is at most 2^-271 in the first row and 2^-284 in the second. No result of a program depends on the prices (Unpriced in Witness/Outside),
so T in this term may be read at κ = ζ = 0, and these values of ε serve at each γ. proofs/counted-reductions.md shows a sampler with such an ε at γ = 2^24, on paper. At
γ = 2^31 the rows grow to about 2^135.2 and 2^147.8 (computed). The two cells near 1 rest on γ. The cell at 2^-1.3 is void from γ = 2^34 on,
and the cell at 2^-0.3 from γ = 2^32 on.

The plain form of Adaptive/Statement, at 2^154.6 steps, leaves 2^-3.2 for 2^23 keys at 181.0, or 2^-2.2 with two advantages (computed).
At 164.3 it is void from 2^10 keys on, or from 2^9 with two advantages. `Voids` reads a work of 2^154 steps, which is void from 2^11 and from 2^10 keys on.

A program that answers a query in steps pays for the whole answer, whatever the adversary reads. It pays 300 permutations for ExpandA, 11
for a row of tie, and twice the blocks of the query for H. So a query of ExpandA of which one block is read becomes about 300 times dearer.
This is the only count for the forger against the stock signer. For the other programs the circuits make a query up to about 7 times dearer,
by the formula of proofs/counted-reductions.md at 148,000 units a permutation (computed). This holds if the adversary absorbs each query
anew and reads parts of the answer that are fixed classically.

Table 3. The price of one query in steps, rounded up, and the numbers of queries behind the front from which the answers pass T of a row of
Table 1 or, alone, void the sum over 2^23 keys for one advantage. A circuit runs twice. The last column adds the answers to 2^128 queries to
T of the first row. At 164.3 this sum is void in all rows.

| Query | Answer | Price | Pass T at 2^80 moves | At 2^90 moves | Void at 181.0 | Void at 164.3 | The sum at 2^128 queries, at 181.0 |
|-|-|-|-|-|-|-|-|
| H on 600 bits | steps | 2^19.1 | 2^115 | 2^129 | 2^139 | 2^123 | 2^-10.7 |
| H on μ and w₁ | steps | 2^21.9 | 2^113 | 2^126 | 2^137 | 2^120 | 2^-8.0 |
| ExpandA | steps | 2^26.3 | 2^108 | 2^122 | 2^132 | 2^115 | 2^-3.6 |
| H on 600 bits, one block read | circuit | 2^19.1 | 2^115 | 2^129 | 2^139 | 2^123 | 2^-10.8 |
| H on μ and w₁, one block read | circuit | 2^22.5 | 2^112 | 2^126 | 2^136 | 2^119 | 2^-7.4 |
| ExpandA, one block read | circuit | 2^20.4 | 2^114 | 2^128 | 2^138 | 2^121 | 2^-9.5 |
| ExpandA, all read | circuit | 2^27.4 | 2^107 | 2^121 | 2^131 | 2^114 | 2^-2.5 |

Up to half the numbers that pass T, the answers add at most one bit to T, so Table 2 holds within one bit. With two advantages the sums are
void from half as many queries. A row of tie costs 2^21.5 in steps and at most 2^22.5 by a circuit (computed). A longer query costs more,
and B does not bound it. H on 2^24 bits costs 2^33.0 steps, and voids the sum from 2^125 queries on at 181.0 and from 2^109 on at 164.3
(computed). The column at 164.3 needs a cap on the depth of the queries. In full depth the search among challenges voids the sum from 2^98 queries
on, at four calls for each query in four times the layers (proofs/adaptive-moulin-majority.md). At one call a query, read as 4 n² / 2^225.3 for n queries, it does so from 2^100.1 on,
or from 2^99.6 with two advantages (computed). `Voids` holds only the reading n² / 2^226 with no constants, at n = 2^102. The convention does not cause the void at 164.3. With free
permutations and 18 units to a step (72 gates), the circuits for H on μ and w₁ still void this sum from 2^125 queries on. No row evaluates a
whole bound. -/
set_option exponentiation.threshold 400
namespace MoulinHelped.Adaptive.Counted.Numbers
open MoulinHelped.Counted (Caps Prices Forgery.steps Forgery.units Forgery.upkeep)

/-- The numbers at each place, for the forgers, the signer, the forger against the stock signer and the two solvers. 0: length in symbols
of at most five bits. 1, 2: bits of a reply for each of M + 1 moves, and more for each bit of B. 3: oracle calls for each query. 4, 5: bits
that the copy of the table holds, and more for each of M + 1 moves. 6: bits that a move writes beside them. 7: bits of a reply where a party
speaks. 8 to 11: steps, uses of B + σ + γ, permutations, and permutations for each block of B, once. 16 to 19: the same for each move. 24 to
27: the same for each run at a party with a reply. 32, 33: uses of κ and ζ. 40 to 43: as 8 to 11, for each run with 16 replies. The forger against the
stock signer has no circuit, and the claims read none of its places 3 to 6. -/
def place : ℕ → List ℕ
  | 0 => [9 * 2 ^ 30, 9 * 2 ^ 30, 9 * 2 ^ 30, 9 * 2 ^ 30]
  | 1 => [9 * 2 ^ 45, 9 * 2 ^ 45, 9 * 2 ^ 45, 9 * 2 ^ 45]
  | 2 => [2 ^ 11, 2 ^ 11, 2 ^ 11, 2 ^ 11]
  | 3 => [2, 2, 0, 2]
  | 4 | 5 => [9 * 2 ^ 22, 9 * 2 ^ 22, 0, 9 * 2 ^ 22]
  | 6 => [4, 4, 0, 4]
  | 7 => [2 ^ 44, 2 ^ 44, 2 ^ 44, 2 ^ 44]
  | 8 => [2 ^ 40, 9 * 2 ^ 57, 9 * 2 ^ 75, 3 * 2 ^ 40]
  | 9 => [2 ^ 15, 2 ^ 20, 2 ^ 15, 9 * 2 ^ 17]
  | 10 => [2 ^ 19, 9 * 2 ^ 34, 9 * 2 ^ 53, 2 ^ 21]
  | 11 => [16, 9 * 2 ^ 19, 9 * 2 ^ 38, 64]
  | 16 => [21 * 2 ^ 49, 21 * 2 ^ 49, 21 * 2 ^ 49, 21 * 2 ^ 49]
  | 17 => [89 * 2 ^ 17, 89 * 2 ^ 17, 89 * 2 ^ 17, 89 * 2 ^ 17]
  | 18 => [19 * 2 ^ 27, 19 * 2 ^ 27, 19 * 2 ^ 27, 19 * 2 ^ 27]
  | 19 => [19 * 2 ^ 12, 19 * 2 ^ 12, 19 * 2 ^ 12, 19 * 2 ^ 12]
  | 24 => [115 * 2 ^ 50, 115 * 2 ^ 50, 115 * 2 ^ 50, 115 * 2 ^ 50]
  | 25 => [65 * 2 ^ 19, 65 * 2 ^ 19, 65 * 2 ^ 19, 65 * 2 ^ 19]
  | 32 => [0, 0, 2 ^ 56, 0]
  | 33 => [0, 0, 2 ^ 38, 0]
  | 40 => [103 * 2 ^ 54, 103 * 2 ^ 54, 103 * 2 ^ 54, 103 * 2 ^ 54]
  | 41 => [5 * 2 ^ 20, 5 * 2 ^ 20, 5 * 2 ^ 20, 5 * 2 ^ 20]
  | _ => []
/-- The numbers for a query of H, ExpandA or a row of tie: the three of steps, and then the thirteen of units, in the order of their places. -/
def calls : List (List ℕ) := [[10421, 7, 2, 1210, 3, 7753, 0, 0, 2, 1, 1, 0, 2100, 960, 1, 6657],
  [193381, 0, 300, 135368, 3, 0, 0, 0, 0, 2, 1, 0, 27264, 0, 2, 0], [60006, 1, 11, 13206, 0, 0, 0, 0, 0, 2, 0, 0, 3264, 0, 1, 0]]
/-- The table of numbers for reduction i at place j. -/
def c (i j : ℕ) : ℕ := if j < 48 then (place j).getD i 0 else (calls.getD ((j - 48) / 16) []).getD ((j - 48) % 16) 0

/-- Strings of at most 2^24 bits, and an example of prices in steps, which is not shown to be true of any setup or sampler. The prices κ
and ζ stay free. -/
def Priced (x : Caps) (y : Prices) : Prop := x.B ≤ 2 ^ 24 ∧ y.σ ≤ 2 ^ 20 ∧ y.γ ≤ 2 ^ 24 ∧ y.g ≤ 2 ^ 18
/-- Each reduction takes at most T own steps, beside the solver and the stock signer. -/
def Under (G : Setup) (x : Caps) (y : Prices) (T : ℕ) : Prop := ∀ i < 4, spent x y (c i) G ≤ T + c i 32 * y.κ + c i 33 * y.ζ
/-- The term of the loss for one key, at the advantage T / p. -/
noncomputable def plateau (T p : ℝ) : ℝ := 1.07 * (T / p) ^ (511 / 512 : ℝ) + 1 / 2 ^ 133
/-- A query of kind j with a string of ℓ bits, of whose answer p permutations are read, has a circuit of n permutations and u further units
with addresses of 106 bits, or u' with 116. These addresses reach the room for 2^80 and 2^90 moves. Here g is the price of a permutation
in units of four gates. -/
def Units (j ℓ p u u' n : ℕ) : Prop := ∀ g, Forgery.units (c 0) 106 g j ℓ p = u + n * g ∧ Forgery.units (c 0) 116 g j ℓ p = u' + n * g
/-- The answers to 2^n queries at q steps each pass W, and those to half as many do not. -/
def From (q W n : ℕ) : Prop := 2 ^ (n - 1) * q ≤ W ∧ W < 2 ^ n * q
/-- A row of Table 3, for a query at q steps. The answers pass T of the two rows from 2^a and 2^b queries on. Alone, they void the sum
from 2^d queries on at 181.0 and from 2^e on at 164.3. With T of the first row, 2^128 queries leave the sum s at 181.0. -/
def Queries (q a b d e : ℕ) (s : ℝ) : Prop := (From q (61 * 2 ^ 128) a ∧ From q (87 * 2 ^ 141) b) ∧
  (From q (115 * 2 ^ 151) d ∧ From q (29 * 2 ^ 153) d) ∧ (From q (71 * 2 ^ 135) e ∧ From q (9 * 2 ^ 138) e) ∧
  2 ^ 23 * plateau (61 * 2 ^ 128 + 2 ^ 128 * q) (2 ^ 181) ≤ s
/-- Where the sums are void. The work at which the sum over 2^23 keys passes 1 comes first, where 2^164.3 lies between 1.23 · 2^164 and
1.24 · 2^164. Table 3 follows, for answers in steps, where the length counts the code of the call, and for circuits at both widths of addresses.
The moves from which T voids the sum at 164.3, the cells near 1 at larger γ, the search among challenges in full depth and the plain form come last. -/
def Voids : Prop :=
  (∀ W ≥ 0, (W ≤ 115 * 2 ^ 151 → 2 ^ 23 * plateau W (2 ^ 181) < 1) ∧ (29 * 2 ^ 153 ≤ W → 1 < 2 ^ 23 * plateau W (2 ^ 181)) ∧
    (W ≤ 71 * 2 ^ 135 → 2 ^ 23 * plateau W (1.23 * 2 ^ 164) < 1) ∧ (9 * 2 ^ 138 ≤ W → 1 < 2 ^ 23 * plateau W (1.24 * 2 ^ 164))) ∧
  (∀ y : Prices, y.g = 2 ^ 18 → ∀ i, Queries (Forgery.steps y (c i) 0 600) 115 129 139 123 (1.2 / 2 ^ 11) ∧
    Queries (Forgery.steps y (c i) 0 6670) 113 126 137 120 (1 / 2 ^ 8) ∧
    Queries (Forgery.steps y (c i) 1 270) 108 122 132 115 (1.31 / 2 ^ 4)) ∧
  (∀ a ∈ [106, 116], let u (j ℓ p : ℕ) := 2 * Forgery.units (c 0) a (2 ^ 18) j ℓ p
    Queries (u 0 600 1) 115 129 139 123 (1.14 / 2 ^ 11) ∧ Queries (u 0 6657 1) 112 126 136 119 (1.5 / 2 ^ 8) ∧
    Queries (u 1 257 1) 114 128 138 121 (1.414 / 2 ^ 10) ∧ Queries (u 1 257 150) 107 121 131 114 (1.4 / 2 ^ 3) ∧
    9 * 2 ^ 138 ≤ 2 ^ 125 * (2 * Forgery.units (c 0) a 0 0 6657 1 / 18)) ∧
  (∀ G x y, ∀ i < 4, let T := spent x y (c i) G
    (2 ^ 88 ≤ x.M → 9 * 2 ^ 138 ≤ T) ∧ (2 ^ 87 ≤ x.M → 9 * 2 ^ 138 ≤ 2 * T) ∧
    (x.M ≤ G.maxRuns → (2 ^ 84 ≤ x.M → 9 * 2 ^ 138 ≤ T) ∧ (2 ^ 83 ≤ x.M → 9 * 2 ^ 138 ≤ 2 * T)) ∧
    (2 ^ 90 ≤ x.M → 2 ^ 90 ≤ G.maxRuns → (2 ^ 34 ≤ y.γ → 29 * 2 ^ 153 ≤ 2 ^ 9 * T) ∧ (2 ^ 32 ≤ y.γ → 29 * 2 ^ 153 ≤ 2 * 2 ^ 9 * T))) ∧
  1 < 2 ^ 23 * plateau ((2 ^ 102) ^ 2) (2 ^ 226) ∧
  2 ^ 10 * plateau (2 ^ 154) (1.23 * 2 ^ 164) < 1 ∧ 1 < 2 ^ 11 * plateau (2 ^ 154) (1.24 * 2 ^ 164) ∧ 1 < 2 ^ 10 * plateau (2 * 2 ^ 154) (1.24 * 2 ^ 164)
/-- The entries of the tables. T and its parts come first. The plateau follows at k times T, where 1.23 · 2^164 lies just under 2^164.3: k is 2
for two advantages, 2^9 for 9 more bits and 2^10 for both. The void sums use parts of T alone. The values of ε, the error, the upkeep, the bits of text and
the circuits come last. Their units count one pass forward at each query. A string of n bytes takes
8 n + 1 bits. For H, 1,088 bits is the least width that pays for a second block. A width of 6,657 bits holds μ and w₁, and is the least that
reads the table of programmed points. The circuit for a row of tie does not depend on ℓ. H gives its whole answer at p = 2, ExpandA at
p = 150 and a row of tie at p = 10. Voids ends the list. -/
def Rows : Prop :=
  (∀ G x y, Priced x y → (x.M ≤ 2 ^ 80 → G.maxRuns ≤ 2 ^ 71 → Under G x y (61 * 2 ^ 128)) ∧ (x.M ≤ 2 ^ 90 → Under G x y (87 * 2 ^ 141)) ∧
    ∀ i < 4, bill x y (c i) 8 ≤ 2 ^ 79 ∧ bill x y (c i) 16 ≤ 47 * 2 ^ 48 ∧ bill x y (c i) 24 ≤ 233 * 2 ^ 49 ∧ bill x y (c i) 40 ≤ 207 * 2 ^ 53) ∧
  (∀ k ≥ 1, plateau (k * (61 * 2 ^ 128)) (2 ^ 181) ≤ k * (71 / 2 ^ 53) ∧ plateau (k * (61 * 2 ^ 128)) (1.23 * 2 ^ 164) ≤ k * (111 / 2 ^ 37) ∧
    plateau (k * (87 * 2 ^ 141)) (2 ^ 181) ≤ k * (98 / 2 ^ 40) ∧ plateau (k * (87 * 2 ^ 141)) (1.23 * 2 ^ 164) ≤ k * (78 / 2 ^ 23)) ∧
  (1 < 2 ^ 23 * plateau (2 ^ 9 * (2 ^ 80 * c 0 16)) (2 ^ 165) ∧ 1 < 2 ^ 23 * plateau (2 ^ 86 * c 0 40) (2 ^ 165)) ∧
  (plateau (2 * 4 * (61 * 2 ^ 128)) (2 ^ 271) ≤ 2 / 2 ^ 133 ∧ plateau (2 * 4 * (87 * 2 ^ 141)) (2 ^ 284) ≤ 2 / 2 ^ 133) ∧
  (∀ G : Setup, G.Fit → G.maxRuns / 2 ^ 168 ≤ fallError G ∧ fallError G ≤ 1.001 * G.maxRuns / 2 ^ 168) ∧
  (∀ x : Caps, ∀ m ∈ [80, 90], x.M ≤ 2 ^ m → ∀ i < 4, Forgery.upkeep x (c i) < 2 ^ (m + 26)) ∧ (∀ i < 4, 5 * c i 0 < 2 ^ 36) ∧
  Units 0 1088 1 4474 4474 2 ∧ Units 0 1088 2 108334 117934 3 ∧ Units 0 6657 1 865471 947441 7 ∧ Units 0 6657 2 969331 1060901 8 ∧
  Units 1 257 1 136139 136139 2 ∧ Units 1 257 150 4198475 4198475 300 ∧ Units 2 0 1 13206 13206 2 ∧ Units 2 0 10 42582 42582 11 ∧
  Voids
/-- The counted claims at these numbers, and the rows. -/
def Claims : Prop := Counted.Claims c ∧ Rows
end MoulinHelped.Adaptive.Counted.Numbers
