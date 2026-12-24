import MoulinMajority.Adaptive.Counted.Numbers
import MoulinMajority.Adaptive.OnBytes.Counted.Statement
/-! # The numbers of the counted reductions on bytes under corruption during the game

The proofs give the numbers as upper bounds, most of them rounded up. Rows evaluates the formulas at example prices and adds no premise. A figure that
no row holds has a mark. The terms are those of MoulinMajority/Adaptive/OnBytes/Counted/Statement. So T is a bound on own steps and tolls, and w is the most
places of one host. Each program has under 2^37 bits, which count as advice.

The tables read work against the core-SVP estimate of 181.0 bits for the MLWE instance of ML-DSA-65 with a classical sieve (security/margins.md,
Table 2). Its unit is an operation of a sieve and no step of the machine. The tables read one step as one such unit, which is a convention, as in
MoulinMajority/Adaptive/Counted/Numbers. At g = 2^13 and 72 gates a step, the three rows of Table 2 take about 2^132.4, 2^140.4 and 2^155.7 gates (computed),
against an estimate of 203.8 bits in classical gates. These figures are low at the memory of these programs. An address there has over 100 bits and a new
pair writes two, so 72 gates do not cover a step, before any price for access.

The setting. The bound B is 2^33 bits, which cuts no reply that a party answers (Taken in Witness/Spec of this folder). The example prices are σ = 2^24,
γ = 2^24 and g = 2^18. The rows hold for up to 2^32 parties and for w up to its cap 2^16, so they cover 128 hosts with 2^16 places each (MetWide). The price
σ = 2^24 needs a setup and a kit whose texts invert their maps of committees and hosts. At σ = 2^37, which is 32 steps for each of 2^32 parties, T grows to
2^130.2 and 2^138.2. The sizes of the bounds force M < 2^73. The count does not read the cap on starts, since each move pays ahead for later falls. The
error of the check does, at up to 2^-202 for each start that the cap allows. A whole batch among 128 parties takes 128 starts and 2^11.3 moves, with no
signing session. The second column of Table 1 follows from this (computed). An adversary may spend all its moves on starts.

Table 1. Own steps.

| Moves | Whole batches and their starts | T | Under 181.0 | Uses of η | T at η = 2^16 |
|-|-|-|-|-|-|
| 2^64 | 2^52.7 and 2^59.7 | 2^126.5 | 54.5 bits | 2^108.8 | 2^126.8 |
| 2^72 | 2^60.7 and 2^67.7 | 2^134.5 | 46.5 bits | 2^116.8 | 2^134.8 |

A move costs at most 2^62.4 steps and 2^36.1 more for each of w places, a party 2^62.3, and the fixed part 2^98.1. The passes over strings of B bits are more
than half of the price of a move. At B = 2^27 a move costs at most 2^59.0. Among 128 parties this bound holds the replies of key generations, resharings,
plain batches and signing sessions on up to 32 attempts, the most that a batch has, and no figure covers packed
batches (computed). At 2^72 moves T alone voids the sum over 2^23 keys from B, σ or γ of 2^57 on, or 2^47 for two advantages with the 9 bits below, and the part for ML-KEM from η = 2^42,
while the premises allow B up to 2^256 (computed). The prices η, κ and ζ are free, and T leaves them out. ML-KEM adds η times the fifth column. At g = 2^18 the true η is about 2^15.1
or more, since a key generation takes about 69 permutations on an input of 514 bits (estimated). The last column adds this part at η = 2^16, which raises
the first two rows of Table 2 by 0.4 bit. The forger against the stock signer also pays 2^56 κ + 2^38 ζ, which no row bounds.

Queries have their prices apart. A query of ExpandA costs at most 2^26.3 steps, for 300 permutations. A query of H, the hash, G or the PRF with at most
2^15 bits costs at most 2^24.7, where a chunk of G or of the PRF takes 28 or 17 permutations beside twice the full blocks of 1,088 bits of the query. So 2^128 such queries
cost at most 2^154.3 steps together with T. B does not bound queries, and honest inputs of the hash are longer. The text of a committee has 2^20.6 bits, and
the broadcast part of a reply in a plain batch has up to 2^26.4 (computed).

The plateau is the term of the loss for one key if each solver with work W has the advantage W / 2^181. The bound on forgery alone and the bound from the
stock signer have one advantage for each key. The bound on keys and shares and the bound from lattices add two, which Table 2 reads at the same price.
The plateau leaves out the adversary's run, η, κ, ζ and the other terms of the bounds, whose sizes are in MoulinMajority/Adaptive/OnBytes/Statement. At 2^128
queries the term for ML-KEM lies at 2^-110.7 to 2^-40 by the count of calls alone. At the counted work of its solver it lies at 2^-105.6 to 2^-32.7 by a search, and at
2^-84.3 to 2^-11.3 at the core-SVP estimate of 252.6 bits for ML-KEM-1024 (computed). The
setting decides, and Table 2 of the file KemNumbers in this folder lists four. A sum of 1 or more is void. For one advantage the sum over 2^23 keys is void
from the work 2^157.9 on, and for two from half this work.

The last columns of Tables 2 and 3 add the 9 bits by which the look-up of equal values can raise the steps (MoulinMajority/Counted/Forgery, second limit). Under
the premises named there the look-up adds nothing against classical adversaries, so these columns show a margin. The first
two rows of Table 2 add them to all of T. For the answers to queries they are added to the steps and not to the permutations. The last cell of Table 2
is void by queries of G, with 2^15 bits for one advantage and of each length for two, and for two by the PRF on 2^15 bits (computed).

Table 2. The plateau for one key and its sum over 2^23 keys.

| Work | One advantage | Two advantages | The sums with 9 more bits |
|-|-|-|-|
| T at 2^64 moves | 2^-54.3 and 2^-31.3 | 2^-53.3 and 2^-30.3 | 2^-22.3 and 2^-21.3 |
| T at 2^72 moves | 2^-46.3 and 2^-23.3 | 2^-45.3 and 2^-22.3 | 2^-14.3 and 2^-13.3 |
| T and 2^128 queries of at most 2^15 bits | 2^-26.5 and 2^-3.5 | 2^-25.5 and 2^-2.5 | void |

Table 3. The price of one query in steps (computed, rounded up), the number of queries from which the answers alone void the sum over 2^23 keys, and the
sum for T at 2^72 moves and 2^128 queries, all for one advantage. With two advantages the sums are void from half as many queries, and each sum at most doubles.

| Query | Price | Void from | The sum at 2^128 queries | The same with 9 more bits |
|-|-|-|-|-|
| H on 600 bits | 2^19.1 | 2^139 | 2^-10.7 | 2^-6.8 |
| H on μ and w₁, 6,670 bits (computed) | 2^21.9 | 2^137 | 2^-8.0 | 2^-4.8 |
| ExpandA | 2^26.3 | 2^132 | 2^-3.6 | 2^-2.4 |
| The PRF on 600 bits | 2^22.4 | 2^136 | 2^-7.4 | 2^-1.0 |
| G on 600 bits | 2^23.1 | 2^135 | 2^-6.8 | 2^-0.7 |
| G on 2^15 bits | 2^24.6 | 2^134 | 2^-5.2 | void |
| The hash on 2^21 bits | 2^30.0 | 2^128 | void | void |
| The hash on 2^26.4 bits, an honest length (computed) | 2^35.4 | 2^123 | void | void |

These numbers count queries through the calls, where a query of G or of the PRF reads one chunk. The proved twin of an adversary of the game asks for all
2^14 chunks. So 2^128 queries here cover 2^114 calls of G or of the PRF in the game, and 2^128 such calls give 2^142 queries, where the sum is void. It is void from 2^120 to 2^122 such calls on, and from half as many for two advantages (computed). The figures at
2^128 queries serve the adversaries of the game only by the step by hand that a twin asks for the chunks that it reads alone.

Each advantage gains 4 ε T for the sampler. Two such terms add at most 2^-133 for each key, after the factor 1.07 and the power 511/512, if ε is at most
2^-263 at 2^64 moves and 2^-271 at 2^72. No run depends on the prices (Unpriced), so T in this term may be read at prices 0, and these values of ε serve at
all prices. No claim shows a sampler with such an ε at γ = 2^24, and no premise bounds ε from above. One such term voids the sum over 2^23 keys at ε T = 2^-25.

The bound on the bits of a reply to a fall (entries 1 to 3) is loose. At B = 2^33 it is 2^76.3 bits times the number of moves, so 2^140.3 bits at 2^64
moves and 2^148.3 at 2^72. This is more than 2^13 times T. So all rows rest on two steps by hand: replies go by pointer, and the adversary is stopped after
its true running time.

Memory is not counted, and all figures on it are by hand. Each stream that a program fills has 2^25 bytes and stays to the end, up to about 2^43 bits for a
run. This is under 2^107 bits at 2^64 moves and 2^115 at 2^72. The simulator's tables hold at most about 2^106 and 2^114 pairs of values. At 2^128 queries the kept answers
take 2^142 bits for chunks and 2^145.5 for ExpandA, and the kept inputs take at most 2^143. No row evaluates a whole bound. -/
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Counted.Numbers
open MoulinMajority.Counted (Caps Prices Forgery.steps)
open MoulinMajority.Adaptive.Counted.Numbers (plateau From)

/-- The numbers at each entry of the table, for the forgers, the signer, the forger against the stock signer and the solvers of MLWE and SelfTargetMSIS. 0: length in symbols of at
most five bits. 1, 2: bits of a reply for each of M + 1 moves, and more for each bit of B. 3: bits of the host keys for each party. 7: bits of a reply
to a move other than a fall. 8 to 12: steps, uses of B + σ + γ, permutations, permutations for each block of B, and uses of η, once. 16 to 20: the same
for each party. 24 to 28: for each move. 40 to 44: for each move and each place of a host. 32, 33: uses of κ and ζ. -/
def place : ℕ → List ℕ
  | 0 => .replicate 4 (49 * 2 ^ 29)
  | 1 => .replicate 4 (9 * 2 ^ 73)
  | 2 => .replicate 4 (9 * 2 ^ 36)
  | 3 => .replicate 4 (2 ^ 18)
  | 7 => .replicate 4 (2 ^ 38)
  | 8 => .replicate 4 (33 * 2 ^ 93)
  | 9 => .replicate 4 (33 * 2 ^ 24)
  | 10 => [2 ^ 37, 2 ^ 38, 33 * 2 ^ 51, 2 ^ 37]
  | 11 => [27 * 2 ^ 12, 33 * 2 ^ 17, 33 * 2 ^ 36, 55 * 2 ^ 11]
  | 12 => .replicate 4 (49 * 2 ^ 39)
  | 16 => .replicate 4 (19 * 2 ^ 54)
  | 17 => .replicate 4 (33 * 2 ^ 24)
  | 18 => .replicate 4 (2 ^ 37)
  | 19 => .replicate 4 (27 * 2 ^ 12)
  | 20 => .replicate 4 (49 * 2 ^ 39)
  | 24 => .replicate 4 (21 * 2 ^ 54)
  | 25 => .replicate 4 (17 * 2 ^ 25)
  | 26 => .replicate 4 (35 * 2 ^ 33)
  | 27 => .replicate 4 (19 * 2 ^ 14)
  | 28 => .replicate 4 (51 * 2 ^ 39)
  | 32 => [0, 0, 2 ^ 56, 0]
  | 33 => [0, 0, 2 ^ 38, 0]
  | 40 => .replicate 4 (35 * 2 ^ 18)
  | 41 => .replicate 4 (2 ^ 3)
  | 44 => .replicate 4 (49 * 2 ^ 13)
  | _ => []
/-- The numbers for a query of H, ExpandA, the hash, G or the PRF: steps, steps for each bit, and permutations beside twice the full blocks of 1,088 bits of the query. -/
def calls : List (List ℕ) := [[10446, 7, 2], [193406, 0, 300], [4906, 3, 2], [1124506, 34, 28], [863306, 27, 17]]
/-- The table of numbers for reduction i at entry j. -/
def c (i j : ℕ) : ℕ := if j < 48 then (place j).getD i 0 else (calls.getD ((j - 48) / 16) []).getD ((j - 48) % 16) 0

/-- Moves of at most 2^33 bits, and an example of prices in steps, which is not shown to be true of any setup, kit or sampler. -/
def Priced (x : Caps) (y : Prices) : Prop := x.B ≤ 2 ^ 33 ∧ y.σ ≤ 2 ^ 24 ∧ y.γ ≤ 2 ^ 24 ∧ y.g ≤ 2 ^ 18
/-- Each reduction takes at most T own steps, beside U uses of η, the solver of linear inequalities and the stock signer. -/
def Under {G : Setup} (k : Kit G) (x : Caps) (y : Prices) (T U : ℕ) : Prop :=
  ∀ η, ∀ i < 4, spent k x y η (c i) ≤ T + U * η + c i 32 * y.κ + c i 33 * y.ζ
/-- The price of a query of kind j with ℓ bits at g = 2^18, where each step of the machine counts k times and each permutation once. -/
def price (k j ℓ : ℕ) : ℕ := Forgery.steps ⟨0, 0, 0, 2 ^ 18, 0⟩ (c 0) j ℓ + (k - 1) * Forgery.steps ⟨0, 0, 0, 0, 0⟩ (c 0) j ℓ
/-- The sum of the plateau over 2^23 keys at the work W. -/
noncomputable def total (W : ℕ) : ℝ := 2 ^ 23 * plateau W (2 ^ 181)
/-- A row of Table 3, for a query of kind j with ℓ bits. Alone, the answers void the sum from 2^d queries on. With T at 2^72 moves, 2^128 queries leave
the sum at most s, and at most s' with 9 more bits on the steps. -/
def Queries (j ℓ d : ℕ) (s s' : ℝ) : Prop := (From (price 1 j ℓ) (115 * 2 ^ 151) d ∧ From (price 1 j ℓ) (29 * 2 ^ 153) d) ∧
  total (85 * 2 ^ 128 + 2 ^ 128 * price 1 j ℓ) ≤ s ∧ total (2 ^ 9 * (85 * 2 ^ 128) + 2 ^ 128 * price (2 ^ 9) j ℓ) ≤ s'
/-- Where the sums are void. The work at which the sum passes 1 comes first, and Table 3 follows. The void cells with 9 more bits on the steps, the 2^142
queries of a twin and the term for the sampler at ε T = 2^-25 come last. -/
def Voids : Prop := (∀ W, (W ≤ 115 * 2 ^ 151 → total W < 1) ∧ (29 * 2 ^ 153 ≤ W → 1 < total W)) ∧
  (Queries 0 600 139 (1.2 / 2 ^ 11) (1.1 / 2 ^ 7) ∧ Queries 1 270 132 (1.31 / 2 ^ 4) (1.5 / 2 ^ 3) ∧ Queries 4 600 136 (1.5 / 2 ^ 8) (1 / 2) ∧
    Queries 3 600 135 (1.14 / 2 ^ 7) (1.23 / 2) ∧ Queries 3 (2 ^ 15) 134 (1.7 / 2 ^ 6) 1.21 ∧ Queries 2 (2 ^ 21) 128 1.05 4.4) ∧
  (29 * 2 ^ 153 ≤ 2 ^ 128 * price (2 ^ 9) 3 (2 ^ 15) ∧ 29 * 2 ^ 153 ≤ 2 * (2 ^ 128 * price (2 ^ 9) 3 0)) ∧
  (∀ j ∈ [3, 4], 29 * 2 ^ 153 ≤ 2 ^ 142 * price 1 j 0) ∧ 1 < 2 ^ 23 * plateau 4 (2 ^ 25)
/-- The entries of the tables: T at σ = 2^24 and at σ = 2^37, its parts, T at η = 2^16, the prices of queries, the plateau at k times the work (k is 2
for two advantages and 2^9 for 9 more bits), the values of ε, the bits of text, and the bound on replies against T. Voids ends the list. -/
def Rows : Prop :=
  (∀ G (k : Kit G) x y, G.n ≤ 2 ^ 32 → width k ≤ 2 ^ 16 → ∀ m ∈ [64, 72], x.M ≤ 2 ^ m → (Priced x y → Under k x y (85 * 2 ^ (m + 56)) (13 * 2 ^ (m + 41))) ∧
    (Priced x { y with σ := 0 } → y.σ ≤ 2 ^ 37 → Under k x y (147 * 2 ^ (m + 59)) (13 * 2 ^ (m + 41)))) ∧
  (∀ x y, Priced x y → ∀ i < 4, bill x y 0 (c i) 8 ≤ 17 * 2 ^ 94 ∧ bill x y 0 (c i) 16 ≤ 19 * 2 ^ 58 ∧ bill x y 0 (c i) 24 ≤ 21 * 2 ^ 58 ∧
    bill x y 0 (c i) 40 ≤ 17 * 2 ^ 32 ∧ (x.B ≤ 2 ^ 27 → bill x y 0 (c i) 24 ≤ 63 * 2 ^ 53) ∧ 21 * 2 ^ 58 < 2 * (c i 25 * 2 ^ 33)) ∧
  (85 * 2 ^ 56 + 13 * 2 ^ 41 * 2 ^ 16 = 111 * 2 ^ 56 ∧ 2 ^ 15 < 69 * 2 ^ 18 / 514) ∧
  (∀ y : Prices, y.g ≤ 2 ^ 18 → ∀ i < 4, (∀ ℓ < 1088, Forgery.steps y (c i) 1 ℓ ≤ 19 * 2 ^ 22) ∧
    ∀ j ∈ [0, 2, 3, 4], ∀ ℓ ≤ 2 ^ 15, Forgery.steps y (c i) j ℓ ≤ 25 * 2 ^ 20) ∧
  85 * 2 ^ 128 + 2 ^ 128 * (19 * 2 ^ 22) ≤ 77 * 2 ^ 148 ∧
  (∀ k ≥ 1, plateau (k * (85 * 2 ^ 120)) (2 ^ 181) ≤ k * (1.55 / 2 ^ 55) ∧ plateau (k * (85 * 2 ^ 128)) (2 ^ 181) ≤ k * (1.53 / 2 ^ 47) ∧
    plateau (k * (77 * 2 ^ 148)) (2 ^ 181) ≤ k * (1.36 / 2 ^ 27)) ∧
  (plateau (2 * 4 * (85 * 2 ^ 120)) (2 ^ 263) ≤ 2 / 2 ^ 133 ∧ plateau (2 * 4 * (85 * 2 ^ 128)) (2 ^ 271) ≤ 2 / 2 ^ 133) ∧
  (∀ i < 4, 5 * c i 0 < 2 ^ 37 ∧ ∀ m ∈ [64, 72], let b := (c i 1 + c i 2 * 2 ^ 33) * (2 ^ m + 1) + c i 3 * 2 ^ 32
    2 ^ 13 * (85 * 2 ^ (m + 56)) < b ∧ b ≤ 77 * 2 ^ (m + 70)) ∧ Voids
/-- The counted claims at these numbers, and the rows. -/
def Claims : Prop := Counted.Claims c ∧ Rows
end MoulinMajority.Adaptive.OnBytes.Counted.Numbers
