import MoulinMajority.Counted.Combined
import MoulinMajority.Counted.ForgeryNumbers
/-! # The numbers of the costs for the combined claim, and what they come to at stated counts

The proofs give the numbers as upper bounds, most of them rounded up. Rows evaluates the formulas and adds no premise.
The rows on own steps leave out the answers to queries, whose numbers are those of ForgeryNumbers with 14 steps and 14
units added. Addresses of 116, 124 and 125 bits reach the room for 2^64, 2^72 and 2^73 messages. No number counts the
adversary's run, the replies from below, or the text of the setup, kit, sampler and searches. With T at most 2^139,
each term 4 ε T is at most 2^-859 at ε = 2^-1000, and nothing ties γ to ε. No row evaluates the bound, which is at
least the number of keys times Y. Own steps leave out the answers to queries, twice the upkeep and the adversary's
run: at 2^180 queries the answers take 2^197 steps. Counted/Sizes gives the fixed part of 2^96.4 steps and the calls
of ML-KEM's game. The step from many keys to one key and one challenge is not counted. -/
open MoulinMajority.Counted.Forgery MoulinMajority.Counted.Forgery.Numbers
namespace MoulinMajority.Counted.Combined.Numbers
open MoulinMajority
open MoulinMajority.Counted (Caps)
open MoulinMajority.Counted.Cheaters (Prices)

/-- The numbers at each place, for ML-KEM, MLWE and SelfTargetMSIS. 0: length in symbols of at most five bits. 1, 2: bits
of a value for the adversary, and more for each party. 3: oracle calls on one path for each query. 4, 5: bits that the
copies of tables hold, and more for each of M + 1 messages. 6: bits that a move writes beside them. 8 to 13: steps and
uses of σ, κ, γ, g and ζ, once. 16 to 21: the same for each party. 32 to 37: the same for each message. 40 to 42:
steps for each bit of B, permutations for each block of B, and steps for each pair of bits of B, at each party and
message. 43: steps for each party and message. 44, 45: uses of ψ for each message, and more for each bit of B. 46:
more bits of a value for the adversary, for each message. -/
def place : ℕ → List ℕ
  | 0 => [19 * 2 ^ 30, 11 * 2 ^ 31, 11 * 2 ^ 31]
  | 1 => [2 ^ 48, 2 ^ 48, 2 ^ 48]
  | 2 => [2 ^ 18, 2 ^ 18, 2 ^ 18]
  | 3 => [2, 2, 2]
  | 4 => [1, 23 * 2 ^ 47, 23 * 2 ^ 47]
  | 5 => [0, 11 * 2 ^ 48, 11 * 2 ^ 48]
  | 6 => [4, 4, 4]
  | 8 => [29 * 2 ^ 53, 21 * 2 ^ 92, 21 * 2 ^ 92]
  | 9 => [25 * 2 ^ 17, 17 * 2 ^ 15, 22317]
  | 10 => [19 * 2 ^ 33, 13 * 2 ^ 31, 17 * 2 ^ 26]
  | 11 => [25 * 2 ^ 17, 17 * 2 ^ 15, 22317]
  | 12 => [19 * 2 ^ 27, 21 * 2 ^ 24, 9 * 2 ^ 25]
  | 13 => [1, 0, 0]
  | 16 => [21 * 2 ^ 28, 21 * 2 ^ 28, 21 * 2 ^ 28]
  | 17 => [5, 5, 5]
  | 18 => [31 * 2 ^ 13, 31 * 2 ^ 13, 31 * 2 ^ 13]
  | 19 => [5, 5, 5]
  | 20 => [0, 0, 0]
  | 21 => [0, 0, 0]
  | 32 => [2 ^ 61, 25 * 2 ^ 56, 25 * 2 ^ 56]
  | 33 => [11 * 2 ^ 26, 25 * 2 ^ 24, 25 * 2 ^ 24]
  | 34 => [2 ^ 45, 19 * 2 ^ 40, 19 * 2 ^ 40]
  | 35 => [11 * 2 ^ 26, 25 * 2 ^ 24, 25 * 2 ^ 24]
  | 36 => [9 * 2 ^ 43, 25 * 2 ^ 40, 25 * 2 ^ 40]
  | 37 => [23 * 2 ^ 14, 0, 0]
  | 40 => [11 * 2 ^ 26, 25 * 2 ^ 24, 25 * 2 ^ 24]
  | 41 => [19 * 2 ^ 22, 11 * 2 ^ 21, 11 * 2 ^ 21]
  | 42 => [0, 0, 0]
  | 43 => [32768, 32768, 32768]
  | 44 => [2 ^ 36, 2 ^ 35, 2 ^ 35]
  | 45 => [0, 0, 0]
  | 46 => [2 ^ 16, 2 ^ 16, 2 ^ 16]
  | _ => []
/-- The table of numbers for reduction i at place j. -/
def c (i j : ℕ) : ℕ := if j < 48 then (place j).getD i 0 else Forgery.Numbers.c i j + if j % 16 = 0 ∨ j % 16 = 3 then 14 else 0

/-- At most 2^40 parties and 2^m messages, each of at most 2^33 bits, which hold a reply with the messages of 63 cheaters. -/
def Within (G : Setup) (x : Caps) (m : ℕ) : Prop := G.n ≤ 2 ^ 40 ∧ x.M ≤ 2 ^ m ∧ x.B ≤ 2 ^ 33
/-- An example of prices, which is not shown to be true of any setup, kit, sampler or search. -/
def Priced (e : ℕ) (y : Cheaters.Prices) : Prop := Forgery.Numbers.Priced e y.toPrices ∧ y.ψ ≤ 2 ^ 24
/-- Own steps with the prices free and at the example prices, upkeep, bits of text and of a value for the adversary, and
queries. -/
def Rows : Prop :=
  (∀ G x y, ∀ m ∈ [64, 72, 73], Within G x m → ∀ i ∈ [0, 1, 2], spent x y (c i) G ≤
    2 ^ m * (2 ^ 63 + 2 ^ 30 * y.σ + 2 ^ 46 * y.κ + 2 ^ 30 * y.γ + 2 ^ 50 * y.g + 2 ^ 19 * y.ζ + 2 ^ 37 * y.ψ)) ∧
  (∀ G x y, ∀ m ∈ [64, 72, 73], Within G x m → ∀ r ∈ [(13, 64, 63), (18, 68, 66)], Priced r.1 y →
    spent x y (c 0) G ≤ 2 ^ (m + r.2.1) ∧ ∀ i ∈ [1, 2], spent x y (c i) G ≤ 2 ^ (m + r.2.2)) ∧
  (∀ x : Caps, ∀ m ∈ [64, 72, 73], x.M ≤ 2 ^ m → ∀ i ∈ [0, 1, 2], upkeep x (c i) < 2 ^ (m + 52)) ∧
  (∀ i ∈ [0, 1, 2], 5 * c i 0 < 2 ^ 37 ∧ c i 1 + c i 2 * 2 ^ 40 + c i 46 * (2 ^ 73 + 1) < 2 ^ 90) ∧
  ∀ i j ℓ a g p y, steps y (c i) j ℓ = steps y (Forgery.Numbers.c i) j ℓ + 14 ∧
    units (c i) a g j ℓ p = units (Forgery.Numbers.c i) a g j ℓ p + 14
/-- The counted claim at these numbers, and the rows. -/
def Claims : Prop := Combined.Claims c ∧ Rows
end MoulinMajority.Counted.Combined.Numbers
