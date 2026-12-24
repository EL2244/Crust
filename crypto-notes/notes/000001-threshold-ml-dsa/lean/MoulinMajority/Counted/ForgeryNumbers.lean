import MoulinMajority.Counted.Forgery
/-! # The numbers of the costs for unforgeability, and what they come to at stated counts

The proofs give the numbers as upper bounds, most of them rounded up. Rows evaluates the formulas and adds no premise.
The rows on own steps leave out the answers to queries, and the rows named Call give their circuits at the stated
lengths alone. A classical query for a whole stream takes under 2^33 + 2^19 g steps, for strings of at most 2^26 bits
together. No number counts the adversary's run, the replies from below, or the text of the setup, kit and sampler.
With T at most 2^137, each term 4 ε T is at most 2^-861 at ε = 2^-1000, and nothing ties γ to ε. No row evaluates the
bound, which is at least the number of keys times Y. Own steps leave out the answers to queries, twice the upkeep and
the adversary's run: at 2^180 queries the answers take 2^197 steps. Counted/Sizes gives the fixed part of 2^96.4 steps
and the calls of ML-KEM's game. The step from many keys to one key and one challenge is not counted. -/
namespace MoulinMajority.Counted.Forgery.Numbers
open MoulinMajority
open MoulinMajority.Counted (Caps Prices room)

/-- The numbers at each place, for ML-KEM, MLWE and SelfTargetMSIS. 0: length in symbols of at most five bits. 1, 2: bits
of a value for the adversary, and more for each party. 3: oracle calls on one path for each query. 4, 5: bits that the
copies of tables hold, and more for each of M + 1 messages. 6: bits that a move writes beside them. 8 to 13: steps and
uses of σ, κ, γ, g and ζ, once. 16 to 21: the same for each party. 32 to 37: the same for each message. 40 to 42:
steps for each bit of B, permutations for each block of B, and steps for each pair of bits of B, at each party and
message. -/
def place : ℕ → List ℕ
  | 0 => [25 * 2 ^ 28, 7 * 2 ^ 30, 7 * 2 ^ 30]
  | 1 => [2 ^ 38, 2 ^ 38, 2 ^ 38]
  | 2 => [2 ^ 18, 2 ^ 18, 2 ^ 18]
  | 3 => [2, 2, 2]
  | 4 => [1, 23 * 2 ^ 39, 23 * 2 ^ 39]
  | 5 => [0, 11 * 2 ^ 40, 11 * 2 ^ 40]
  | 6 => [1, 4, 4]
  | 8 => [17 * 2 ^ 38, 21 * 2 ^ 92, 21 * 2 ^ 92]
  | 9 => [17 * 2 ^ 17, 17 * 2 ^ 15, 17077]
  | 10 => [25 * 2 ^ 32, 25 * 2 ^ 30, 13 * 2 ^ 26]
  | 11 => [17 * 2 ^ 17, 17 * 2 ^ 15, 17077]
  | 12 => [2 ^ 23, 2 ^ 22, 5 * 2 ^ 19]
  | 13 => [0, 0, 0]
  | 16 => [17 * 2 ^ 23, 29 * 2 ^ 18, 29 * 2 ^ 18]
  | 17 => [5, 5, 5]
  | 18 => [31 * 2 ^ 13, 31 * 2 ^ 13, 31 * 2 ^ 13]
  | 19 => [5, 5, 5]
  | 20 => [0, 0, 0]
  | 21 => [0, 0, 0]
  | 32 => [17 * 2 ^ 48, 17 * 2 ^ 49, 17 * 2 ^ 49]
  | 33 => [21 * 2 ^ 18, 3 * 2 ^ 20, 3 * 2 ^ 20]
  | 34 => [31 * 2 ^ 33, 9 * 2 ^ 34, 9 * 2 ^ 34]
  | 35 => [21 * 2 ^ 18, 3 * 2 ^ 20, 3 * 2 ^ 20]
  | 36 => [13 * 2 ^ 30, 15 * 2 ^ 31, 15 * 2 ^ 31]
  | 37 => [2565, 0, 0]
  | 40 => [21 * 2 ^ 18, 3 * 2 ^ 20, 3 * 2 ^ 20]
  | 41 => [13 * 2 ^ 15, 11 * 2 ^ 14, 11 * 2 ^ 14]
  | 42 => [0, 0, 0]
  | _ => []
/-- The numbers for a query of H, ExpandA, Hash, G or Prf: the three of steps, and then the thirteen of units, in the
order of their places. -/
def calls : ℕ → List (List ℕ)
  | 0 => [[8327, 3, 3, 3377, 2, 0, 0, 0, 0, 1, 1, 17, 2879, 0, 1, 0],
      [192850, 0, 300, 49072, 2, 0, 0, 0, 0, 2, 1, 0, 25920, 0, 2, 0],
      [2198, 3, 2, 1657, 2, 0, 0, 0, 0, 1, 1, 20, 0, 0, 0, 0],
      [1342185206, 10, 246727, 6778, 4, 0, 0, 0, 0, 1, 1, 41, 3264, 0, 1, 0],
      [1342177546, 5, 246727, 3489, 3, 0, 0, 0, 0, 1, 1, 43, 3264, 0, 1, 0]]
  | 1 => [[10421, 8, 3, 3414, 3, 7753, 0, 0, 2, 1, 1, 16, 2879, 960, 1, 6657],
      [193381, 0, 300, 135368, 3, 0, 0, 0, 0, 2, 1, 0, 27264, 0, 2, 0],
      [2198, 3, 2, 1657, 2, 0, 0, 0, 0, 1, 1, 20, 0, 0, 0, 0],
      [2952900006, 17, 246727, 5988, 10, 1127, 1, 25504, 6, 1, 1, 344, 4352, 1088, 1, 0],
      [1342177546, 5, 246727, 3489, 3, 0, 0, 0, 0, 1, 1, 43, 3264, 0, 1, 0]]
  | _ => [[10421, 7, 2, 1210, 3, 7753, 0, 0, 2, 1, 1, 0, 2100, 960, 1, 6657],
      [193381, 0, 300, 135368, 3, 0, 0, 0, 0, 2, 1, 0, 27264, 0, 2, 0],
      [2198, 3, 2, 1657, 2, 0, 0, 0, 0, 1, 1, 20, 0, 0, 0, 0],
      [2952900006, 17, 246727, 5988, 10, 1127, 1, 25504, 6, 1, 1, 344, 4352, 1088, 1, 0],
      [1342177546, 5, 246727, 3489, 3, 0, 0, 0, 0, 1, 1, 43, 3264, 0, 1, 0]]
/-- The table of numbers for reduction i at place j. -/
def c (i j : ℕ) : ℕ := if j < 48 then (place j).getD i 0 else ((calls i).getD ((j - 48) / 16) []).getD ((j - 48) % 16) 0

/-- At most 2^40 parties and 2^m messages, each of at most 2^30 bits. -/
def Within (G : Setup) (x : Caps) (m : ℕ) : Prop := G.n ≤ 2 ^ 40 ∧ x.M ≤ 2 ^ m ∧ x.B ≤ 2 ^ 30
/-- An example of prices in steps, which is not shown to be true of any setup, kit or sampler. The cap on κ
follows g: it allows a key generation of ML-KEM, on 514 bits, the price of 257 permutations (Witness/Prices). ML-KEM-1024 takes under 190 as a circuit of classical gates, read at the gates of a step as g is. As code of the machine it needs κ up to 2^16.3 at g = 2^13, which adds up to a bit there (estimated). A
permutation of 2^19.2 gates takes under 2^13 steps of 128 gates, and under 2^18 of four. -/
def Priced (e : ℕ) (y : Prices) : Prop := y.σ ≤ 2 ^ 20 ∧ y.κ ≤ 2 ^ e / 2 ∧ y.γ ≤ 2 ^ 24 ∧ y.g ≤ 2 ^ e ∧ y.ζ ≤ 2 ^ 24
/-- A query of kind j with strings of ℓ bits, of whose answer p permutations are read, has a circuit of n permutations at
g units each, and u units with addresses of 116 bits or u' with 124. These reach the room for 2^72 and 2^80 messages. -/
def Call (i j ℓ p u u' n : ℕ) : Prop := ∀ g, units (c i) 116 g j ℓ p = u + n * g ∧ units (c i) 124 g j ℓ p = u' + n * g
/-- Own steps with the prices free and at the example prices, upkeep, bits of text, and circuits. A string of n bytes
takes 8 n + 1 bits, and for G and Prf the length is the sum over the strings. H gives its whole answer at p = 2 and
ExpandA at p = 150. -/
def Rows : Prop :=
  (∀ G x y, ∀ m ∈ [64, 72, 80], Within G x m → ∀ i ∈ [0, 1, 2], spent x y (c i) G ≤
    2 ^ m * (2 ^ 54 + 2 ^ 23 * y.σ + 2 ^ 38 * y.κ + 2 ^ 23 * y.γ + 2 ^ 39 * y.g + 2 ^ 12 * y.ζ)) ∧
  (∀ G x y, ∀ m ∈ [64, 72, 80], Within G x m → ∀ r ∈ [(13, 1, 1), (18, 9, 5)], Priced r.1 y →
    spent x y (c 0) G ≤ r.2.1 * 2 ^ (m + 54) ∧ ∀ i ∈ [1, 2], spent x y (c i) G ≤ r.2.2 * 2 ^ (m + 54)) ∧
  (∀ x : Caps, ∀ m ∈ [64, 72, 80], x.M ≤ 2 ^ m → ∀ i ∈ [0, 1, 2], upkeep x (c i) < 2 ^ (m + 44)) ∧
  (∀ i ∈ [0, 1, 2], 5 * c i 0 < 2 ^ 36) ∧
  (Call 0 0 1088 1 5553 5553 2 ∧ Call 0 0 1088 2 8432 8432 3 ∧ Call 0 0 6657 1 16691 16691 7 ∧
    Call 0 0 6657 2 19570 19570 8 ∧ Call 0 1 257 1 49586 49586 2 ∧ Call 0 1 257 150 3911666 3911666 300 ∧
    Call 0 2 1088 1 3833 3833 2 ∧ Call 0 3 736 1 9722 9722 1 ∧ Call 0 3 1088 1 11130 11130 2 ∧
    Call 0 3 1088 10 40506 40506 13 ∧ Call 0 3 2176 1 15482 15482 3 ∧ Call 0 4 2176 1 10017 10017 3) ∧
  (Call 1 0 1088 1 6678 6678 2 ∧ Call 1 0 1088 2 120917 128597 3 ∧ Call 1 0 6657 1 949645 1015509 7 ∧
    Call 1 0 6657 2 1063884 1137428 8 ∧ Call 1 1 257 1 136139 136139 2 ∧ Call 1 1 257 150 4198475 4198475 300 ∧
    Call 1 2 1088 1 3833 3833 2 ∧ Call 1 3 736 1 310192 336616 1 ∧ Call 1 3 1088 1 354544 383784 2 ∧
    Call 1 3 1088 10 1529584 1637160 13 ∧ Call 1 3 2176 1 491632 529576 3 ∧ Call 1 4 2176 1 10017 10017 3) ∧
  (Call 2 0 1088 1 4474 4474 2 ∧ Call 2 0 1088 2 117934 125614 3 ∧ Call 2 0 6657 1 947441 1013305 7 ∧
    Call 2 0 6657 2 1060901 1134445 8 ∧ Call 2 1 257 1 136139 136139 2 ∧ Call 2 1 257 150 4198475 4198475 300 ∧
    Call 2 2 1088 1 3833 3833 2 ∧ Call 2 3 736 1 310192 336616 1 ∧ Call 2 3 1088 1 354544 383784 2 ∧
    Call 2 3 1088 10 1529584 1637160 13 ∧ Call 2 3 2176 1 491632 529576 3 ∧ Call 2 4 2176 1 10017 10017 3)
/-- The counted claims at these numbers, and the rows. -/
def Claims : Prop := Forgery.Claims c ∧ Rows
end MoulinMajority.Counted.Forgery.Numbers
