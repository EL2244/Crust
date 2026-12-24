import Rime.Counted.Claim
/-! # Rime with counted reductions: the numbers, and what they come to

The claims of Rime.Counted.Claim hold at the table below. The proofs give its entries as upper bounds, most of them
rounded up. Rows evaluates the formulas at stated counts and example prices, and adds no premise. The rows on own
steps leave out the answers to marked queries, which the rows named Call and Ratio price by their circuits. No number
counts the adversary's run, the look-up in a step, the replies from below, or the text of the scheme, ML-KEM, F and
the sampler. No row sizes the terms 4 ε T, and nothing ties γ to ε. The lattice rows at 2^64 moves are set by the
example price γ = 2^24, which is not shown to be true. The ratios hold at 148,000 units for a permutation, a figure
with no source here, and grow as it falls. `Within` caps neither qG nor qRun, since the steps do not depend on them
and the bound does. -/
namespace Rime.Counted.Numbers
open Rime
variable (ρ : Row)
/-- A bound on the bytes of a stream of SHAKE256. -/
def long : ℕ := 100 + 4448 * ρ.n.choose (ρ.t - 1) + 32 * ρ.n + 192 * bits ρ.t * (ρ.K + 4)
/-- The permutations of such a stream. -/
def whole : ℕ := (8 * long ρ + 1087) / 1088
/-- u, then v for each of the K attempts of a request, and w where t = n, since a piece may then take 64 tries. -/
def grown (u v w : ℕ) : ℕ := u + v * ρ.K + if ρ.t < ρ.n then 0 else w
/-- The price of a classical query of SHAKE128 and then of SHAKE256, for problem i: steps, steps for each bit, tolls, and
tolls for each block. The lattice reductions read the digests of at most t - 1 coins. -/
def answers (i : ℕ) : List ℕ := let k := ρ.t - 1; let most := 600032 + (104 + 16 * k) * long ρ + 3020 * k
  match i with
  | 0 => [6, 2, 8, 1, 6, 2, whole ρ, 1] | 1 => [10782, 3, 8, 1, 32 + 8 * long ρ, 3, whole ρ, 1]
  | 2 => [10782, 3, 8, 1, 600032 + 104 * long ρ, 5, 5 + 2 * whole ρ, 1]
  | 3 => [13622, 7, 8, 1, most, 5, 5 + k + (2 + k) * whole ρ, 1] | _ => [13622, 7, 8, 1, most + 517000, 86, 5 + k + (2 + k) * whole ρ, 2]
/-- The entries at place j, for forgery, ML-KEM, F, MLWE and SelfTargetMSIS. Places that are not listed hold 0.
- 0: the length in symbols. 1: the bits of a value for the adversary. 3: calls of oracles for each query.
- 4 to 7: bits that the copies of tables hold, more for each of N + 1 moves, bits that a move writes beside them, and
bits for each attempt.
- 8 to 16, once; 20 to 28, for each of N + 2 moves; 36 to 44, for each try of an attempt: steps, then uses of γ, κ₀,
κ₁, κ₂, μ, ψ, g and ζ. For F the factor of ζ counts blocks and not requests.
- 30 to 32: steps, tolls of a bit, and steps for each further bit, for each bit of B and each move.
- 33 to 35: steps, tolls g, and tolls of a bit for each of lam bits, for each of the b calls of the scheme and each
move.
- 54 to 57, in Printed: steps and tolls g for each counted query, and steps and tolls of a bit for each of Λ bits. -/
def place (j : ℕ) : List ℕ := let each (f : List ℕ → ℕ) := (List.range 5).map fun i => f (answers ρ i); let u := grown ρ
  match j with
  | 0 => [28 * 2 ^ 20, 96 * 2 ^ 20, 97 * 2 ^ 20, 257 * 2 ^ 20, 182 * 2 ^ 20]
  | 1 => [2 ^ 24, 2 ^ 24, 2 ^ 24, 2 ^ 24, 2 ^ 24]
  | 3 => [1, 1, 2, ρ.t + 1, ρ.t + 1]
  | 4 => [0, 2, 7, 13, 13]
  | 5 => [0, 0, 217 * 2 ^ 20, 223 * 2 ^ 20, 223 * 2 ^ 20]
  | 6 => [0, 2, 7, 13, 13]
  | 7 => [0, 0, 0, 278608, 69652]
  | 10 => [5, 5, 5, 5, 5]
  | 20 => [u (81 * 2 ^ 28) (128 * 2 ^ 23) (66 * 2 ^ 30), u (70 * 2 ^ 32) (79 * 2 ^ 27) (106 * 2 ^ 32), u (112 * 2 ^ 30) (71 * 2 ^ 27) (66 * 2 ^ 33),
      u (95 * 2 ^ 32) (117 * 2 ^ 26) (65 * 2 ^ 31), u (95 * 2 ^ 32) (117 * 2 ^ 26) (65 * 2 ^ 31)]
  | 23 => [1, 1, 1, 1, 1]
  | 24 => [5, 5, 5, 5, 5]
  | 25 => [14, 460, 244, 244, 244]
  | 26 => [u 0 888 16128, u 0 7104 129024, u 0 12544 123904, u 0 4064 23808, u 0 4064 23808]
  | 27 => [u 480 20 73, u 3424 254 0, u 1952 156 1520, u 4544 132 800, u 4544 132 800].map (whole ρ * ·)
  | 28 => [1, 108, u 984 5440 99328, 0, 0]
  | 30 => [1386, 1854, 1862, 1900, 1907]
  | 31 => [10, 13, 13, 13, 14]
  | 33 => each fun l => 6 * l.getD 4 0 + 2600
  | 34 => each fun l => 6 * l.getD 6 0 + 6
  | 35 => [17, 29, 41, 53, 533]
  | 36 => [0, 0, 0, 763000000, 630000000]
  | 37 => [0, 0, 0, 2816, 2816]
  | 43 => [0, 0, 0, 9 * whole ρ + 275, 104]
  | 54 => each fun l => max (l.getD 0 0) (l.getD 4 0) + 2
  | 55 => each fun l => l.getD 6 0
  | 56 => [60, 61, 63, 65, 144]
  | 57 => [1, 1, 1, 1, 2]
  | _ => []
/-- The first four numbers of units, and then the tiers. A tier gives the bits at which it starts; its units, units for
each bit of an address and for each pair of such bits, and permutations; and the same three for each further
permutation that is read, without the pairs. The tiers start at the lengths of the strings at which a reduction reads
a table: coins and piece keys (186 bytes), deals (from 196), commitments and images (202), the input of ρ (144 + 32 n)
and written points (832). The last tier of SelfTargetMSIS tests the values of a public record. -/
def tiers (i j : ℕ) : List ℕ × List (List ℕ) := let n := ρ.n; let k := ρ.t - 1; let rho := 8 * (144 + 32 * n) + 1
  let cm := [1617, 6200 * n + 11900, 1533, 2, 0, 2176 * n + 6528, 1088, 0]
  let toss := [rho, 15200 * n + 11300 + 11700 * k, 0, 0, max 1 (n - 2) + 2 * k, 3264, 0, 0]
  match i, j with
  | 0, _ => ([2, 0, 1, 5], [[0, 1366, 0, 0, 1, 1344, 0, 1]])
  | 1, 1 => ([2, 0, 1, 0], [[0, 1132, 0, 0, 1, 1088, 0, 1]])
  | 1, _ | 2, 0 => ([2, 0, 1, 0], [[0, 1382, 0, 0, 1, 1344, 0, 1]])
  | _, 0 => ([3, 0, 1, 0], [[0, 45622, 0, 0, 1, 41664, 0, 1]])
  | 2, _ => ([3, 0, 1, 0], [[0, 10812, 0, 0, 1, 3264, 0, 1], [1489, 18200, 523, 2, 1, 6528, 0, 1], [1569, 5500 * n - 2800, 0, 0, 1, 0, 0, 0],
      [1617, 3600 * n + 2200, 0, 0, 0, 3264, 0, 0], [rho, 3400 * n + 7600, 0, 0, n / 5, 2176, 0, 0]])
  | 3, _ => ([3, 0, 1, 0], [[0, 15812, 0, 0, 1, 3264, 0, 1], [1489, 18200, 523, 2, 1, 6528, 0, 1], [1569, 5500 * n - 2800, 0, 0, 1, 0, 0, 0],
      cm, toss, [6657, 34800, 8716, 2, 0, 2176, 0, 0]])
  | _, _ => ([8, 1, 2, 0], [[0, 77812, 0, 0, 2, 7616, 0, 2], [1489, 5500 * n + 15300, 523, 2, 2, 6528, 0, 1], cm, toss,
      [6657, 32500, 8716, 2, 0, 0, 0, 0], [8 * (168 + 32 * n * (n + 1) + 4416 * n.choose k) + 1, 2250000, 0, 0, 0, 0, 0, 0]])
/-- The entry for problem i at place j. Places 46 to 53 hold answers, and places from 60 on the tiers. -/
def table (i j : ℕ) : ℕ := if 46 ≤ j ∧ j < 54 then (answers ρ i).getD (j - 46) 0 else if j < 60 then (place ρ j).getD i 0 else
  let s := tiers ρ i ((j - 60) / 80); let m := (j - 60) % 80
  if m < 4 then s.1.getD m 0 else (s.2.getD ((m - 4) / 12) []).getD ([0, 8, 1, 8, 2, 8, 3, 4, 5, 6, 7, 8].getD ((m - 4) % 12) 8) 0

variable (x : Caps) (y : Prices)
/-- Example counts: 2^m moves, 2^64 sessions for a group, and caps on bits, tries and calls of the scheme. The cap on bits
holds each request to reveal with a context and a message of 2^16 bytes together (Witness.request_bits). -/
def Within (m : ℕ) : Prop := x.N ≤ 2 ^ m ∧ x.W.qS ≤ 2 ^ 64 ∧ x.tries < 2 ^ 9 ∧ x.B ≤ 2 ^ 23 ∧ x.b ≤ 2 ^ 14 ∧ x.lam ≤ 2 ^ 15
/-- Example prices, with a permutation and a block of F at 2^e steps at most. At e = 13 a step is worth 72 gates. They are
not shown to be true of any scheme. -/
def Priced (e : ℕ) : Prop :=
  y.γ ≤ 2 ^ 24 ∧ y.κ₀ ≤ 2 ^ 32 ∧ y.κ₁ ≤ 2 ^ 40 ∧ y.κ₂ ≤ 2 ^ 32 ∧ y.μ ≤ 2 ^ 28 ∧ y.ψ ≤ 2 ^ e ∧ y.g ≤ 2 ^ e ∧ y.ζ ≤ 2 ^ 20
/-- The own steps in Printed at 2^h queries and Λ = 2^(h + 13). They bound those in Unforgeable, and in Printed up to
these counts. -/
def most (h : ℕ) (c : ℕ → ℕ) : ℕ := ownSteps x y c + 2 ^ h * (c 54 + c 55 * y.g) + 2 ^ (h + 13) * (c 56 + c 57 * (y.g / 1088 + 1))
/-- A query of kind j on n bytes, of whose answer p permutations are read, has a circuit of u units and m permutations,
with addresses of 100 bits. -/
def Call (i j n p u m : ℕ) : Prop := ∀ g, units (table ρ i) 100 g j (8 * n + 1) p = u + m * g
/-- With 148,000 units for a permutation, a query of kind j on n bytes costs the adversary and the reduction together at
most k tenths of what it costs the adversary, at each part read and each n under 2^28. This holds where the adversary
pays each block at each query. A block has 168 bytes for SHAKE128 and 136 for SHAKE256. -/
def Ratio (i j k : ℕ) : Prop := ∀ n < 2 ^ 28, ∀ p,
  20 * units (table ρ i) 100 148000 j (8 * n + 1) p ≤ (k - 10) * 148000 * (n / (if j = 0 then 168 else 136) + max 1 p)
/-- Own steps with the prices free; room and upkeep; own steps at example prices, with an exponent for each problem; bits
of text; circuits at all rows and at the rows 2 of 3 and 4 of 5; and ratios. The last list gives t, n and the ratios
on SHAKE256 for MLWE and SelfTargetMSIS. -/
def Rows : Prop :=
  (∀ x y, x.ρ ∈ Rime.rows → (∀ m ∈ [64, 72], Within x m → (∀ i < 5, ownSteps x y (table x.ρ i) ≤ 5 * y.κ₀ +
      (2 ^ m + 2) * (2 ^ 44 + y.κ₁ + 5 * y.κ₂ + 2 ^ 9 * y.μ + 2 ^ 22 * y.ψ + 2 ^ 32 * y.g + 2 ^ 21 * y.ζ) +
      if i < 3 then 0 else 2 ^ 80 * (2 ^ 31 + 2 ^ 13 * y.γ + 2 ^ 17 * y.g)) ∧
      ∀ i < 5, room x (table x.ρ i) < 2 ^ 100 ∧ upkeep x (table x.ρ i) < 2 ^ (m + 29)) ∧
    ∀ r ∈ [(64, 13, 64, [107, 108, 109, 117, 117]), (64, 20, 64, [113, 114, 115, 118, 118]), (72, 13, 81, [115, 116, 117, 118, 118]),
        (72, 20, 81, [121, 122, 123, 124, 124]), (72, 13, 128, [154, 154, 156, 157, 157]), (72, 20, 128, [161, 161, 162, 163, 163])],
      Within x r.1 → Priced y r.2.1 → ∀ i < 5, most x y r.2.2.1 (table x.ρ i) ≤ 2 ^ r.2.2.2.getD i 0) ∧
  (∀ ρ ∈ Rime.rows, ∀ i < 5, 5 * table ρ i 0 < 2 ^ 31) ∧
  (∀ ρ ∈ Rime.rows, Call ρ 0 0 34 1 1912 1 ∧ Call ρ 0 1 135 1 3528 1 ∧ Call ρ 0 1 832 2 16024 8 ∧ Call ρ 1 0 34 8 11336 8 ∧
    Call ρ 1 1 135 1 3294 1 ∧ Call ρ 2 1 135 1 14055 1 ∧ Call ρ 3 0 34 1 46441 1 ∧ Call ρ 3 0 34 8 338089 8 ∧
    Call ρ 3 1 135 1 19055 1 ∧ Call ρ 4 1 135 1 98351 2) ∧
  (∀ ρ ∈ Rime.rows, ρ.n = 3 ∧ ρ.t = 2 → Call ρ 2 1 271 1 152319 4 ∧ Call ρ 3 1 202 1 328663 4 ∧ Call ρ 3 1 271 1 398919 7 ∧
    Call ρ 3 1 832 2 1475871 14 ∧ Call ρ 4 1 271 1 497692 9 ∧ Call ρ 4 1 832 2 1657473 22 ∧ Call ρ 4 1 65536 1 18308504 969) ∧
  (∀ ρ ∈ Rime.rows, ρ.n = 5 ∧ ρ.t = 4 → Call ρ 2 1 407 1 180583 6 ∧ Call ρ 3 1 202 1 352063 4 ∧ Call ρ 3 1 407 1 479383 14 ∧
    Call ρ 3 1 832 2 1557423 20 ∧ Call ρ 4 1 407 1 596652 17 ∧ Call ρ 4 1 832 2 1739025 28 ∧ Call ρ 4 1 65536 1 18385704 975) ∧
  (∀ ρ ∈ Rime.rows, (∀ i < 3, Ratio ρ i 0 51) ∧ Ratio ρ 3 0 57 ∧ Ratio ρ 4 0 57 ∧ Ratio ρ 0 1 31 ∧ Ratio ρ 1 1 31 ∧ Ratio ρ 2 1 61) ∧
  ∀ ρ ∈ Rime.rows, ∀ r ∈ [(2, 2, 106, 132), (2, 3, 107, 134), (2, 4, 90, 115), (2, 5, 98, 123), (3, 3, 128, 155), (3, 4, 104, 129),
      (3, 5, 112, 137), (4, 4, 118, 143), (4, 5, 125, 151), (5, 5, 139, 165)],
    ρ.t = r.1 ∧ ρ.n = r.2.1 → Ratio ρ 3 1 r.2.2.1 ∧ Ratio ρ 4 1 r.2.2.2
/-- The counted claims at these numbers, and the rows. -/
def Claims : Prop := Counted.Claims table ∧ Rows
end Rime.Counted.Numbers
