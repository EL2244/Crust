import MoulinMajority.Model.Bytes.MixedQueries
/-! # The terms for hash functions in the combined claims at each depth

All hash functions and the PRF are random oracles. The adversary makes q calls in superposition in d layers and h classical
calls, which do not count in d, and n stands for the calls of honest parties and of the reduction. Depth and calls count oracle
calls and not gates.

The values at x = 0 are the hash terms alone. In the quantum clause their root adds to the root of the further terms x (Split).
They are no levels of security, since x holds the advantages against MLWE, SelfTargetMSIS and ML-KEM, which no theorem bounds. The generic search on the challenge of ML-DSA-65
puts the advantage against SelfTargetMSIS near 4 d q / 2^225 and h / 2^225 for one key (an estimate), about 2^29 times the
first hash term. With that estimate a claim says nothing from about d q = 2^223 or h = 2^225 for one key, and 2^200 or 2^202 for
2^23 keys. The solvers make four calls for each quantum call of the adversary, which raises the quantum estimate 16 times, and
lattice attacks add to x as well. Against ML-DSA-65 these attacks lead up to a depth of about 2^52, or 2^50 at the solvers' calls. By the linear rule in
security/margins.md, a heuristic that counts gates, they give about 2^-42 for one key and 2^-19 for 2^23 keys at 2^128 quantum calls, void from about 2^170 and
2^147 calls at each depth, and 2^-57 and 2^-34 at 2^128 classical calls. At the solvers' calls the quantum figures are four times larger, and their voids come 2
bits sooner. -/
noncomputable section
namespace MoulinMajority.AnyDepth

/-- The count of own calls that the hash terms use for M messages. It does not count the calls of the solvers. -/
def own (M : ℕ) : ℕ := 2 ^ 25 * (M + 2) ^ 2 + 2 ^ 51 * (M + 2)
/-- The search in superposition for a secret of 32 bytes, for one of n values of 64 bytes, and for a value that is drawn later. -/
def searched (q d h n : ℝ) : ℝ := 4 * √(d * q / 2 ^ 256) + 6 * √(2 * d * q * n / 2 ^ 512) + √((2 * q + (2 * h + n)) / 2 ^ 512)
/-- A secret of 32 bytes met by a classical call, guessed or equal values of 64 bytes, and an answer on which SampleInBall or a
draw runs out. -/
def guessed (q d h n : ℝ) : ℝ := (4 * h + 5 * n) / 2 ^ 256 + 11 * Mix.price (3 * q) (3 * d) (2 * h + n) (1 / 2 ^ 512) +
  2 * (√((2 * h + n) / 2 ^ 310) + 2 * √(2 * d * q / 2 ^ 310)) ^ 2
/-- The bound for q calls in superposition in d layers, h classical calls, n own calls and the further terms x. -/
def bound (q d h n x : ℝ) : ℝ := (searched q d h n + √(x + guessed q d h n)) ^ 2
/-- The root of the bound is at most the root of the further terms plus the root of the hash terms. -/
def Split : Prop := ∀ q d h n x : ℝ, 0 ≤ q → 0 ≤ h → 0 ≤ n → 0 ≤ x → bound q d h n x ≤ (√x + √(bound q d h n 0)) ^ 2
/-- The hash terms alone at 2^64 messages: at 2^128 calls of each kind in depths 2^40, 2^64 and 2^96, and for q up to 2^160, d q up
to 2^190 and 2^189 classical calls. The last line is NIST's category 3 at 2^21 gates and depth 2^10 for a quantum call and 2^18
gates for a classical one. -/
def QuantumValues : Prop := let n : ℝ := own (2 ^ 64)
  bound (2 ^ 128) (2 ^ 40) (2 ^ 128) n 0 ≤ 1.01 / 2 ^ 84 ∧ bound (2 ^ 128) (2 ^ 64) (2 ^ 128) n 0 ≤ 1.01 / 2 ^ 60 ∧
  bound (2 ^ 128) (2 ^ 96) (2 ^ 128) n 0 ≤ 1.01 / 2 ^ 28 ∧ ∀ q d : ℝ, 0 ≤ q → q ≤ 2 ^ 160 → 0 ≤ d → d * q ≤ 2 ^ 190 → bound q d (2 ^ 189) n 0 ≤ 1 / 2 ^ 61
/-- At the same points the bound is at most 1.001 x once x reaches 2^-54, 2^-30 or 2^-32. These lie just above the estimate for
SelfTargetMSIS with one key at the adversary's own counts. In depth 2^96 that estimate passes 1. -/
def BesideSearch : Prop := ∀ x : ℝ, let n : ℝ := own (2 ^ 64)
  (1 / 2 ^ 54 ≤ x → bound (2 ^ 128) (2 ^ 40) (2 ^ 128) n x ≤ 1.001 * x) ∧ (1 / 2 ^ 30 ≤ x → bound (2 ^ 128) (2 ^ 64) (2 ^ 128) n x ≤ 1.001 * x) ∧
  ∀ q d : ℝ, 0 ≤ q → q ≤ 2 ^ 160 → 0 ≤ d → d * q ≤ 2 ^ 190 → 1 / 2 ^ 32 ≤ x → bound q d (2 ^ 189) n x ≤ 1.001 * x
/-- The hash terms for classical adversaries: with 2^128 calls at 2^40, 2^64, 2^73 and 2^90 messages, and with 2^189 calls. -/
def ClassicalValues : Prop := guessed 0 0 (2 ^ 128) (own (2 ^ 40)) ≤ 1.01 / 2 ^ 126 ∧ guessed 0 0 (2 ^ 128) (own (2 ^ 64)) ≤ 1.26 / 2 ^ 101 ∧
  guessed 0 0 (2 ^ 128) (own (2 ^ 73)) ≤ 1.26 / 2 ^ 83 ∧ guessed 0 0 (2 ^ 128) (own (2 ^ 90)) ≤ 1.26 / 2 ^ 49 ∧
  guessed 0 0 (2 ^ 189) (own (2 ^ 64)) ≤ 1.01 / 2 ^ 65
/-- The hash terms alone reach 1 once d q reaches 2^252. Collisions do so earlier in few layers, at q = 2^249 in one. -/
def VoidRange : Prop := ∀ q d h n x : ℝ, 2 ^ 252 ≤ d * q → 1 ≤ bound q d h n x
end MoulinMajority.AnyDepth
