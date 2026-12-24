import Quantum.Lift.Statement.OneOracle
import Quantum.Lift.Statement.Ranking
import Quantum.Lift.Statement.BallInverse
/-! # The private cells of the one-oracle reduction, read from a uniform number

A cell of TwoStep holds an answer of H that is uniform, or uniform among those whose first 48 bytes have a given label, or
uniform among those with a given challenge. Here each is a written map of one uniform number below M. The
number #Ball is Ranking.count 256 49, and a test of c ∈ Ball counts coefficients. No claim counts the steps of these maps. -/
noncomputable section
namespace Quantum.Cells
open Classical Common Common.Ladder Finset
/-- FIPS 204's two steps under the written ranking. -/
abbrev two : TwoStep Bytes Seed (Fin 208 → Fin 256) Out (Bytes × Vec 6 Fq) (Fin 256 → ℤ) := fips Ranking.nth
/-- The names of the cells. -/
abbrev Place := Bytes × Option (Fin 256 → ℤ)
/-- The n lowest digits of m in base 256. -/
def digits (n m : ℕ) : Fin n → Fin 256 := finFunctionFinEquiv.symm ⟨m % 256 ^ n, Nat.mod_lt _ (by positivity)⟩
/-- The number of 48-byte strings with the label c. They are the numbers index c + t #Ball below 256^48. -/
def slots (c : Fin 256 → ℤ) : ℕ := (256 ^ 48 - Ranking.index 256 49 c + #Ball - 1) / #Ball
def labelled (c : Fin 256 → ℤ) (m : ℕ) : Out :=
  two.split.symm (digits 48 (Ranking.index 256 49 c + #Ball * (m % slots c)), digits 208 (m / slots c))
/-- The value of a cell. -/
def read : Place → ℕ → Out
  | (_, none), m => digits 256 m
  | (x, some c), m => if c ∈ Ball then
      if x.length = 48 then (fun i => (BallInverse.bytes c (digits 256 m)).getD i 0) else labelled c m else digits 256 m
/-- ν' is ν with a foreign share ε, up to a share δ either way. By Mixed and Tilted this costs 8 D² ε + 2 D δ. -/
def Close {α : Type} (ν ν' : PMF α) (δ ε : ℝ) : Prop := ∃ μ : PMF α,
  (∀ a, (1 - ε) * (ν a).toReal ≤ (μ a).toReal) ∧ ∀ a, |(ν' a).toReal - (μ a).toReal| ≤ δ * (μ a).toReal
/-- Each reading is close to its cell. This has content for M far above 256^256. -/
def Reads : Prop := ∀ (M : ℕ) [NeZero M], 256 ^ 256 ≤ M → ∀ z,
  Close (two.cell z) ((unif (Fin M)).map fun m : Fin M => read z m.val) (256 ^ 256 / M) (1 / 2 ^ 400)
end Quantum.Cells
