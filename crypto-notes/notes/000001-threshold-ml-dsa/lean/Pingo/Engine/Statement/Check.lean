import Common.Dist

/-! # Pingo's engine: the levels of the check

The check of the circuit starts from a claim `⟨X, Y⟩ = Z` on two vectors and an element. A *level* cuts the vectors into at
most eight blocks, reads them as the values of two polynomials at the first nodes, shows the inner product of these
polynomials at further nodes, and folds the claim at a random point. This file holds the plan of the levels and the step of
one level, as functions over a field. A signer runs them on its points, and the proof reads them on values. -/
noncomputable section
namespace Pingo.Engine
open Finset

/-- The number of levels for vectors with `n` entries: the least `lv` with `8^lv ≥ n`. -/
def levels (n : ℕ) : ℕ := Nat.clog 8 n

/-- The length of a block at level `i`, for `i` from 1 on. It is also the length of the vectors after that level. -/
def span (n i : ℕ) : ℕ := 8 ^ (levels n - i)

/-- The number of blocks `b_i` at level `i`: `⌈n / 8^(lv - 1)⌉` at the first level, and eight at the others. -/
def blocks (n i : ℕ) : ℕ := if i = 1 then (n + span n 1 - 1) / span n 1 else 8

/-- The length of the vectors after `i` levels. -/
def size (n i : ℕ) : ℕ := if i = 0 then n else span n i

variable {F : Type} [Field F]

/-- The two vectors and the element of a claim `⟨X, Y⟩ = Z`. The vectors are zero past their length. -/
structure Triple (F : Type) where
  X : ℕ → F
  Y : ℕ → F
  Z : F

/-- The inner product of the first `n` entries. -/
def inner (n : ℕ) (X Y : ℕ → F) : F := ∑ i ∈ range n, X i * Y i

/-- The weight of node `m` in interpolation at `z` from the first `b` nodes. -/
def lag (ν : ℕ → F) (b m : ℕ) (z : F) : F := ∏ k ∈ (range b).erase m, (z - ν k) / (ν m - ν k)

/-- `X(z)`, for the polynomial of degree under `b` whose value at node `m` is block `m`, of length `B`. -/
def fold (ν : ℕ → F) (b B : ℕ) (X : ℕ → F) (z : F) : ℕ → F :=
  fun k => if k < B then ∑ m ∈ range b, lag ν b m z * X (m * B + k) else 0

/-- `Ψ(z) = ⟨X(z), Y(z)⟩`. -/
def Triple.psi (ν : ℕ → F) (b B : ℕ) (c : Triple F) (z : F) : F := inner B (fold ν b B c.X z) (fold ν b B c.Y z)

/-- `Ψ'` at node `m`: the shown value `s m` from node 1 on, and at node 0 the value that makes the first `b` nodes sum to `Z`
in characteristic 2. -/
def Triple.told (b : ℕ) (c : Triple F) (s : ℕ → F) (m : ℕ) : F := if m = 0 then c.Z + ∑ k ∈ Ico 1 b, s k else s m

/-- The claim after a level with the shown values `s` and the coin `z`: `X(z)`, `Y(z)` and `Ψ'(z)`, for the `Ψ'` of degree
`2b - 2` through the values at the first `2b - 1` nodes. -/
def Triple.next (ν : ℕ → F) (b B : ℕ) (c : Triple F) (s : ℕ → F) (z : F) : Triple F :=
  ⟨fold ν b B c.X z, fold ν b B c.Y z, ∑ m ∈ range (2 * b - 1), lag ν (2 * b - 1) m z * c.told b s m⟩

/-- `Δ = γ (X + x) + x Y + Z`, for a claim on single elements, the reply `x` to Open and its coin `γ`. -/
def Triple.delta (c : Triple F) (x γ : F) : F := γ * (c.X 0 + x) + x * c.Y 0 + c.Z

/-- The element is one of the fifteen nodes. -/
def IsNode (ν : ℕ → F) (z : F) : Prop := ∃ m < 15, ν m = z

end Pingo.Engine
