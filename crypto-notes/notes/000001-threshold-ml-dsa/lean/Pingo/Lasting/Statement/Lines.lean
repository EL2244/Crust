import Pingo.Coin.Statement.Rows

/-! # Pingo with another level and chain

A row of this file keeps the key, the sizes, the widths and `B` of a line of Table 5 of proofs/pingo.md. Only the level `Λ` and the
chain `n_E` change, and the window and the last case of the coin follow from them. -/
namespace Pingo.Lasting
open Pingo.Coin

/-- A pair of level and chain, as `100 Λ` and `n_E`, with the window `[v₀, v₁)` written out. -/
structure Level where (level2 nE v0 v1 : ℕ)

/-- The line `b` with the pair `p`. -/
def moved (b : Row) (p : Level) : Row :=
  { b with level2 := p.level2, nE := p.nE, v0 := p.v0, v1 := p.v1, far := 256 * ((p.v0 + p.v1 + 8192) / 512) }

/-- The row is a line of Table 5 of proofs/pingo.md with some pair, its derived numbers are the values of their formulas, and it lies in
the ranges that the lemmas read. The sixteen rows of that table are such rows. -/
def OnLine (ρ : Row) : Prop := (∃ b ∈ rows, ∃ p, ρ = moved b p) ∧ ρ.Values ∧ ρ.Sizes

end Pingo.Lasting
