import Graupel.Turns.Keys.Proof.Tokens.RowsDealer
import Graupel.Turns.Keys.Proof.Tokens.RowsIdeal
/-! # After key generation, Graupel with tokens: the table becomes uniform, for both origins of the key -/
namespace Graupel.Turns.Keys.WithTokens
theorem rows : ∀ o, Rows o
  | .dealer => Uniform.Dealer.rows
  | .ideal => Uniform.Ideal.rows
end Graupel.Turns.Keys.WithTokens
