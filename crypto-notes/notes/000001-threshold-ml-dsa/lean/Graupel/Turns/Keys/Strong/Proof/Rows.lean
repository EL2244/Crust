import Graupel.Turns.Keys.Strong.Proof.RowsDealer
import Graupel.Turns.Keys.Strong.Proof.RowsIdeal
/-! # After key generation, the strong forms: the table becomes uniform, for both origins of the key -/
namespace Graupel.Turns.Keys.Strong
theorem rows : ∀ o, Rows o
  | .dealer => Uniform.Dealer.rows
  | .ideal => Uniform.Ideal.rows
end Graupel.Turns.Keys.Strong
