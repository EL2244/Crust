import Graupel.Moves.Witness.Branches
import Graupel.Moves.Witness.Delivery
import Graupel.Moves.Witness.Forms
import Graupel.Moves.Witness.Limit
import Graupel.Moves.Witness.Release
import Graupel.Moves.Witness.Retry
import Graupel.Moves.Witness.SingleTop
/-! # Graupel under adaptive corruption across resharing: the ties, witnesses and controls of the game -/
namespace Graupel.Reshare.Moves.Control
theorem ties : Ties := ⟨stores, lines, forms, later, weaker⟩
theorem witnesses : Witnesses := ⟨moved, won, counts, branches, retried, entered, early', shows, met⟩
theorem controls : Controls := ⟨steals, places, needs, undealt, outer, unheld, aborts, enters⟩
end Graupel.Reshare.Moves.Control
