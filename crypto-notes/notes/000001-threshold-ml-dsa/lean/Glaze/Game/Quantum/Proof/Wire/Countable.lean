import Glaze.Game.Quantum.Proof.Wire.Plan
/-! # The values of tosses and the matrices of seeds are countable -/
namespace Glaze.Game.Quantum.Tossing
open Moulin.Engine (Setup)
open MoulinUnaided.EngineWire (Suite)
instance countable_ring : Countable Moulin.Engine.O :=
  (AdjoinRoot.powerBasis' (Moulin.Engine.cyc_monic (n := 16384) (by omega))).basis.equivFun.injective.countable
instance countable_value {G : Setup} (Φ : Suite G) : Countable Φ.plan.V := inferInstanceAs (Countable (Moulin.Engine.Coins G × Moulin.Engine.Coin))
instance countable_matrices {G : Setup} (Φ : Suite G) : Countable Φ.plan.U := inferInstanceAs (Countable MoulinUnaided.EngineWire.Matrices)
end Glaze.Game.Quantum.Tossing
