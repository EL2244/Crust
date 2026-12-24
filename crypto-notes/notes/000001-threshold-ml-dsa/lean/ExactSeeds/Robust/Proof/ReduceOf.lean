import ExactSeeds.Robust.Proof.ReduceRun
import ExactSeeds.Proof.Reduce
/-! # The protocol reduces to the online game, from the facts on the bookkeeping -/
namespace ExactSeeds.Robust.Proof
open ExactSeeds.Proof.Reduce (orderly trueStable_of simStable_of toTape_of offTape_of toEager_of toSim_of)

theorem reduces_of (rules : Rules) (grows : Grows) : Reduces :=
  Reduce.reduces_from rules grows (trueStable_of orderly) (simStable_of orderly) (toTape_of orderly) (offTape_of orderly)
    (toEager_of orderly) (toSim_of orderly)
end ExactSeeds.Robust.Proof
