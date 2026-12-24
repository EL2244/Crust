import ExactSeeds.Proof.ReduceRun
import ExactSeeds.Proof.ReduceTrue
import ExactSeeds.Proof.ReduceOff
import ExactSeeds.Proof.ReduceEager
import ExactSeeds.Proof.ReduceSim
/-! # The protocol reduces to the online game -/
namespace ExactSeeds.Proof
open Reduce

theorem reduces : Protocol.Reduces :=
  reduces_of (trueStable_of orderly) (simStable_of orderly) (toTape_of orderly) (offTape_of orderly) (toEager_of orderly)
    (toSim_of orderly)
end ExactSeeds.Proof
