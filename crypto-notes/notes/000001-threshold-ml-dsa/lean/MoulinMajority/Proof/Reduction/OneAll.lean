import MoulinMajority.Proof.Reduction.OnePlant
import MoulinMajority.Proof.Reduction.OneSplit
import MoulinMajority.Proof.Reduction.OneTest
open Common.Hop MoulinMajority.OnBytes
namespace MoulinMajority.Reduction
open Moulin.Proof Moulin.Proof.Chain

theorem splits (T : Tools) : Splits := OnBytes.splits T
theorem tests (_ : Tools) : Tests := OnBytes.tests
theorem plants (T : Tools) : Plants := OnBytes.plants T
end MoulinMajority.Reduction
