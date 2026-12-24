import Moulin.Proof.Chain.OnePlant
import Moulin.Proof.Chain.OneSplit
import Moulin.Proof.Chain.OneTest
open Common.Hop Moulin.Proof.OneKey
namespace Moulin.Proof.Chain

theorem splits (T : Tools) : Splits := OneKey.splits T
theorem tests (_ : Tools) : Tests := OneKey.tests
theorem plants (T : Tools) : Plants := OneKey.plants T
end Moulin.Proof.Chain
