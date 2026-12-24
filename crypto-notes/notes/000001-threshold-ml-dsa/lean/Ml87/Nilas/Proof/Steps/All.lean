import Ml87.Nilas.Proof.Steps.Top
import Ml87.Nilas.Proof.Steps.Splits
import Ml87.Nilas.Proof.Steps.Collides
import Ml87.Nilas.Proof.Steps.Early
import Ml87.Nilas.Proof.Steps.Guesses
import Ml87.Nilas.Proof.Steps.BoxCounts
import Ml87.Nilas.Proof.Steps.Core
import Ml87.Nilas.Proof.Steps.Late
import Ml87.ShortLived.Proof.VeiledTop
import Ml87.ShortLived.Main
import Ml87.Common.Hops.Main
-- A copy of `Nilas.Proof.Steps.All` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The bounds from all steps of the plan and the one-signer bounds -/
noncomputable section
namespace Nilas.Steps
open Common ShortLived

theorem toCores : ToCores :=
  toCores_of splits collides toEarly Veiled.veiling guesses Veiled.deferring fromLate boxCounts
theorem boundRules_all : BoundRules := boundRules_of toCores coreRules ShortLived.boundRules
theorem bound_all : Bound := bound_of toCores counts ShortLived.bound Hop.rulesMeet
end Nilas.Steps
