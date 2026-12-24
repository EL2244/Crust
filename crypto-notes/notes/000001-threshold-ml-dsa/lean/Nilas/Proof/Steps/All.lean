import Nilas.Proof.Steps.Top
import Nilas.Proof.Steps.Splits
import Nilas.Proof.Steps.Collides
import Nilas.Proof.Steps.Early
import Nilas.Proof.Steps.Guesses
import Nilas.Proof.Steps.BoxCounts
import Nilas.Proof.Steps.Core
import Nilas.Proof.Steps.Late
import ShortLived.Proof.VeiledTop
import ShortLived.Main
import Common.Hops.Main
/-! # The bounds from all steps of the plan and the one-signer bounds -/
noncomputable section
namespace Nilas.Steps
open Common ShortLived

theorem toCores : ToCores :=
  toCores_of splits collides toEarly Veiled.veiling guesses Veiled.deferring fromLate boxCounts
theorem boundRules_all : BoundRules := boundRules_of toCores coreRules ShortLived.boundRules
theorem bound_all : Bound := bound_of toCores counts ShortLived.bound Hop.rulesMeet
end Nilas.Steps
