import Graupel.Adaptive.Keys.Proof.HiddenStandard
import Graupel.Adaptive.Keys.Proof.HiddenTop
/-! # The top theorems on Graupel under adaptive corruption in the form with hidden keys -/
namespace Graupel.Adaptive
theorem hidden_after_ideal_keygen : After.Hidden.AfterIdeal := After.Hidden.afterIdeal
theorem After.Hidden.from_standard : After.Hidden.FromStandard :=
  After.Hidden.fromStandard After.costs After.Hidden.afterIdeal
end Graupel.Adaptive
