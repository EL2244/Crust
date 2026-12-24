import Graupel.Proof.NoiseShapeKernel
import Graupel.Trace.Proof.Forms
/-! # The table of forms agrees with the list, and the outputs have the final shape -/
namespace Graupel.Trace
open Graupel.Proof.Noise.Shapes
set_option maxRecDepth 100000
theorem agreed : ∀ E, agrees E = true := all_of_worst (by decide +kernel)
end Graupel.Trace
