import Graupel.Proof.NoiseShapeKernel
import Graupel.Trace.Proof.Forms
/-! # Each step fits the table of forms -/
namespace Graupel.Trace
open Graupel.Proof.Noise.Shapes
set_option maxRecDepth 100000
theorem suited : ∀ E, suits E = true := all_of_worst (by decide +kernel)
end Graupel.Trace
