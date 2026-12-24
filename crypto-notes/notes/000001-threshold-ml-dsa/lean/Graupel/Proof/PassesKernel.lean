import Graupel.Proof.NoiseShapeKernel
import Graupel.Proof.PassesMarks
noncomputable section
namespace Graupel.Proof.Passes
set_option maxRecDepth 100000

theorem marked_all : ∀ E, marked E = true := Noise.Shapes.all_of_worst (by decide +kernel)
end Graupel.Proof.Passes
