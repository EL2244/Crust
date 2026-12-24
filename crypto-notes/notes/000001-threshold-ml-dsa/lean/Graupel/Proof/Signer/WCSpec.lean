import Common.Laws
import Shared.Gauss.Lemmas.GadgetFreshGraupel
import Shared.Gauss.Lemmas.MaskShamirGraupel
import Moulin.Statement.Field
noncomputable section
namespace Graupel.Proof.Signer.W.Chain
open Classical Finset Function Common
open MeasureTheory
open scoped ENNReal

def mix {Y β : Type} [MeasurableSpace Y] [Inhabited β] (ν : Measure Y) (K : Y → PMF β) : PMF β :=
  if h : ∑' b, ∫⁻ y, K y b ∂ν = 1 then ⟨fun b => ∫⁻ y, K y b ∂ν, h ▸ ENNReal.summable.hasSum⟩ else pure default

def eCell : ℝ := 1 / 2 ^ 5360

end Graupel.Proof.Signer.W.Chain
