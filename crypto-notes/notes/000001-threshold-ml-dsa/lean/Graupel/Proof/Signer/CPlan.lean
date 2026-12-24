import Mathlib
noncomputable section
namespace Graupel.Proof.Signer.Chain
open Classical Finset Function MeasureTheory

def mix {Y β : Type} [MeasurableSpace Y] [Inhabited β] (ν : Measure Y) (K : Y → PMF β) : PMF β :=
  if h : ∑' b, ∫⁻ y, K y b ∂ν = 1 then ⟨fun b => ∫⁻ y, K y b ∂ν, h ▸ ENNReal.summable.hasSum⟩ else pure default

end Graupel.Proof.Signer.Chain
