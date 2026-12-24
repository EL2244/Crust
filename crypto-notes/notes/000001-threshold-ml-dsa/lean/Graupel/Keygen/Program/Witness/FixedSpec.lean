import Graupel.Keygen.Program.Statement.Fixed
import Graupel.Keygen.Program.Witness.Spec
/-! # The network with no dealing can be played -/
noncomputable section
namespace Graupel.Keygen.Program.Witness
open Finset MoulinUnaided.EngineWire

/-- The relay makes the task that deals nothing pass with true rows on the fixed matrices, under any PRF, hash and encoding, and
it meets the same caps. The chance is shown to be positive and no more, on a path where all matrices are 0. -/
def RelayedFixed : Prop := ∀ T N C R n (Γ : Suite (setup T N C R)) (Φ : Wider Γ), Sized T N C → N ≤ n →
  let A := relay Φ n ⟨.batch univ 0 0 4⟩
  0 < Fixed.wholeChance Φ (rules T N C R n) ⟨0, 0⟩ ((rest noted T N C R).after layout) A ∧
    (22 * N + 1 ≤ R → Asks A (22 * N + 1) (N * (21 * N + 25)))
end Graupel.Keygen.Program.Witness
