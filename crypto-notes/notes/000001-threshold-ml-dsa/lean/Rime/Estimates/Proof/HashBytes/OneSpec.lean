import Rime.Estimates.Model.Signing
/-! # Suites 7 and 11: sizes under which inputs of the hash stay apart -/
noncomputable section
namespace Rime.Estimates.Encoding
open Function Shared.Games
variable {ρ : Row} {W : World ρ.n}
/-- At the input challenges, each listed value c~ has 48 bytes. The other inputs of a session have no condition. -/
def SizedFlags : Masked.Point ρ W → Prop | .challenges _ cts => ∀ k, (cts k).length = 48 | _ => True
def barred : List ℕ := [128, 832, 1088, 1600, 1952, 2592]
end Rime.Estimates.Encoding
