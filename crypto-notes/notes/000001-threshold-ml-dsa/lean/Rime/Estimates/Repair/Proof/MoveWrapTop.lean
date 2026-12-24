import Rime.Estimates.Repair.Proof.MoveWrapPadTop
noncomputable section
namespace Rime.Estimates.Repair.Moves
variable [M : Caps]
theorem wraps (tl : Tools) : Wraps := fun G T c C' ld w A v N fit hv hN =>
  ⟨wraps_two tl G T c C' ld w A v N fit hv hN, Wrap.wraps_three tl G T c C' ld w A v N fit hv hN⟩
end Rime.Estimates.Repair.Moves
