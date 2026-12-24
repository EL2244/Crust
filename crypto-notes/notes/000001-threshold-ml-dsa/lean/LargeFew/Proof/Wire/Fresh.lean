import LargeFew.Proof.Wire.Fresh.Guards

/-! # Rows, pads and what a batch draws for a kit -/
namespace LargeFew.Wire
open Fresh

theorem stepFresh : StepFresh := fun _ _ _ C' _ _ _ ok fr => win_le fun g =>
  (real_le g C' fr).trans <| (padded_le g C' ok fr).trans <| (streams_le g ok fr).trans <| (late_le g ok fr).trans <| (guards_le g ok fr).trans <|
    (keys_le g fr).trans (le_fresh g fr)

end LargeFew.Wire
