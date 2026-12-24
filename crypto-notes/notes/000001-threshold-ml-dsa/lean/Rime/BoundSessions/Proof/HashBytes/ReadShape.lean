import Rime.BoundSessions.Proof.HashBytes.Plan
import Rime.Proof.HashBytes.ReadShape
namespace Rime.BoundSessions.Whole
export Rime.Whole (Packs packs_image packs_keys packs_one packs_two)
end Rime.BoundSessions.Whole
noncomputable section
namespace Rime.BoundSessions.Whole
open Classical Finset Function Shared.Games Rime.BoundSessions.Encoding
variable {L : ℕ}
theorem packs_pt {G : Setting} (h : 100 + 4416 * (pieceSets G).length + 32 * G.width ≤ L) (x : Point G) :
    Packs x.law (Encoding.read · x) (packPt x) L := by
  cases x with
  | draw _ _ x => cases x <;> exact packs_one (by omega)
  | dealDraw _ x => cases x <;> exact packs_one (by omega)
  | pad => exact packs_keys (by omega)
  | rootKey => exact packs_two (by omega)
  | rho => exact packs_two (by omega)
  | image _ i => exact packs_image (by have : (dealtBy i).length ≤ (pieceSets G).length := List.length_filter_le ..; omega)
  | _ => exact packs_one (by omega)
end Rime.BoundSessions.Whole
