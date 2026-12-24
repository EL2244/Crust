import Rime.Estimates.Proof.HashBytes.ReadShape
import Rime.Estimates.Repair.Proof.HashBytes.Game
noncomputable section
namespace Rime.Estimates.Repair.Whole
open Rime.Estimates.Whole
open Classical Finset Function Shared.Games Rime.Estimates.Repair.Encoding
variable {L : ℕ}
export Rime.Estimates.Whole (Packs packs_of card_B pow_bits card_vec card_wide card_wrap card_head packs_one packs_two)
export Rime.Estimates.Whole (card_many packs_keys packs_image packs_wraps)
theorem packs_pt {G : Setting} (h : 256 + 4416 * (pieceSets G).length + 32 * G.width ≤ L) (x : Point G) :
    Packs x.law (Encoding.read · x) (packPt x) L := by
  cases x with
  | draw _ _ x => cases x <;> exact packs_one (by omega)
  | dealDraw _ x => cases x <;> exact packs_one (by omega)
  | pad => exact packs_keys (by omega)
  | pieceKey => exact packs_two (by omega)
  | rho => exact packs_two (by omega)
  | mend _ _ x => cases x <;> exact packs_one (by omega)
  | image _ i => exact packs_image (by have : (dealtBy i).length ≤ (pieceSets G).length := List.length_filter_le ..; omega)
  | coin => exact packs_one (by omega)
  | _ => exact packs_one (by omega)
export Rime.Estimates.Whole (packsFlags)
end Rime.Estimates.Repair.Whole
