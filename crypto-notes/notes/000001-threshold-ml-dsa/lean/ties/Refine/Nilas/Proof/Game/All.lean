import Refine.Nilas.Proof.Game.Plain
import Refine.Nilas.Proof.Game.Moves
import Refine.Nilas.Proof.Game.Draws
/-! # All moves follow the model -/
namespace Refine.Nilas.Code
theorem follows (H : Claim) (Y : Setting) (C : Calls Y) (g a ps) (x : Move Y) (ok : Y.Ok) (good : Good C g a ps) :
    Follows C g a ps x := by
  cases x with
  | point x => exact follows_point C g a ps x
  | offer p l i => exact follows_offer C g a ps H ok p l i
  | «open» ℓ r τ => exact follows_open C g a ps H ℓ r τ
  | commit ℓ => exact follows_commit C g a ps H ok ℓ
  | finish ℓ r => exact follows_finish C g a ps H good ℓ r
  | reveal ℓ n r c M => exact follows_reveal C g a ps H ℓ n r c M
  | answer ℓ n r => exact follows_answer C g a ps H ok ℓ n r
  | other p c M => exact follows_other C g a ps H good p c M
  | corrupt p => exact follows_corrupt C g a ps p
end Refine.Nilas.Code
