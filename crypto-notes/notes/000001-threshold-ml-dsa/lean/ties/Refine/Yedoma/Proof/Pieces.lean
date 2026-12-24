import Refine.Yedoma.Proof.Pieces.Follow
import Refine.Yedoma.Proof.Pieces.Return
/-! # Pieces and numbers -/
namespace Refine.Yedoma.Proof
open Pieces

theorem piecesReturn : PiecesReturn := fun _ _ B S =>
  ⟨latest_returns B, pieces_returns B, fun _ _ _ _ _ => give_returns S, fun _ _ _ _ S =>
    ⟨fun _ _ _ h hr => opened_returns S h hr fun _ _ => reduced, fun _ _ => number_returns S⟩⟩

end Refine.Yedoma.Proof
