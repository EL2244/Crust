import MoulinMajority.Witness.PackedControls.GameCoverRare
import MoulinMajority.Witness.PackedControls.GameCoverRedrawnPays
import MoulinMajority.Witness.PackedControls.GameCoverSplits
namespace MoulinMajority.Packed.Ablation.Game.Cover

theorem coverHub : CoverHub := coverHub_from bareCopy (splitsC _) copyPays redrawnPays Rare.badRare

theorem squareBeats : SquareBeats := beats_of setupOk aboveOk small coverHub
end MoulinMajority.Packed.Ablation.Game.Cover
