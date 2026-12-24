import MoulinHelped.Witness.PackedControls.GameCoverRare
import MoulinHelped.Witness.PackedControls.GameCoverRedrawnPays
import MoulinHelped.Witness.PackedControls.GameCoverSplits
namespace MoulinHelped.Packed.Ablation.Game.Cover

theorem coverHub : CoverHub := coverHub_from bareCopy (splitsC _) copyPays redrawnPays Rare.badRare

theorem squareBeats : SquareBeats := beats_of setupOk aboveOk small coverHub
end MoulinHelped.Packed.Ablation.Game.Cover
