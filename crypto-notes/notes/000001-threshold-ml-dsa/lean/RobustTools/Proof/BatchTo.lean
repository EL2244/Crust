import RobustTools.Proof.BatchToEngine
import RobustTools.Proof.BatchToValues
import RobustTools.Proof.BatchToStrictTop
import RobustTools.Proof.BatchToCells
import RobustTools.Proof.BatchToTurns
/-! From the parties to the layer over the parties of the wider engine. -/
namespace RobustTools.Proof.Batch

theorem toLayer : ToLayer := toLayer_of hopEngine hopValues hopStrict hopCells hopTurns

end RobustTools.Proof.Batch
