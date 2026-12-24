import RobustTools.Proof.BlameHonest
import RobustTools.Proof.BatchAcross
import RobustTools.Proof.BatchTo
import RobustTools.Proof.BatchTop
import RobustTools.Proof.BatchFigures
import RobustTools.Proof.BatchFamily
/-! # Tools for robust signers on seeds: batches, and the steps after a failed check -/
namespace RobustTools

theorem batches : Batches := Proof.batches_of Proof.Batch.toLayer Proof.Batch.across Proof.Batch.fromLayer
theorem batchSide : BatchSide := Proof.batchSide
theorem batchBound : BatchBound := Proof.batchBound
theorem batchesAtSize : BatchesAtSize := Proof.batchesAtSize_of batches
theorem batchWorlds : BatchWorlds := Proof.batchWorlds
theorem batchesApart : BatchesApart := Proof.batchesApart_of batches
theorem fitNames : FitNames := Proof.fitNames
theorem partsName : PartsName := Proof.partsName
theorem padsName : PadsName := Proof.padsName
theorem coversName : CoversName := Proof.coversName
theorem tallyNames : TallyNames := Proof.tallyNames
theorem levelsName : LevelsName := Proof.levelsName
theorem honestLevel : HonestLevel := Proof.honestLevel
theorem honestPads : HonestPads := Proof.honestPads
theorem bundleParts : BundleParts := Proof.bundleParts

end RobustTools
