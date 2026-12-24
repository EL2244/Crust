import ExactSeeds.SlotBatch.Proof.Joined.WholeTop
import ExactSeeds.SlotBatch.Proof.Joined.WholeCellsTop
import ExactSeeds.SlotBatch.Proof.Joined.WholeMirror
import ExactSeeds.SlotBatch.Proof.Joined.WholeAround
import ExactSeeds.SlotBatch.Proof.Joined.WholeTables
import ExactSeeds.SlotBatch.Proof.Joined.WholeBack
import ExactSeeds.SlotBatch.Proof.Joined.WholeSingle
import ExactSeeds.SlotBatch.Proof.Joined.KeysCore
import ExactSeeds.SlotBatch.Proof.Prep.All
import SeedEngine.Setup.Main
/-! # The whole protocol reduces to the game with one ideal key -/
namespace ExactSeeds.SlotBatch.Joined.Proof
open Whole

theorem wholeReduces : WholeReduces :=
  wholeReduces_of Prep.keyRealized Prep.keyMatched Keys.core toCells cellsMirror around toTables toSingle (backIs_of storeStep)
end ExactSeeds.SlotBatch.Joined.Proof
