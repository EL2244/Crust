import ExactSeeds.Joined.Proof.WholeTop
import ExactSeeds.Joined.Proof.WholeCellsTop
import ExactSeeds.Joined.Proof.WholeMirror
import ExactSeeds.Joined.Proof.WholeAround
import ExactSeeds.Joined.Proof.WholeTables
import ExactSeeds.Joined.Proof.WholeBack
import ExactSeeds.Joined.Proof.WholeSingle
import ExactSeeds.Joined.Proof.KeysCore
import ExactSeeds.Prep.Main
import SeedEngine.Setup.Main
/-! # The whole protocol reduces to the game with one ideal key -/
namespace ExactSeeds.Joined.Proof
open Whole

theorem wholeReduces : WholeReduces :=
  wholeReduces_of SeedEngine.Setup.whole Prep.keyMatched Keys.core toCells cellsMirror around toTables toSingle (backIs_of storeStep)
end ExactSeeds.Joined.Proof
