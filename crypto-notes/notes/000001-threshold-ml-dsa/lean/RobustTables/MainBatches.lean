import RobustTables.Main
import RobustTools.MainBatches
import RobustTables.Proof.Batches.Program
import RobustTables.Proof.Batches.Leaves
import RobustTables.Proof.Batches.Lattices
import RobustTables.Proof.Batches.Numbers
import RobustTables.Proof.Batches.Over

/-! # Robust Frazil on the engine: the theorems -/
namespace RobustTables.MainBatches
open Batch

theorem programGood : ProgramGood := Batch.programGood
theorem fromTools : FromTools := Batch.fromTools
theorem served : Served := fromTools RobustTools.batches
theorem lateLeaves : LateLeaves := Batch.lateLeaves
theorem toRuns : ToRuns := Batch.toRuns
theorem overRuns : OverRuns := Batch.overRuns
theorem translatorCalls : TranslatorCalls := Batch.translatorCalls
theorem onBatches : OnBatches := onBatches_of_runs overRuns Main.inNumbers
theorem onLattices : OnLattices := onLattices_of served overRuns Main.toLattices
theorem batchNumbers : BatchNumbers := Batch.batchNumbers

end RobustTables.MainBatches
