import Refine.SeedEngineFirm.Proof.Sheet.WordRows
import Refine.SeedEngineFirm.Proof.Record
import Refine.SeedEngineFirm.Proof.Words
import Refine.SeedEngineFirm.Proof.Tally
import Refine.SeedEngineFirm.Proof.Prove.Book
import Refine.SeedEngineFirm.Proof.Sheet.Run.Total
import Refine.SeedEngineFirm.Proof.Sheet.Run.Calls
/-! # The calls on sheets -/
namespace Refine.SeedEngineFirm.Proof

theorem plains_holds : Plains := Sheet.plains_of books_holds wholes_holds
theorem wordRows_holds : WordRows := Sheet.wordRows_of wholes_holds wordCalls_holds
theorem runRows_holds : RunRows := Sheet.Run.runRows
theorem rowsTotal_holds : RowsTotal := Sheet.Run.rowsTotal
theorem rowsFit_holds : RowsFit := Sheet.Run.rowsFit

end Refine.SeedEngineFirm.Proof
