import Refine.SeedEngineFirm.Witness.Sheets.Tally
/-! # Statements have rows -/
namespace Refine.SeedEngineFirm.Proof
open Met Sheets
theorem statementsMet : StatementsMet := ⟨closed, tallied, four_read, sheets⟩
end Refine.SeedEngineFirm.Proof
