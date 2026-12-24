import Refine.SeedEngineFirm.Proof.Honest.Rows.All
/-! # The rows of an honest prover are zero -/
namespace Refine.SeedEngineFirm.Proof
open Honest
theorem partsAdd : PartsAdd := fun W _ _ _ _ _ _ K R O S hw a b => (Rows.split_form W K R O S hw a b).1
theorem rowsZero : RowsZero := Rows.rows_zero
end Refine.SeedEngineFirm.Proof
