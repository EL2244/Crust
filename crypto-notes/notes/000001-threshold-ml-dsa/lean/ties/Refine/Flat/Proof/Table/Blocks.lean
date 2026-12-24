import Refine.Flat.Proof.Table.Rows
import Aggregate.Flat.Statement.Rounds
/-! # The test on the units and on the empty blocks, run by the kernel -/
set_option Elab.async false
namespace Refine.Flat.Table
open Aggregate.Iop.Inner Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Slot

/-- An expression of a generic row, with no constant at the place of the message. -/
def generic (idx : ℕ) : WordExpr :=
  ⟨(exprAt (slotCirc []) 0 idx).terms, if idx = 2 then 0 else (exprAt (slotCirc []) 0 idx).konst⟩

theorem rows_none : below (fun R => blockOk (fun _ => kc 0) 0 (17 + R)) 15 = true := by decide +kernel
theorem units_some : below (fun R => blockOk (exprAt Aggregate.Flat.circuit 1) 1 R) 2 = true := by decide +kernel
theorem units_none : below (fun R => blockOk (fun _ => kc 0) 1 (2 + R)) 30 = true := by decide +kernel
/-- The circuit with a message for each slot reads the computed words in these eight inputs. -/
theorem each_inputs : ∀ l < 8, (exprAt Each.eachCirc 1 (64 + l)).konst = 0 ∧
    ((exprAt Each.eachCirc 1 (64 + l)).terms.map fun
      | .rot w m r => (w, m, r)
      | .spread _ _ _ => (0, 0, 1)) = [(6496 + l, ones, 0)] := by decide +kernel

end Refine.Flat.Table
