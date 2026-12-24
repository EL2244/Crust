import Refine.GyreHelpedBatch.Proof.Tables
import Refine.GyreHelpedBatch.Proof.Views
/-! # The tables, readings and roots of the crate gyre-helped -/
namespace Refine.GyreHelpedBatch

theorem packs : Packs := fun _ => ⟨makes, reads, roots⟩
theorem views : Views := views_hold
end Refine.GyreHelpedBatch
