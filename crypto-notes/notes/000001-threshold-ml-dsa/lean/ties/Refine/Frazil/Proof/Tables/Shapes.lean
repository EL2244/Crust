import Refine.Frazil.Statement.Tables
/-! # The shapes of the written tables follow from their laws -/
namespace Refine.Frazil.Tables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP frazil
theorem shaped_of (h : Laws) (row : profile.Row) : tables.constants row ⦃ k => Shaped k (model row) ⦄ := spec_mono (h row) fun _ h => h.1
end Refine.Frazil.Tables.Proof
