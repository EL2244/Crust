import Refine.Frazil.Proof.List
/-! # The rest of a body -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical

theorem rests_holds [Ext] : Rests := Lists.take_rest_spec

end Refine.Frazil.Proof
