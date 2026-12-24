import Refine.GlazeLasting.Statement.SetupTransfers
import Rust.Std.Spec
/-! # The laws on links and transfers as steps -/
noncomputable section
namespace Refine.GlazeLasting.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting
open Trees (Grown)

section
variable [Ext] [L : Links.Laws]
@[step] theorem Links.pair_spec : type_of% (@Links.Laws.pair _ L) := @Links.Laws.pair _ L
@[step] theorem Links.close_spec : type_of% (@Links.Laws.close _ L) := @Links.Laws.close _ L
@[step] theorem Links.unclose_spec : type_of% (@Links.Laws.unclose _ L) := @Links.Laws.unclose _ L
end
section
variable [Ext] {O : Grown} [L : Transfers.Laws O]
theorem Transfers.grows_spec (O : Grown) [L : Transfers.Laws O] : type_of% (@Transfers.Laws.grows _ O L) := @Transfers.Laws.grows _ O L
theorem Transfers.size_spec (O : Grown) [L : Transfers.Laws O] : type_of% (@Transfers.Laws.size _ O L) := @Transfers.Laws.size _ O L
theorem Transfers.twins_spec (O : Grown) [L : Transfers.Laws O] : type_of% (@Transfers.Laws.twins _ O L) := @Transfers.Laws.twins _ O L
theorem Transfers.new_spec (O : Grown) [L : Transfers.Laws O] : type_of% (@Transfers.Laws.new _ O L) := @Transfers.Laws.new _ O L
@[step] theorem Transfers.turn_spec : type_of% (@Transfers.Laws.turn _ O L) := @Transfers.Laws.turn _ O L
theorem Transfers.sending_spec (O : Grown) [L : Transfers.Laws O] : type_of% (@Transfers.Laws.sending _ O L) := @Transfers.Laws.sending _ O L
theorem Transfers.receiving_spec (O : Grown) [L : Transfers.Laws O] : type_of% (@Transfers.Laws.receiving _ O L) := @Transfers.Laws.receiving _ O L
end
end Refine.GlazeLasting.Setup
