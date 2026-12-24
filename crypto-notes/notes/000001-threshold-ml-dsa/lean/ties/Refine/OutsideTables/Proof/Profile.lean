import Refine.OutsideTables.Proof.Profile.Order
/-! # Profiles and orders -/
namespace Refine.OutsideTables.Proof
open Rows

theorem rows_holds : Rows := fun _ => ⟨fun p => ⟨valid_spec p, encode_spec p, terms_spec p⟩, row_spec, decode_spec⟩
theorem numbers_holds : Numbers := Rows.numbers_holds
theorem orders_holds : Orders := fun W _ h => ⟨order_decode_spec W h, fun _ _ => orderBytes_inj h, fun o =>
  ⟨inner_run o, fits_spec h o, fun f => (admits_iff h o).2 ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.1⟩, order_encode_spec W o⟩⟩

end Refine.OutsideTables.Proof
