import Refine.FrazilLarge.Proof.Profile.Table
import Refine.FrazilLarge.Proof.Profile.Bodies
/-! # Profiles, sets and bodies -/
namespace Refine.FrazilLarge
open Refine.SeedEngine Proof

theorem rows_holds : Rows := fun W =>
  have : Fact Words64 := ⟨W⟩
  ⟨fun t n f => ⟨row_spec t n f, few_spec t n f⟩, fun p => ⟨rfl, rfl, rfl, valid_spec p, encode_spec p⟩, decode_spec, fun _ _ => profile_inj,
    fun _ h => ⟨h.among_all, fun _ hp => hp.valid h⟩⟩
theorem parts_holds : Parts := fun W =>
  have : Fact Words64 := ⟨W⟩
  ⟨fun k h slots => ⟨fun m => among_spec k h m slots, on_spec k h slots⟩, first_cell_spec, fun p h =>
    ⟨members_spec p, rank_spec p, holds_spec p, values_spec h, turns_spec h, bundles_spec h, fun a ha =>
      ⟨fun k => piece_spec h a k ha, fun first j => sends_spec h a first j ha⟩⟩⟩
theorem sets_holds : Sets := fun W => ⟨take_set_spec W, fun p h =>
  ⟨set_bytes_spec p, put_set_spec h.setLength_le.1, signers_spec W (by have := h.sizes; omega), fun _ hm =>
    setOf_setBytes ⟨hm.1, fun j hj => (hm.2 j hj).trans_le h.setLength_le.2.2⟩⟩⟩
theorem bodies_holds : Bodies := fun W =>
  have : Fact Words64 := ⟨W⟩
  ⟨order_decode_spec, fun o => ⟨order_encode_spec o, order_fits_spec o, loads_spec o, attempts_spec o, fun _ h => ⟨fold_spec o h, sets_spec o h⟩⟩,
    fun k h => ⟨read_spec k h, fun _ _ => seatOf_ok h, fun o s _ => body_spec s k o h⟩⟩

end Refine.FrazilLarge
