import Refine.FrazilLarge.Proof.Keys.Share
/-! # Groups, vectors and shares -/
namespace Refine.FrazilLarge
open Refine.SeedEngine Proof frazil_large

theorem groups_holds : Groups := fun W => ⟨group_new_spec, fun g => ⟨rfl, rfl, rfl, rfl, by simp [key.Group.impl.pk], group_clone_eq g,
  group_encode_spec W g⟩, fun _ _ => group_inj, group_decode_spec W⟩
theorem shares_holds : Shares := fun W =>
  have : Fact Words64 := ⟨W⟩
  ⟨fun _ _ _ _ _ => shaped_of_holds, put_spec, take_spec, fun _ _ _ => vectors_inj, fits_spec, share_new_spec, fun _ => ⟨rfl, rfl⟩,
    fun sh h => ⟨share_encode_spec sh h, stored_bytes_spec sh h, fun k => share_fits_spec sh k h⟩, fun _ _ => share_inj, share_decode_spec⟩

end Refine.FrazilLarge
