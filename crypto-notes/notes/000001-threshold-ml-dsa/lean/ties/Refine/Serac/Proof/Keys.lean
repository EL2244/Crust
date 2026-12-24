import Refine.Serac.Proof.Keys.Read
/-! # The claims on groups and shares -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.profile (Profile Kind)
open Common (Bytes)


theorem groups_holds : Groups := fun W => ⟨group_new_spec, fun g h => ⟨group_encode_spec W g h, groupBytes_length h⟩,
  fun _ _ => group_inj W, group_decode_spec W⟩
theorem vectors_holds : Vectors := fun W => ⟨fun _ h => ⟨tagged_spec h, vector_bytes_spec W h⟩,
  fun sh h => ⟨vectors_length h, fun out => put_vectors_spec W sh out h, fun k => derive_own_spec W sh k h,
    fun fresh => draw_own_spec W sh fresh h⟩, of_vectors_spec W⟩
theorem shares_holds : Shares := fun W => ⟨fun sh h => ⟨share_encode_spec W sh h, stored_bytes_spec W sh h⟩, fun _ _ => stored_inj W,
  share_decode_spec W⟩
theorem admitsKeys_holds : AdmitsKeys := fun W sh f => ⟨fun o s => bind_spec W sh o s f, fun k h => ⟨share_fits_spec W sh k f h, report_spec W sh k f h,
  fun k' h h' a a' => by
    by_cases c : sealOf k = sealOf k'
    · by_cases d : storedBody k = storedBody k'
      · exact .inl (Store.stored_inj h h' (by rw [stored, stored, c, d]))
      · exact .inr (.inr ⟨d, c⟩)
    · exact .inr (.inl ⟨c, delta_plain h.plain ▸ delta_plain h'.plain ▸ a.2.symm.trans a'.2⟩),
  fun sh' f' a a' e => by
    by_cases c : shareBody sh = shareBody sh'
    · exact .inl (stored_inj W f f' (by rw [storedShare, storedShare, c, e]))
    · exact .inr ⟨c, by rw [← a.2, ← a'.2, e]⟩⟩⟩

end Refine.Serac.Proof
