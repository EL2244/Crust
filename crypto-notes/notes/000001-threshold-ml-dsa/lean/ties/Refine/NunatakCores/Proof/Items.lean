import Refine.NunatakCores.Proof.Items.Read
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Classical
open seed_engine (Abort)
open Common (Bytes)

theorem orders_holds : Orders := fun W =>
  ⟨fun o h h' => ⟨batches_spec W o h h', order_encode_spec W o h h'⟩,
    fun p hs hn => ⟨fun _ _ h h' => body_inj hs h h', order_decode_spec W p hs hn⟩, held_spec W⟩

end Refine.NunatakCores
