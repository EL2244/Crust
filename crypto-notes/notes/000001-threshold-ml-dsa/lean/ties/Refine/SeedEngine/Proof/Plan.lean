import Refine.SeedEngine.Proof.Plan.Sizes
import Refine.SeedEngine.Proof.Plan.Decode
import Refine.SeedEngine.Proof.Plan.Returns
import Refine.SeedEngine.Proof.Plan.Consts
/-! # The claims on sizes, ties, families and vectors -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof
open Common (Bytes)

theorem sizes_holds : Sizes := fun W P h => ⟨targets_spec P, rings_spec P, verdict_bytes_spec W P h, fun n => held_spec P n h,
  fun _ hp => ⟨size_spec W _ (h.sized hp), stepSent_spec W _ (h.sized hp), fun v hv => stepReplied_spec W _ v (h.sized hp) hv (h.seen hp)⟩,
  fun r h1 h2 => ⟨fun ring => bundle_spec W P r ring h h1 h2, bundled_spec W P r h h1 h2, ⟨ring_bundles_spec P W r h h1 h2, ring_bundled_spec P W r h h1 h2⟩,
    verdict_in_spec P r, fun j hj => ⟨sent_spec W P r j h h1 h2 hj, replied_spec W P r j h h1 h2 hj⟩⟩⟩
theorem ties_holds : Ties := fun W P h => ⟨fun t ht => ⟨tied_spec W P t h ht, modulus_spec P t h ht⟩, fun ring => linked_spec P ring h⟩
theorem draws_holds : Draws := fun W => ⟨holds_spec, blocks_spec W⟩
theorem decodes_holds : Decodes := fun W m ring count b _ => decode_spec W m ring count b
theorem exact_holds : Exact := fun _ _ _ hm => ⟨fun _ hp _ _ _ _ h h' w => ⟨fun e => h.right (e ▸ h') w, fun e => h.left hm hp (e ▸ h')⟩,
  fun _ _ => decode_encode hm, fun hr _ _ => Codes.encode_decode' hm hr⟩

end Refine.SeedEngine.Batch.Proof
