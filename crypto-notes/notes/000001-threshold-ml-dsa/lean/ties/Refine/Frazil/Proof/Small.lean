import Refine.Frazil.Proof.Small.Limbs
import Refine.Frazil.Proof.Small.Draw
/-! # The claims on small.rs -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Common (Bytes)
open Refine.Mldsa (read Gives)

theorem residues_holds : Residues := ⟨fun m => newM_spec m, fun _ _ h a b => ⟨reduceM_spec h a, addM_spec h a b, subM_spec h a b,
  mulM_spec h a b, inverseM_spec h a, fun _ hn hm hc U j hU hj => ⟨phiM_spec h hn hm hc U j hU hj, lagrangeM_spec h hn hm hc U j hU hj⟩⟩⟩
theorem vectors_holds : Vectors := fun _ _ _ h => ⟨fun st _ _ out _ _ hs e => spec_mono (drawM_spec h st out hs e)
    fun _ x => ⟨x.1, (manyBelowM_facts (by have := h.1; omega) e).2, x.2⟩,
  countM_spec h, packed_val, packM_spec h, fun b n hb _ => unpackM_spec h b n hb, unpacked_packed h.1, fun _ _ _ hb e => packed_unpacked hb e⟩

end Refine.Frazil.Proof
