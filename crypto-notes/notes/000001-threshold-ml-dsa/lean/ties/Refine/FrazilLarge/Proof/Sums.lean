import Refine.FrazilLarge.Proof.Sums.Response
/-! # The claims on the sums of the coordinator -/
namespace Refine.FrazilLarge
open Aeneas.Std.WP Sums Refine.LargeEngine

theorem entries_holds : Entries := fun W => by
  have : Fact Refine.SeedEngine.Words64 := ⟨W⟩
  refine ⟨fun kind x rest => entry_spec kind x rest W, fun m i len h => spec_mono (xor_spec m i len h) fun _ h => h.1,
    fun k hk few S hS hl => ⟨fun x hx => ?_, fun slots h1 h2 points => ?_⟩⟩
  · have := hk.signers.1
    exact ⟨number_spec k S x hk.seated (below_n hS) (by omega) hx, polynomial_spec k S x hk.seated (below_n hS) (by omega) hx⟩
  · have hp := (hk.part_onSlots h1 h2).seated hk
    have hS' := below_n (onSlots_n hk h1 h2 ▸ hS)
    have hd : deg (onSlots k slots).terms < k.t.val := (hp.signers few).1
    exact ⟨fun e hc he => response_spec _ S points e hp hS' (hl ▸ hd) hc he, fit_spec _ S points hp hS' hl hd⟩

end Refine.FrazilLarge
