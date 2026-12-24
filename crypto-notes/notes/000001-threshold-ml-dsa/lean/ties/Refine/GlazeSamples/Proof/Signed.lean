import Refine.GlazeSamples.Proof.Signed.Matrix
import Refine.GlazeSamples.Proof.Signed.Mask
import Refine.GlazeSamples.Proof.Signed.Keep
/-! # The signed test computes its text -/
namespace Refine.GlazeSamples.Score
open Aeneas.Std.WP Sig
attribute [local irreducible] Glaze.Runs matrix maskEntry Keeps times

theorem Signed.claim : Signed.Claim := fun _ => by
  refine ⟨fun s g hs hg => ?_, fun s hs => ?_, times_spec, bounded_spec, fun d r y g hr => ?_, keep_spec⟩
  · exact (hidden_runs s hs g hg).mono fun _ _ e h => ⟨h, matrix_good e⟩
  · exact (matrix_runs s hs).mono fun _ _ e h => ⟨h, matrix_good e⟩
  · obtain ⟨t, e, h⟩ := spec_imp_exists test_spec
    exact ⟨t, e, h.2.2.1, (mask_runs t h.1 d g r hr y).mono fun _ _ e ⟨a, b⟩ => ⟨b, a, Glaze.draws_length e,
      Glaze.Argument.draws_all (Q := fun a : ℤ => |a| ≤ 2 ^ 26) (fun _ _ e => maskEntry_le e) e⟩⟩

end Refine.GlazeSamples.Score
