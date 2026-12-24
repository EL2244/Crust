import Refine.GlazeLasting.Proof.Streams.Pairs
import Refine.GlazeLasting.Proof.Streams.Draws
import Refine.GlazeLasting.Proof.Streams.Meaning
/-! # Members, pairs and draws -/
noncomputable section
namespace Refine.GlazeLasting.Streams
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting

theorem claim : Streams.Claim := fun w _ =>
  { of := of_spec', bare := bare_spec', tested := tested_spec
    key := fun h => (spec_ok _).2 (by rw [h.1])
    party := fun h => (spec_ok _).2 (by rw [h.1])
    threshold := fun h => (spec_ok _).2 (by rw [h.1])
    parties := parties_spec', pair := pair_spec', digest := digest_spec', new := new_spec', channel_keys := channel_keys_spec'
    len := len_spec', own := own_spec', stream := stream_spec', tag := tag_spec', hand := hand_spec' w, handed := handed_spec'
    draw_p := draw_p_runs, add_zero_p := add_zero_p_runs
    draws_new := draws_new', uniform_p := uniform_p', uniform_q := uniform_q', bytes := bytes', mod_p := mod_p', near := near' }

end Refine.GlazeLasting.Streams
