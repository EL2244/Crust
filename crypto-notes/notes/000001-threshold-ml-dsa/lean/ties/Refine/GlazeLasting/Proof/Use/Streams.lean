import Refine.GlazeLasting.Statement.Streams
import Rust.Std.Spec
/-! # The laws on sponges, pairs and draws as steps, and the labels -/
noncomputable section
namespace Refine.GlazeLasting
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting

section
variable [L : Sponges.Laws]
@[step] theorem Sponges.bytes_spec : type_of% (@Sponges.Laws.bytes L) := @Sponges.Laws.bytes L
@[step] theorem Sponges.new_spec : type_of% (@Sponges.Laws.new L) := @Sponges.Laws.new L
@[step] theorem Sponges.word_spec : type_of% (@Sponges.Laws.word L) := @Sponges.Laws.word L
@[step] theorem Sponges.squeeze_spec : type_of% (@Sponges.Laws.squeeze L) := @Sponges.Laws.squeeze L
@[step] theorem Sponges.empty_spec : type_of% (@Sponges.Laws.empty L) := @Sponges.Laws.empty L
@[step] theorem Sponges.start_spec : type_of% (@Sponges.Laws.start L) := @Sponges.Laws.start L
@[step] theorem Sponges.next_spec : type_of% (@Sponges.Laws.next L) := @Sponges.Laws.next L
end
section
variable [Ext] [L : Streams.Laws]
@[step] theorem Streams.of_spec : type_of% (@Streams.Laws.of _ L) := @Streams.Laws.of _ L
@[step] theorem Streams.key_spec : type_of% (@Streams.Laws.key _ L) := @Streams.Laws.key _ L
@[step] theorem Streams.party_spec : type_of% (@Streams.Laws.party _ L) := @Streams.Laws.party _ L
@[step] theorem Streams.threshold_spec : type_of% (@Streams.Laws.threshold _ L) := @Streams.Laws.threshold _ L
@[step] theorem Streams.parties_spec : type_of% (@Streams.Laws.parties _ L) := @Streams.Laws.parties _ L
@[step] theorem Streams.pair_spec : type_of% (@Streams.Laws.pair _ L) := @Streams.Laws.pair _ L
@[step] theorem Streams.digest_spec : type_of% (@Streams.Laws.digest _ L) := @Streams.Laws.digest _ L
@[step] theorem Streams.new_spec : type_of% (@Streams.Laws.new _ L) := @Streams.Laws.new _ L
@[step] theorem Streams.channel_keys_spec : type_of% (@Streams.Laws.channel_keys _ L) := @Streams.Laws.channel_keys _ L
@[step] theorem Streams.len_spec : type_of% (@Streams.Laws.len _ L) := @Streams.Laws.len _ L
@[step] theorem Streams.own_spec : type_of% (@Streams.Laws.own _ L) := @Streams.Laws.own _ L
@[step] theorem Streams.stream_spec : type_of% (@Streams.Laws.stream _ L) := @Streams.Laws.stream _ L
@[step] theorem Streams.tag_spec : type_of% (@Streams.Laws.tag _ L) := @Streams.Laws.tag _ L
@[step] theorem Streams.hand_spec : type_of% (@Streams.Laws.hand _ L) := @Streams.Laws.hand _ L
@[step] theorem Streams.handed_spec : type_of% (@Streams.Laws.handed _ L) := @Streams.Laws.handed _ L
@[step] theorem Streams.draws_new_spec : type_of% (@Streams.Laws.draws_new _ L) := @Streams.Laws.draws_new _ L
@[step] theorem Streams.bytes_spec : type_of% (@Streams.Laws.bytes _ L) := @Streams.Laws.bytes _ L
@[step] theorem Streams.mod_p_spec : type_of% (@Streams.Laws.mod_p _ L) := @Streams.Laws.mod_p _ L
@[step] theorem Streams.near_spec : type_of% (@Streams.Laws.near _ L) := @Streams.Laws.near _ L
end
section
variable [Ext] [L : Streams.Wide]
@[step] theorem Streams.chain_spec : type_of% (@Streams.Wide.chain _ L) := @Streams.Wide.chain _ L
end

theorem spells (l : String) (h : l ∈ ["glaze-lasting/toward", "glaze-lasting/sample", "glaze-lasting/product", "glaze-lasting/coin-pad", 
    "glaze-lasting/difference", "glaze-lasting/vector", "glaze-lasting/node", "glaze-lasting/mark", "glaze-lasting/level-pad", 
    "glaze-lasting/tree-check", "glaze-lasting/session-leaf", "glaze-lasting/setup-leaf", "glaze-lasting/pair", "glaze-lasting/member", 
    "glaze-lasting/tag", "glaze-lasting/draw-key", "glaze-lasting/hand-pad", "glaze-lasting/lift-pad", "glaze-lasting/mask-pad", 
    "glaze-lasting/claim-pad", "glaze-lasting/hand-cover", "glaze-lasting/point", "glaze-lasting/deal-cover", "glaze-lasting/link-pad", 
    "glaze-lasting/link-tag", "glaze-lasting/run-leaf", "glaze-lasting/run-bits", "glaze-lasting/run-out", "glaze-lasting/base", 
    "glaze-joined/engine-pair", "g", "y", "nz", "hm", 
    "pm", "K", "w", "M0", "M", 
    "root", "base-bit", "run-root", "run-seed"]) :
    Spells (Rust.toStr l) l := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
@[simp] theorem tag_val : pairs.TAG.val = 32 := by simp [pairs.TAG]
@[simp] theorem sponge_lanes_val : lanes.LANES.val = 4 := by simp [lanes.LANES]

end Refine.GlazeLasting
