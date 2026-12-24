import Refine.GlazeLevers.Proof.Ring
import Refine.GlazeLasting.Proof.Arith
/-! # The reading of vectors is met -/
namespace Refine.GlazeLevers.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting Finset Refine.Moulin Refine.GlazeLasting Refine.GlazeLasting.Ring

/-- Some value holds 256 vectors of rank 32, each of 8,192 values 1. -/
theorem held : ∃ V, IsVectors V 32 (.replicate 256 (.replicate 8192 1)) := by
  have A := Arith.laws; have L := Arith.quad; have := usize_big
  obtain ⟨y, -, hy⟩ := spec_imp_exists (L.of (v := List.replicate 4 1) (Array.repeat 4#usize zq.Zq.ONE) (by simp [AreZ, Array.repeat, List.replicate, A.one]))
  obtain ⟨hat, -, h⟩ := spec_imp_exists (fours_spec y 524288#usize)
  refine ⟨⟨256#usize, 32#usize, hat⟩, by rw [List.length_replicate]; rfl, rfl, by rw [List.length_replicate], by omega,
    by rw [h, List.length_replicate, List.length_replicate]; rfl, fun g hg j hj u hu => ?_⟩
  rw [List.length_replicate] at hj ⊢
  rw [h, getElem!_pos _ _ (by rw [List.length_replicate]; show _ < 524288; omega), List.getElem_replicate]
  refine hy.congr fun l hl => ?_
  rw [entry, getElem!_pos (List.replicate 256 _) j (by rwa [List.length_replicate]), List.getElem_replicate,
    getElem!_pos _ _ (by rw [List.length_replicate]; omega), getElem!_pos _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate, List.getElem_replicate]
end Refine.GlazeLevers.Ring
