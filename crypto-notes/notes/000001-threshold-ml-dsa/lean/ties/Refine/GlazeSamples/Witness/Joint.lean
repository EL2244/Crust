import Refine.GlazeSamples.Witness.Inner
/-! # The premises on columns are met together -/
noncomputable section
namespace Refine.GlazeSamples.Joint
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Classical Finset

open Inner Inner.Own Inner.Outer in
/-- The readings of vectors, parts and long vectors are met together at rank 39, on 597 places, under the vector 0. -/
theorem columns (w : Glaze.Words64) [Wide.Laws] : ∃ v l, IsPublic v 39 [(0, 597)] (fun _ => []) ∧ Within [(0, 597)] [(0, 557), (577, 20)] ∧ Short l 39 20 fun _ => 2 ^ 24 := by
  have big := w.max
  obtain ⟨hw, ⟨l, hl⟩, -⟩ := Inner.met w
  let nums : alloc.vec.Vec Usize := .from [0#usize, 1#usize, 2#usize] (by simp; omega)
  let hat : alloc.vec.Vec Two := .from (.replicate (3 * (256 * 39)) (Array.repeat 4#usize 0#u64)) (by rw [List.length_replicate]; omega)
  have en : nums.val = [0#usize, 1#usize, 2#usize] := alloc.vec.Vec.from_val ..
  have eh : hat.val = .replicate (3 * (256 * 39)) (Array.repeat 4#usize 0#u64) := alloc.vec.Vec.from_val ..
  refine ⟨⟨39#usize, ⟨0#usize, 597#usize⟩, nums, hat⟩, l, ⟨rfl, fun ps xs m x hp hx => inner_spec big (v := ⟨39#usize, ⟨0#usize, 597#usize⟩, nums, hat⟩) ps xs
    ⟨by simp, by simp [en], by rw [eh, en, List.length_replicate]; rfl, fun e he i hi u hu k => ?_⟩ (fun _ _ j => by simp) hp.1 (fun y my => ?_) hx⟩, hw, hl⟩
  · have he : e < 3 := by simpa [en] using he
    have hu : u < 39 := by simpa using hu
    have z : ntt (fun t => ((([] : List ℕ)[256 * u + t]! : ℕ) : W)) i = 0 := by
      rw [ntt, GlazeLasting.Ring.level_last _ hi]; simp
    have hv : half (Array.repeat 4#usize 0#u64) k = 0 := by revert k; decide
    dsimp only
    rw [z, eh, getElem!_pos _ _ (by rw [List.length_replicate]; simp; omega), List.getElem_replicate, hv]
    exact ⟨by have := (P_lt k).1; omega, by simp⟩
  · obtain ⟨p, mp, -, b⟩ := hp.2 y my
    rw [List.mem_singleton.1 mp] at b
    simp [en, nats]; omega

end Refine.GlazeSamples.Joint
