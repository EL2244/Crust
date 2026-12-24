import Refine.GlazeSamples.Proof.Inner
/-! # The premises on inner products can be met -/
noncomputable section
namespace Refine.GlazeSamples.Inner
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Finset Own Outer

/-- Two parts lie within a run of 597 places, 20 vectors of rank 39 with entries 2^24 are short, and some value serves 256 places under the vector 1 of
rank 1. This vector is chosen, and no witness shows that the vectors of a label end on TurboSHAKE256. -/
theorem met (w : Glaze.Words64) [Wide.Laws] : Within [(0, 597)] [(0, 557), (577, 20)] ∧ (∃ l, Short l 39 20 fun _ => 2 ^ 24) ∧
    ∃ v, IsPublic v 1 [(0, 256)] fun _ => [1] := by
  have big := w.max
  refine ⟨⟨⟨by simp, by simp [places], by simp⟩, fun v m => ⟨(0, 597), by simp, by simp, ?_⟩⟩, ⟨.replicate (256 * 39 * 20) 16777216#i32,
    ⟨List.length_replicate, fun i h => by rw [List.getElem_replicate]; rfl⟩, by omega, fun _ _ => by norm_num⟩, ?_⟩
  · simp only [places, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_range'_1] at m
    omega
  let nums : alloc.vec.Vec Usize := .from [0#usize] (by simp; omega)
  let hat : alloc.vec.Vec Two := .from (.replicate 256 (Array.repeat 4#usize 4294967297#u64)) (by rw [List.length_replicate]; omega)
  have en : nums.val = [0#usize] := alloc.vec.Vec.from_val ..
  have eh : hat.val = .replicate 256 (Array.repeat 4#usize 4294967297#u64) := alloc.vec.Vec.from_val ..
  refine ⟨⟨1#usize, ⟨0#usize, 256#usize⟩, nums, hat⟩, rfl, fun ps xs m x hw hx => inner_spec big (v := ⟨1#usize, ⟨0#usize, 256#usize⟩, nums, hat⟩) ps xs
    ⟨by simp, by simp [en], by rw [eh, en, List.length_replicate]; rfl, fun e he i hi u hu k => ?_⟩ (fun _ _ j => ?_) hw.1 (fun y my => ?_) hx⟩
  · obtain rfl : e = 0 := by simpa [en] using he
    obtain rfl : u = 0 := by simpa using hu
    have one : ntt (fun t => (([1] : List ℕ)[256 * 0 + t]! : W)) i = 1 := by
      rw [ntt, GlazeLasting.Ring.level_last _ hi, sum_eq_single 0 (fun t _ h => by obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h; simp) (by simp)]; simp
    have hv : half (Array.repeat 4#usize 4294967297#u64) k = 1 := by revert k; decide
    dsimp only
    rw [one, eh, getElem!_pos _ _ (by rw [List.length_replicate]; simpa using hi), List.getElem_replicate, hv]
    exact ⟨by have := (P_lt k).1; omega, by simp⟩
  · cases j <;> simp
  · obtain ⟨p, mp, -, b⟩ := hw.2 y my
    rw [List.mem_singleton.1 mp] at b
    simp [en, nats]; omega

end Refine.GlazeSamples.Inner
