import Refine.GlazeSamples.Proof.Values.Ranges
/-! # The premises on a statement can be met -/
noncomputable section
namespace Refine.GlazeSamples.Score.Formed
open Aeneas Aeneas.Std Rust glaze_lasting_samples Finset

/-- **Some statement of the code is formed**, with a challenge of 49 signs, canonical words and a rotation of ones, whose rows are not long. Both ends of the range of
the slack hold, and the values next to them do not. -/
theorem met : (∃ s, InputOk s ∧ (input s).Formed ∧ (input s).Short ∧ (input s).rotation = .replicate (257 * 257) 1) ∧
    let r := withBit (2 ^ 29) (-2 ^ 28); r ∈ ranges (2 ^ 28) ∧ r.Holds (-2 ^ 28) ∧ r.Holds (2 ^ 28) ∧ ¬ r.Holds (-2 ^ 28 - 1) ∧ ¬ r.Holds (2 ^ 28 + 1) := by
  refine ⟨?_, by simp [ranges], ?_⟩
  · have big := usize_big
    let z : Std.Array glaze_proof.field.Fp 4#usize := .repeat _ 0#u64
    obtain ⟨c, ec⟩ : ∃ c : Std.Array I64 256#usize, (Glaze.ip c).toList = .replicate 49 1 ++ .replicate 207 0 :=
      ⟨.from (.replicate 49 1#i64 ++ .replicate 207 0#i64) (by rw [List.length_append, List.length_replicate, List.length_replicate]; rfl), by
        rw [Glaze.ip_toList]; simp only [ints, Array.from_val, List.map_append, List.map_replicate]; rfl⟩
    obtain ⟨o, eo⟩ : ∃ o : alloc.vec.Vec I16, ints o.val = .replicate (257 * 257) 1 :=
      ⟨.from (.replicate (257 * 257) 1#i16) (by rw [List.length_replicate]; omega), by simp only [alloc.vec.Vec.from_val, ints, List.map_replicate]; rfl⟩
    refine ⟨⟨.repeat _ 0#u8, .repeat _ 0#u8, 0#u64, ⟨1#i64, 1#i64, 45200#i64, 0#i64, 268435456#i64, 49#i64⟩, c, o, .repeat _ 0#u8, .repeat _ 0#u8, z, 0#u64, z⟩,
      fun w m => ?_, ⟨(congrArg List.length eo).trans List.length_replicate, by simp [input], by simp [input], by simp [input, numbersOf, Numbers.Taken], fun x m => ?_, ?_⟩,
      fun t ht => ?_, eo⟩
    · have : w = 0#u64 := by simpa [z] using m
      subst this; simp [Glaze.Canon, Moulin.P]
    · have m := Vector.mem_toList_iff.2 m
      simp only [input, ec, List.mem_append, List.mem_replicate] at m
      rcases m with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
    · simp only [input, ec]; decide +kernel
    · simp only [input, eo]
      rw [sum_congr rfl fun i hi => by rw [getElem!_pos _ _ (by have := mem_range.1 hi; rw [List.length_replicate]; omega), List.getElem_replicate]]; simp
  · rw [Val.withBit_eq (n := 14) _ (by norm_num) (by norm_num)]
    simp only [Range.Holds]
    decide +kernel

end Refine.GlazeSamples.Score.Formed
