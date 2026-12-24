import Refine.GlazeLevers.Proof.Matrix
/-! # The premises on the matrix can be met -/
noncomputable section
namespace Refine.GlazeLevers.Matrix
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Finset

/-- In each class some matrix with one column of ones is read, and its scaled form is dominant on the zero square. -/
theorem met : ∀ c, (∃ m, Is m c 1 (.replicate (sizes c).rows [1])) ∧ Dominant (sizes c).rows (scaled (sizes c) (.replicate (sizes c).rows [1])) 0 := by
  have big := usize_big
  refine fun c => ⟨?_, fun i hi => ?_⟩
  · obtain ⟨-, top, -⟩ := sizes_le c
    obtain ⟨k, -, hk, -⟩ := spec_imp_exists (constants_spec c)
    refine ⟨⟨c, k.rows, 1#usize, .from (.replicate (sizes c).rows 1#i16) (by rw [List.length_replicate]; omega)⟩, ⟨rfl, hk, by simp, by norm_num⟩,
      ⟨List.length_replicate, fun x hx => by rw [List.eq_of_mem_replicate hx]; simp⟩, ?_⟩
    simp [List.flatten_replicate_singleton]
  · have one j (hj : j < (sizes c).rows) : (List.replicate (sizes c).rows ([1] : List ℤ))[j]! = [1] := by
      rw [getElem!_pos _ _ (by simpa using hj), List.getElem_replicate]
    have top := (sizes_le c).2.1
    have low : 4096 ≤ ((sizes c).f : ℤ) * (sizes c).cap := by cases c <;> simp [sizes, kind]
    simp only [Pi.zero_apply, mul_zero, sum_const_zero, sub_zero]
    have each : ∀ j ∈ (range (sizes c).rows).erase i, |scaled (sizes c) (.replicate (sizes c).rows [1]) i j| ≤ 2 ^ 40 * 20 := fun j m => by
      rw [scaled, if_neg (ne_of_mem_erase m).symm, one i hi, one j (mem_range.1 (mem_of_mem_erase m))]; simp [GlazeLasting.Matrix.inner]
    refine (sum_le_card_nsmul _ _ _ each).trans ?_
    have : ((range (sizes c).rows).erase i).card ≤ 99 := card_erase_le.trans (by simpa using top)
    rw [scaled, if_pos rfl, one i hi, mul_assoc (2 ^ 14 : ℤ), nsmul_eq_mul]
    simp only [GlazeLasting.Matrix.inner, List.length_singleton, range_one, sum_singleton, List.getElem!_cons_zero]
    omega
end Refine.GlazeLevers.Matrix
