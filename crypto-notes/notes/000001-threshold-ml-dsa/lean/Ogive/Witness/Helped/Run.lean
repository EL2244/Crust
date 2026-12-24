import Ogive.Witness.Runs.ThreeRows
import Ogive.Proof.Integers.KitTable
import Rime.Witness.Stock.Zero
/-! # The run at two of three, on row 1 and its samplers -/
noncomputable section
namespace Ogive.Witness.Runs
open Classical Common Function Three
open Finset hiding image
open Rime.Lemmas.Sampler (blk ladder)
open Rime.Live.Sign (mem_unif)
set_option maxRecDepth 100000

def row1 : Row := ⟨.uniform, 10 ^ 5 * 1296, 20000, 0, 0, 3, 6, 2, 781, 1303, 0, 0, 0, 0, 0⟩
theorem mem_map {α β : Type} [Fintype α] [Nonempty α] (F : α → β) (x : α) {y} (e : F x = y) : y ∈ (F <$> unif α).support :=
  (PMF.mem_support_map_iff ..).2 ⟨x, mem_unif _, e⟩
/-- A string on which each lane of Four gives zero with no tie. -/
def flat (x : ℕ) : Bool := if x < 369 then 36 ≤ x ∧ x < 40 else x < 665 ∧ (Rime.Live.ones (ladder (2 ^ 31) 1)).getD ((x - 369) / 4) false
theorem flat_lanes : Lanes.words 4 padTable = 665 ∧ ∀ p < 4, Lanes.value 4 padTable flat p = 0 ∧ ¬ Lanes.Tied 4 padTable flat p := by
  unfold Lanes.Tied; decide +kernel
theorem nonce_zero : ∃ X, Rime.gaussianSample (32 * row1.V, 1) (row1.V, 1) X = some 0 :=
  ⟨_, Rime.Live.samp_of _ _ (ladder (32 * row1.V) 1) (ladder row1.V 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
attribute [local irreducible] padTable Lanes.value Lanes.Tied Rime.gaussianSample Rime.stockPiece
theorem noise_zero : noise (fun x _ => if flat x then 255 else 0) 0 = some (0, 0, 0) := by
  have s (i) (hi : i < 64) : Lanes.string (w := Lanes.words (4 * 1) padTable) (fun x _ => if flat x then 255 else 0) i = flat := funext fun x => by
    rw [Lanes.string]
    split
    · cases flat x
      · rw [show Rime.le (fun _ : Fin 8 => if false = true then (255 : Fin 256) else 0) = 0 by decide, Nat.zero_testBit]
      · rw [show Rime.le (fun _ : Fin 8 => if true = true then (255 : Fin 256) else 0) = 2 ^ 64 - 1 by decide, Nat.testBit_two_pow_sub_one]; simpa
    · rename_i h; rw [show 4 * 1 = 4 from rfl, flat_lanes.1] at h
      rw [flat, if_neg (by omega)]; simp [h]
  have d : Lanes.draw padTable 1 (fun x _ => if flat x then 255 else 0) = some 0 := by
    rw [Lanes.draw, if_neg]
    · exact congrArg some (funext fun k => by rw [s _ (Nat.mod_lt _ (by decide))]; exact (flat_lanes.2 _ (by have := k.2; omega)).1)
    rintro ⟨i, hi, c⟩
    rw [s i hi, filter_false_of_mem fun p hp => (flat_lanes.2 p (mem_range.1 hp)).2] at c
    simp at c
  rw [noise, d]; simp [Rime.le]
theorem count_five (c) : row1.count (0, 0, 0) (0, 0) c 0 = 5 := by
  have z : AllLive.shift c 0 = 0 := by simp [AllLive.shift, scale_zero]
  have w (y) : AllLive.wt y 0 = 0 := by simp [AllLive.wt]
  rw [Row.count, z, w, w]; decide +kernel
theorem numbers : row1.number ⟨0, by decide⟩ (fun _ => false) (fun _ => false) = 0 ∧ row1.number ⟨0, by decide⟩ (fun _ => false) (·.val < 2) = 16 := by
  have a : (Alias.of (lowMasses row1.g)).alias.getD 0 0 = 0 := by rw [show row1.g = 3 from rfl, Ints.Kit.table_three.2]; rfl
  simp only [Row.number, a, ite_self]; decide
/-- The samplers of row 1, with a count of 5 for each group, a number E that misses and one that passes. -/
def real : Source 0 :=
  ⟨row1.drawsOn Rime.Strings fun _ => Rime.gaussianSample (32 * row1.V, 1) (row1.V, 1), nonce_zero.choose, (0, 0, 0), 5, 0, 16,
    mem_map _ _ Rime.Live.bounded_zero, mem_unif (β := Rime.Strings) _, nonce_zero.choose_spec, mem_map (uncurry noise) (_, _) noise_zero, count_five,
    ⟨mem_map _ (_, _, _) numbers.1, mem_map _ (_, _, _) numbers.2⟩,
    (PMF.mem_support_map_iff ..).2 ⟨_, mem_map (some ∘ row1.plainPad 10) 0 rfl, rfl⟩, mem_map _ 0 (by decide +kernel)⟩
abbrev plan1 (u : Fin 3) : Plan := ⟨row1, 0, 3, 2, ∅, u, real, 2 ^ 70⟩
theorem helped_played : Helped := fun u h => by
  refine ⟨_, rfl, (plan1 u).Γ, id, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl,
    played_for ⟨strictMono_id, ⟨erase_subset .., by decide +revert⟩, by norm_num, passes_zero (ρ := row1) (by decide),
      fine_of 8184 2112 ?_ (by decide +revert) (by decide +kernel) (by decide), by decide +kernel +revert, by decide +kernel +revert⟩ rfl
      ⟨signed_in strictMono_id rfl, fun e he _ => ?_⟩⟩
  · rw [Plan.w, parts_three 0 (by rw [image_second]; funext p; simp [Row.value, modq]), opened_const]; funext _; decide +kernel +revert
  · have := (List.mem_filter.1 he).1
    simp only [logOf, List.mem_append, List.mem_reverse, List.mem_map, List.not_mem_nil, or_false] at this
    rcases this with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;> exact notMem_erase _ _
end Ogive.Witness.Runs
