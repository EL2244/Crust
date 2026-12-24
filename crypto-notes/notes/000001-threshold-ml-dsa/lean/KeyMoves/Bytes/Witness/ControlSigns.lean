import KeyMoves.Bytes.Witness.ControlKit
import KeyMoves.Bytes.Proof.HopsForge

/-! # Control: the term for signatures is needed

* `lax_told`: where each signature passes, one test of a signature tells the worlds apart with chance 1, and all premises hold.
* `eufs_needed`: the claim `Realizes` without its terms of EUF-CMA security is false.

The frame has one honest place and no slot, and no step of the protocol runs. -/
noncomputable section
namespace KeyMoves.Bytes.Witness
open Finset Function Common
open KeyMoves.Witness (T₀ rings_ok)

abbrev laxFrame := small 1 0 (toy false true)
/-- A judge tests the string 0 as a signature under the key of place 0, which has signed nothing. -/
def judge : @Network T₀ Prop := fun P => (·.isSome = true) <$> call (.check ⟨⟨0, false⟩, 0, [some (P.ek 0, P.vk 0)]⟩ 1 .none 0)

theorem lax_told : Premises laxFrame (picks laxFrame) judge (2 / 2305843009213693951) (2 / 2305843009213693951) (1 / 2305843009213693951) (1 / 2 ^ 256) 1 0 4 0 0 0 ∧
    realChance (realCode (F := laxFrame) (picks laxFrame) judge) = 1 ∧ idealChance (idealCode (F := laxFrame) (picks laxFrame) judge) = 0 ∧
    ccas (realCode (F := laxFrame) (picks laxFrame) judge) = 0 ∧ rest laxFrame (1 / 2 ^ 256) 1 0 4 ≤ 1 / 2 ^ 200 := by
  refine ⟨⟨inferInstance, toy_spread _ _, fun _ => rings_ok, picks_ok _, fun P => ?_, fun P => ?_, fun P => ?_⟩, real_all toy_signs fun keys coins links t sign => ⟨_, rfl, rfl⟩,
    ideal_none toy_signs fun keys links t kem sign => ⟨_, rfl, ?_⟩, ?_, rest_tiny (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  iterate 2 exact ⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · exact ⟨⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩
  · have (d : ℕ) : (forged laxFrame (pub keys links) ([], []) ((pub keys links).vk 0) d 0).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff_exists_mem]; exact ⟨(0, d, 0), mem_forged.2 ⟨Nat.one_pos, rfl, rfl, List.not_mem_nil, rfl⟩⟩
    show ¬ (if some (true && (false || (forged laxFrame (pub keys links) ([], []) ((pub keys links).vk 0) _ 0).isEmpty)) = some true then _ else none : @Answer T₀).isSome = true
    rw [this]; simp
  · have : IsEmpty laxFrame.Slot := ⟨fun x => x.2.1.elim0⟩
    exact Fintype.sum_empty _
/-- **The claim without the terms for signatures is false.** -/
theorem eufs_needed : ¬ RealizesWithOnly ccas := fun h => by
  obtain ⟨a, b, c, d, e⟩ := lax_told
  have := h _ _ _ _ _ _ _ _ _ _ _ _ _ _ a
  simp only [b, c, d] at this
  norm_num at this e; linarith

end KeyMoves.Bytes.Witness
