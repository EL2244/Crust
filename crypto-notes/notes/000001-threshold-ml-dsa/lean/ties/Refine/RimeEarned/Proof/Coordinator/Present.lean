import Refine.RimeEarned.Proof.Lists
/-! # Empty replies -/
noncomputable section
namespace Refine.RimeEarned.Co
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq vi IsMatrix)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group} {T : Type}

theorem present_spec (v : Slice (alloc.vec.Vec U8)) :
    coordinator.present v ⦃ (Gives (fun _ _ => [] ∉ owned v.val) · (need ([] ∉ owned v.val) .nobody)) ⦄ := by
  unfold coordinator.present coordinator.present_loop
  refine spec_bind (all_loop _ (fun l => (v.val[l]!).val ≠ []) 0#usize v.len true (by simp) ?_ ?_) fun b hb => ?_
  · intro l it it' a _ hl e
    unfold coordinator.present_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (Basics.slice_index v l (by simpa using hl)) fun c hc => ?_
    step as ⟨d, hd⟩
    rw [← hc]; simp [hd]
  · intro it it' a e
    simp [coordinator.present_loop.body, e]
  · have e : b = true ↔ [] ∉ owned v.val := by
      rw [hb, owned, List.mem_map]
      refine ⟨fun h ⟨c, hc, z⟩ => ?_, fun h => ⟨rfl, fun j _ hj z => h ⟨_, Basics.get_mem (by simpa using hj), by rw [z]; rfl⟩⟩⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      have := h.2 j (by simp) (by simpa using hj)
      rw [getElem!_pos v.val j hj] at this
      exact this (by simpa [bytes] using z)
    split <;> rename_i c
    · rw [spec_ok, need_pos (e.1 c)]; exact e.1 c
    · rw [spec_ok, need_neg (mt e.2 c)]; rfl
end Refine.RimeEarned.Co
