import Sylvanite.Spec.Code.BridgeDefs
import Mathlib.Tactic.IntervalCases
/-! Appending a slice to a byte vector, and copying a slice into one. -/
open Aeneas Aeneas.Std sylvanite_bridge Result

namespace Sylvanite.Impl.Bridge

theorem extend_spec (v : Buf) (s : Str) (h : v.length + s.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  obtain ⟨s', e, rfl⟩ := WP.spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := s) fun _ _ => rfl)
  rw [dif_pos h]
  split <;> rename_i q <;> rw [e] at q <;> simp_all

theorem to_vec_spec (s : Str) : alloc.slice.Slice.to_vec core.clone.CloneU8 s ⦃ v => v.val = s.val ⦄ :=
  WP.spec_mono (alloc.slice.Slice.to_vec_spec _ s fun _ _ => rfl) fun v h => by rw [h]; rfl

end Sylvanite.Impl.Bridge
