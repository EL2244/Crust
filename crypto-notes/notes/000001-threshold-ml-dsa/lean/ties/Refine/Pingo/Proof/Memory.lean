import Refine.Pingo.Proof.Wire.Reader
import Rust.PingoKeys.Funs.Memory
/-! # Blocks that the allocator may refuse in Rust, and that it always grants in the model (space_eq) -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
namespace Mem

theorem space_eq (T : Type) (n : Usize) : memory.space T n = ok (.Ok (alloc.vec.Vec.with_capacity T n)) := by
  simp only [memory.space, alloc.vec.Vec.try_reserve_exact, bind_tc_ok, uncurry_apply_pair, core.result.Result.is_ok, if_true, alloc.vec.Vec.with_capacity]
theorem zeros_spec {T : Type} (c : core.clone.Clone T) (n : Usize) (x : T) (h : c.clone x = ok x) :
    memory.zeros c n x ⦃ r => ∃ v, r = .Ok v ∧ v.val = List.replicate n.val x ⦄ := by
  simp only [memory.zeros, space_eq, bind_tc_ok, branch_ok]
  step with alloc.vec.Vec.resize_spec c _ n x h as ⟨v, hv⟩
  exact ⟨_, rfl, by simpa [List.resize, alloc.vec.Vec.with_capacity] using hv⟩
theorem room_spec {T : Type} (c : core.clone.Clone T) (zi) (n : Usize) (x : T) (h : c.clone x = ok x) :
    memory.room c zi n x ⦃ r => ∃ v, r = .Ok v ∧ v.val.val = List.replicate n.val x ⦄ := by
  unfold memory.room
  refine spec_bind (zeros_spec c n x h) ?_
  rintro _ ⟨v, rfl, hv⟩
  simp only [branch_ok, bind_tc_ok, zeroize.Zeroizing.new]
  exact (spec_ok _).2 ⟨_, rfl, hv⟩
theorem copy_spec (x : Slice U8) : memory.copy x ⦃ r => ∃ v, r = .Ok v ∧ v.val = x.val ⦄ := by
  simp only [memory.copy, space_eq, bind_tc_ok, branch_ok]
  refine spec_bind (extend_spec _ x (by simp [alloc.vec.Vec.with_capacity])) fun v hv => ?_
  exact (spec_ok _).2 ⟨_, rfl, by simpa [alloc.vec.Vec.with_capacity] using hv⟩
theorem copy_eq (x : Slice U8) : memory.copy x = (do let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 x; ok (.Ok v)) := by
  obtain ⟨_, e, v, rfl, hv⟩ := spec_imp_exists (copy_spec x)
  obtain ⟨w, e', hw⟩ := spec_imp_exists (to_vec_spec x)
  rw [e, e', bind_tc_ok, show v = w from (alloc.vec.Vec.eq_iff ..).2 (hv.trans hw.symm)]

end Mem
end Refine.Pingo
