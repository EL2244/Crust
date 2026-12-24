import Refine.MoulinMajorityFull.Proof.PackedCheckTailParts
open MoulinMajority.Check moulin_majority_full.field
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Moulin.Proof Finset

theorem sub_lists_spec {k1U : Usize} {x : Slice field.Kp} {columns : Slice Usize} {a : Usize} {tail : Slice field.Kp}
    {c : Usize} {k1 k2 m : ℕ} {X T : ℕ → MoulinMajority.Check.Kp} (hk1 : k1U.val = k1) (h1 : 0 < k1) (hx : Check.Tab Check.Is4 x.val (k1 * k2) X)
    (hc : columns.val.map (·.val) = (List.range m).map fun o => (a.val + o) % k2) (ht : Check.Tab Check.Is4 tail.val m T)
    (hcc : c.val < 8) (hk : 0 < k2) (hat : a.val + m ≤ k1 * k2) (hmk : m ≤ k2) (hb : k1 * k2 < 2 ^ 31) :
    packed.products.sub_lists k1U x columns a tail c ⦃ r =>
      Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from r.1).val (k1 * m)
        (fun p => X (k2 * (p / m) + (a.val + p % m) % k2)) ∧
      Check.Tab Check.IsP (show alloc.vec.Vec field.Fp from r.2).val (k1 * m)
        (fun p => if p / m = (a.val + p % m) / k2 then coords (T (p % m)) ⟨c.val, hcc⟩ else 0) ⦄ := by
  have hbig := Audit.usize_big
  have hxl := hx.len
  have hcl : columns.val.length = m := by have := congrArg List.length hc; simpa using this
  have hmk1 : k1 * m ≤ k1 * k2 := Nat.mul_le_mul_left _ hmk
  unfold packed.products.sub_lists
  step as ⟨k2U, ek2⟩
  have hk2 : k2U.val = k2 := by rw [ek2, hk1]; simp only [Slice.len_val, hxl]; exact Nat.mul_div_cancel_left _ h1
  step as ⟨i1, ei1⟩
  simp only [secret.Secret.new, bind_tc_ok]
  step as ⟨i2, ei2⟩
  step with alloc.vec.from_elem_spec field.Fp.Insts.CoreCloneClone field.Fp.ZERO i2 rfl as ⟨v1, ev1, _⟩
  have hwl : columns.len.val = m := by simp [hcl]
  obtain ⟨xs, exs, hxs⟩ := spec_imp_exists (sub_x_loop (col := fun o => (a.val + o) % k2) (k2U := k2U) (widthU := columns.len)
    (k1U := k1U) hx hc (fun o _ => Nat.mod_lt _ hk) hk2 hwl hk1 (by omega) (by omega)
    (xs0 := alloc.vec.Vec.with_capacity field.Kp i1) rfl)
  simp only [exs, bind_tc_ok]
  have hz : Check.Tab Check.IsP (show alloc.vec.Vec field.Fp from v1).val (k1 * m) fun _ => 0 := by
    rw [show (show alloc.vec.Vec field.Fp from v1).val = _ from ev1, ei2, hk1]
    simp only [Slice.len_val, hcl]
    exact Check.Tab.replicate fun _ _ => ⟨fp_zero.1, fp_zero.2⟩
  obtain ⟨ys, eys, hys⟩ := spec_imp_exists (sub_y_loop ht (a := a) (c := c) (k2U := k2U) (widthU := columns.len) hk2 hwl hcc hk
    hat hmk hb hz)
  simp only [eys, bind_tc_ok]
  exact (spec_ok _).2 ⟨hxs, hys⟩
end Refine.MoulinMajorityFull.Packed
