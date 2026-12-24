import Refine.GyreHelpedBatch.Proof.Circuit.Model
import GyreHelped.Engine.Proof.Deal.Maps
/-! # Constants and single cells -/
noncomputable section
namespace Refine.GyreHelpedBatch.Attempt
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open _root_.GyreHelped.Engine.Circuit hiding Natural Tables Prepares Counts Reads Degrees Live Draws
open _root_.GyreHelped.Ahead (BitPlace TritPlace)
open List (ofFn)

open Aeneas.Std.WP
@[simp] theorem n1_val : key.N1.val = 1280 := by simp [key.N1]
@[simp] theorem n2_val : key.N2.val = 1536 := by simp [key.N2]
@[simp] theorem width_val : circuit.WIDTH.val = 23 := by simp [circuit.WIDTH]
@[step] theorem xi_cands : circuit.XI_CANDIDATES ⦃ r => r.val = 1292 ⦄ := by
  have := n1_val; have := n2_val; have := width_val; unfold circuit.XI_CANDIDATES; step*
@[step] theorem r_cands : circuit.R_CANDIDATES ⦃ r => r.val = 1550 ⦄ := by
  have := n1_val; have := n2_val; have := width_val; unfold circuit.R_CANDIDATES; step*
@[step] theorem cands_spec : circuit.CANDIDATES ⦃ r => r.val = 2842 ⦄ := by
  have := n1_val; have := n2_val; have := width_val; unfold circuit.CANDIDATES; step*
@[step] theorem m_bits : circuit.M_BITS ⦃ r => r.val = 65366 ⦄ := by
  have := n1_val; have := n2_val; have := width_val; unfold circuit.M_BITS; step*
@[step] theorem u_bits : circuit.U_BITS ⦃ r => r.val = 73046 ⦄ := by
  have := n1_val; have := n2_val; have := width_val; unfold circuit.U_BITS; step*
@[step] theorem p_bits : circuit.P_BITS ⦃ r => r.val = 79190 ⦄ := by
  have := n1_val; have := n2_val; have := width_val; unfold circuit.P_BITS; step*
@[step] theorem test_bits : circuit.TEST_BITS ⦃ r => r.val = 80726 ⦄ := by
  have := n1_val; have := n2_val; have := width_val; unfold circuit.TEST_BITS; step*
@[step] theorem bits_spec : circuit.BITS ⦃ r => r.val = 85334 ⦄ := by
  have := n1_val; have := n2_val; have := width_val; unfold circuit.BITS; step*
@[step] theorem trits_spec : circuit.TRITS ⦃ r => r.val = 5632 ⦄ := by
  have := n1_val; have := n2_val; have := width_val; unfold circuit.TRITS; step*
@[step] theorem tests_spec : circuit.TESTS ⦃ r => r.val = 4608 ⦄ := by
  have := n1_val; have := n2_val; have := width_val; unfold circuit.TESTS; step*
theorem width_mul (j : Usize) (h : j.val < 2 ^ 20) : circuit.WIDTH * j ⦃ r => r.val = circuit.WIDTH.val * j.val ⦄ :=
  Usize.mul_spec (by have := Usize.bounds_eq; rw [width_val]; scalar_tac)
section
variable {T : Type} [Inhabited T]
/-- A read of a cell. -/
theorem at_spec (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i ⦃ x => x = v.val[i.val]! ⦄ := by
  rw [alloc.vec.Vec.index_slice_index]; exact vec_get v i h
/-- A write of a cell. -/
theorem put_spec (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i ⦃ x back =>
      x = v.val[i.val]! ∧ ∀ y, (back y).val = v.val.set i.val y ⦄ := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  refine spec_mono (alloc.vec.Vec.index_mut_usize_spec v i h) ?_
  rintro ⟨x, back⟩ ⟨e, rfl⟩
  exact ⟨by rw [e, getElem!_pos], fun y => by simp⟩
end
theorem zeros_spec (n : Usize) : alloc.vec.from_elem core.clone.CloneU32 0#u32 n ⦃ v => v.val = List.replicate n.val 0#u32 ⦄ :=
  spec_mono (alloc.vec.from_elem_spec _ _ n rfl) fun _ h => h.1
theorem is_lit {n : ℕ} {a : U32} (h : a.val = n) (hn : n < q) : Is a (n : Fq) := by rw [Is, h, ZMod.val_natCast, Nat.mod_eq_of_lt hn]
theorem pow_is (i : Usize) (h : i.val < 23) : 1#u32 <<< i ⦃ r => Is r ((2 : Fq) ^ i.val) ⦄ := by
  step as ⟨r, e⟩
  have : 2 ^ i.val ≤ 2 ^ 22 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e' : r.val = 2 ^ i.val := by rw [e, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)]
  simpa using is_lit e' (by unfold q; omega)
/-- The lengths of the lists of a state. -/
theorem Fix.len {κ t A kid x} (h : Fix κ t A kid x) : x.bit.val.length = 85334 ∧ x.delta.val.length = 85334 * κ ∧
    x.delta_point.val.length = 85334 ∧ x.root.val.length = 4608 * κ ∧ x.trit.val.length = 5632 ∧ x.over_s.val.length = 5632 ∧
    x.over_s2.val.length = 5632 ∧ x.t.val.length = 2842 ∧ x.pick_xi.val.length = 1280 * κ ∧ x.pick_r.val.length = 1536 * κ ∧
    x.same_xi.val.length = 1280 ∧ x.same_r.val.length = 1536 ∧ x.d.val.length = 1536 * κ ∧ x.void.val.length = κ := by
  simpa using h.lens
/-- A public value that is the same in all lanes is that value at each point. -/
theorem at_const {κ : ℕ} (h1 : 1 ≤ κ) (h2 : κ ≤ 128) (t c : Fq) : At κ t (fun _ => c) = c := by
  have := Lagrange.sum_basis (s := univ) (lanePt_injective (κ := κ) (by unfold q; omega)).injOn ⟨⟨0, h1⟩, mem_univ _⟩
  rw [at_eq, ← Finset.sum_mul, ← Polynomial.eval_finset_sum]
  simp only [laneBasis_eq]
  rw [this, Polynomial.eval_one, one_mul]
end Refine.GyreHelpedBatch.Attempt
