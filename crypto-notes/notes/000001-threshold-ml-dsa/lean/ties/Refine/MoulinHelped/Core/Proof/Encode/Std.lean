import Refine.MoulinCore.Proof.Secret
import Refine.MoulinHelped.Core.Proof.Encode.Math
/-! # Calls of the standard library, read on bytes -/
namespace Refine.Helped.Code
open Rust hiding slice_eq array_eq
open moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core
open Common (Bytes)

export Rust (usize_big usize_small vec_mk_val deref_val with_capacity_val to_slice_val vec_len_val usize_cast_u64 nums extend_spec to_vec_spec vec_clone array_clone branch_some branch_none from_residual_eq try_none try_some)
attribute [scoped simp] to_slice_val

/-- A secret vector of bytes grows as a vector does. -/
@[scoped step] theorem secret_extend_spec (v : alloc.vec.Vec U8) (s : Slice U8) (h : v.val.length + s.val.length ≤ Usize.max) :
    secret.SecretVec.extend_from_slice U8.Insts.ZeroizeDefaultIsZeroes v s ⦃ r => alloc.vec.Vec.val r = v.val ++ s.val ⦄ := by
  unfold secret.SecretVec.extend_from_slice secret.SecretVec.room
  simp only [bind_tc_ok]
  step as ⟨r, e⟩
  exact e

theorem slice_eq (a b : Slice U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = ok (decide (Rust.bytes a.val = Rust.bytes b.val)) := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 a b
    fun x y => by simp)
  rw [e, Bool.eq_iff_iff.2 (h.trans ((Slice.eq_iff a b).trans (Rust.bytes_inj.symm.trans decide_eq_true_iff.symm)))]
theorem slice_ne (a b : Slice U8) : core.cmp.PartialEq.ne.trait_default
    (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) a b = ok (decide (Rust.bytes a.val ≠ Rust.bytes b.val)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, slice_eq]
theorem shared_ne (a b : Slice U8) : core.cmp.impls.PartialEqShared.ne
    (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) a b = ok (decide (Rust.bytes a.val ≠ Rust.bytes b.val)) := by
  simp [core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default, slice_eq]

theorem vb_between (l : List U8) (a b : ℕ) : Rust.bytes (l.slice a b) = between (Rust.bytes l) a b := by simp [List.slice, between, Rust.bytes_take, Rust.bytes_drop]
theorem vb_getD {l : List U8} {i : ℕ} (h : i < l.length) : ((Rust.bytes l).getD i 0).val = l[i].val := by
  simp [Rust.bytes, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
theorem toLE_vb (n : ℕ) (x : BitVec (8 * n)) : Rust.bytes (x.toLEBytes.map (@UScalar.mk .U8)) = MoulinHelped.le n x.toNat := Rust.toLE_bytes n x
end Refine.Helped.Code
