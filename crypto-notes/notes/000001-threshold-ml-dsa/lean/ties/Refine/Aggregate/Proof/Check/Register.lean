import Refine.Aggregate.Proof.Check.Open

namespace Refine.Aggregate.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.Entries Aggregate.Iop.KeyLists aggregate_verify Refine.Aggregate.Math.Check
open aggregate_verify.forms.two_layer (Asked)
open aggregate_verify.signers (Signers)
open aggregate_verify.api.need (Need)

theorem list_clone (z : alloc.vec.Vec U64) : (core.clone.CloneallocvecVec core.clone.CloneU64).clone z = ok z := by
  obtain ⟨s, e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU64.clone) (s := z.slice) fun _ _ => rfl)
  simp only [alloc.vec.CloneVec.clone, e, bind_tc_ok]

theorem list_shift (d : U8) (h : d.val = 0 ∨ d.val = 2) : 1#usize <<< d ⦃ k => k.val = 2 ^ d.val ⦄ := by
  have hs : 2 ^ 32 ≤ Usize.size := by
    rw [Usize.size, Usize.numBits, UScalarTy.numBits]
    exact Nat.pow_le_pow_right (by simp) (by cases System.Platform.numBits_eq <;> omega)
  have hb : d.val < UScalarTy.Usize.numBits := by
    rw [UScalarTy.numBits]; cases System.Platform.numBits_eq <;> omega
  step as ⟨k, hk⟩
  rcases h with q | q <;> rw [hk, q, Nat.mod_eq_of_lt (by simp; omega)] <;> simp

end Refine.Aggregate.Check
