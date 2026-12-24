import Aggregate.Circuit.Proof.Chi.RingInst
import Aggregate.Circuit.Proof.Chi.Row
import Aggregate.Circuit.Statement.Bits
import Aggregate.Outer.Statement.Rounds
import Refine.Aggregate.Proof.Std
import Rust.Std.SpecIter
namespace Refine.Aggregate.Table
open Aeneas Aeneas.Std Result Aeneas.Std.WP

theorem extend_spec {T : Type} (inst : core.clone.Clone T) (v : alloc.vec.Vec T) (s : Slice T)
    (h : ∀ x, inst.clone x = ok x) (hl : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice inst v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  have ⟨s', hs, e⟩ := spec_imp_exists (Slice.clone_spec (clone := inst.clone) (s := s) fun x _ => h x)
  rw [dif_pos (by simpa using hl)]
  split
  · rename_i t ht
    simp only [hs] at ht
    simp at ht
    subst ht
    simp [e]
  · rename_i ht; simp [hs] at ht
  · rename_i ht; simp [hs] at ht

theorem saturating_sub_val (x y : Usize) : (core.num.Usize.saturating_sub x y).val = x.val - y.val := by
  simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub, UScalar.val, Nat.zero_max]
  exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) x.bv.isLt))

end Refine.Aggregate.Table
