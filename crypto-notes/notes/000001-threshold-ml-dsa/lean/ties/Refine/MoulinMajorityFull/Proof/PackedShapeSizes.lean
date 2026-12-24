import Quantum.Proof.BaseServe
import Refine.MoulinMajorityFull.Proof.CodeStd
import Refine.MoulinMajorityFull.Proof.PackedShapeIs
import Rust.MoulinMajorityFull.Funs.PackedSizes
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Gauss.Numbers.Bridge
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Proof.Packed.AlgSeats
import MoulinMajority.Proof.Packed.SizeBounds
open MoulinMajority.Check MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority Finset
variable {G : Setup} {t : MoulinMajority.Task G}

@[step] theorem pk_div_ceil_spec (x y : Usize) (hy : 0 < y.val) :
    core.num.Usize.div_ceil x y ⦃ r => r.val = ceilDiv x.val y.val ⦄ := by
  exact Rust.roundUp_spec x y hy

theorem attempts_bounds (ht : Ok t) : 4 ≤ t.attempts ∧ t.attempts ≤ 32 := by
  obtain ⟨S, key, K, k, w, rfl⟩ := Task.packed ht.packed
  obtain ⟨-, -, -, h1, h2, -⟩ := ht.task
  exact ⟨h1, h2⟩

theorem audits_packed (ht : Ok t) : t.audits = max (t.attempts / 4) 4 := by
  rw [Task.audits, if_neg ht.packed, max_comm]

@[step] theorem candidates_packed_spec (tries : Usize) (h : tries.val ≤ 32) :
    audit.candidates task.Kind.Packed tries ⦃ r => r.val = tries.val + max (tries.val / 4) 4 ⦄ := by
  unfold audit.candidates audit.audits
  simp only [task.Kind.Insts.CoreCmpPartialEqKind.eq, Aeneas.Std.Discriminant.read_discriminant, task.Kind.read_discriminant, decide_true, if_true, bind_tc_ok]
  step*
  split <;> (step*; simp_all; try omega)

@[step] theorem sizes_new_spec (ht : Ok t) (tries k : Usize) (h1 : tries.val = t.attempts) (h2 : k.val = t.slots) :
    packed.sizes.PackedSizes.new tries k ⦃ z => SizesIs z t ⦄ := by
  obtain ⟨-, hk2, hk63, -⟩ := seat_counts ht
  obtain ⟨ht4, ht32⟩ := attempts_bounds ht
  have hc : ceilDiv 256 k.val ≤ 128 := by
    unfold ceilDiv; rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; omega
  have hU := Code.usize_big
  have hk0 : 0 < k.val := by omega
  have htr : tries.val ≤ 32 := by omega
  have hT : ceilDiv tries.val k.val ≤ 32 := (per_le_self _ _ hk0).trans htr
  unfold packed.sizes.PackedSizes.new packed.sizes.per
  step as ⟨c, hcv⟩
  step as ⟨groups, hgv⟩
  have hc' : c.val ≤ 128 := by rw [hcv]; exact hc
  have hg' : groups.val ≤ 32 := by rw [hgv]; exact hT
  step as ⟨i, hiv⟩
  have m1 : i.val * tries.val ≤ 1408 * 32 := Nat.mul_le_mul (by omega) htr
  step as ⟨polynomials, hpv⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have m2 : i1.val * i2.val ≤ 1408 * 40 := Nat.mul_le_mul (by omega) (by rw [hi2]; omega)
  step*
  all_goals
    constructor <;> simp_all [polysPerUnit, attemptGroups, polysPerVector, roots, plan, Task.candidates, audits_packed ht]
  all_goals omega
end Refine.MoulinMajorityFull.Packed
