import Refine.MoulinMajorityFull.Proof.AuditRowsSum
import Refine.MoulinMajorityFull.Proof.CheckOddFill
import Refine.MoulinMajorityFull.Proof.CheckSizes
import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.FieldWide
import Refine.MoulinMajorityFull.Proof.FipsBitsMath
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.Slots
import Rust.MoulinMajorityFull.Funs.PackedCheck
open MoulinMajority MoulinMajority.Check MoulinMajority.Packed
open moulin_majority_full.hadamard
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Moulin.Proof Finset

theorem packed_products_spec {G : Setup} {t : MoulinMajority.Task G} (tries k : Usize) (htr : tries.val = t.attempts) (hk : k.val = t.slots)
    (hk0 : 0 < t.slots) (hk1 : t.slots ≤ 256) (hK : t.attempts ≤ 64) :
    packed.check.packed_products tries k ⦃ p => p.val = (plan t).products ⦄ := by
  have hs : SYLVESTER.val = 256 := by unfold SYLVESTER; rfl
  have hc : ceilDiv 256 t.slots ≤ 256 := Nat.div_le_of_le_mul (by omega)
  have hg : ceilDiv t.attempts t.slots ≤ 64 := Nat.div_le_of_le_mul (by omega)
  have hbig := Audit.usize_big
  unfold packed.check.packed_products
  step as ⟨c, ec⟩
  rw [hs, hk] at ec
  step as ⟨g, eg⟩
  rw [htr, hk] at eg
  step as ⟨i, ei⟩
  have hi1 : i.val * c.val ≤ 902 * 256 := by rw [ei, ec]; exact Nat.mul_le_mul (by norm_num) hc
  step as ⟨i1, ei1⟩
  have hi2 : i1.val * tries.val ≤ 902 * 256 * 64 := by rw [ei1, htr]; exact Nat.mul_le_mul hi1 hK
  step as ⟨i2, ei2⟩
  step as ⟨i3, ei3⟩
  step as ⟨i4, ei4⟩
  step as ⟨i5, ei5⟩
  step as ⟨fst, efst⟩
  step as ⟨i6, ei6⟩
  have hP : (plan t).products = max (82 * polysPerVector t + 3457 * attemptGroups t + polysPerUnit t + 1) (2816 * t.attempts) := rfl
  simp only [polysPerVector, attemptGroups, polysPerUnit] at hP
  have hf : fst.val = 82 * 11 * ceilDiv 256 t.slots * t.attempts +
      3457 * ceilDiv t.attempts t.slots + ceilDiv 256 t.slots + 1 := by
    rw [efst, ei5, ei4, ei3, ei2, ei1, ei, ec, eg, htr]
  have h6 : i6.val = 2816 * t.attempts := by rw [ei6, htr]
  split_ifs with hgt
  · have h' : i6.val < fst.val := by scalar_tac
    refine (spec_ok _).2 ?_
    rw [hP, hf]
    rw [max_eq_left (by rw [h6, hf] at h'; linarith)]
    ring
  · have h' : fst.val ≤ i6.val := by scalar_tac
    step as ⟨i7, ei7⟩
    rw [hP, ei7, htr]
    rw [max_eq_right (by rw [h6, hf] at h'; linarith)]
end Refine.MoulinMajorityFull.Packed
