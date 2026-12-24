import Refine.MoulinMajorityFull.Proof.CheckOddFill
import Refine.MoulinMajorityFull.Proof.CheckTests
import Refine.MoulinMajorityFull.Proof.Class
import Refine.MoulinMajorityFull.Proof.CoordinatorLocal
import Refine.MoulinMajorityFull.Proof.Draw
import Refine.MoulinMajorityFull.Proof.IdentifyBase
import Refine.MoulinMajorityFull.Proof.KeyOpenAt
import Refine.MoulinMajorityFull.Proof.KeyOpenTz
import Refine.MoulinMajorityFull.Proof.KeyStaged
import Refine.MoulinMajorityFull.Proof.LinkSendWait
import Refine.MoulinMajorityFull.Proof.MovedEntry
import Refine.MoulinMajorityFull.Proof.MovedSpec
import Refine.MoulinMajorityFull.Proof.OpenFit
import Refine.MoulinMajorityFull.Proof.OpenSpecEntry
import Refine.MoulinMajorityFull.Proof.PackedShapeCommit
import Refine.MoulinMajorityFull.Proof.QuorumWeight
import Refine.MoulinMajorityFull.Proof.Round
import Refine.MoulinMajorityFull.Proof.Task
import Refine.MoulinMajorityFull.Proof.WireReaders
import Refine.MoulinMajorityFull.Proof.WireRounds
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full

def owedBits (l : List U32) : BitVec UScalarTy.U64.numBits := l.foldl (fun a c => a ||| U64.bv 1#u64 <<< c.val) (U64.bv 0#u64)

theorem owes_loop_spec (checks : Slice U32) (hc : ∀ c ∈ checks.val, c.val < 64) (owed : U64) (k : Usize)
    (hk : k.val ≤ checks.val.length) (ho : owed.bv = owedBits (checks.val.take k.val)) :
    link.Link.owes_loop checks owed k ⦃ r => r.bv = owedBits checks.val ⦄ := by
  unfold link.Link.owes_loop
  refine loop.spec_decr_nat (fun s => checks.val.length - s.2.val)
    (fun s => s.2.val ≤ checks.val.length ∧ s.1.bv = owedBits (checks.val.take s.2.val)) _ _ _ ?_ ⟨hk, ho⟩
  rintro ⟨o, j⟩ ⟨a1, a2⟩
  unfold link.Link.owes_loop.body
  dsimp only at *
  split
  · rename_i hj
    have hj' : j.val < checks.val.length := by simpa using hj
    step*
    · rw [i1_post]; exact hc _ (List.getElem_mem hj')
    refine ⟨by omega, ?_, by omega⟩
    refine owed1_post1.trans ?_
    simp only [a2, i2_post1]
    rw [k1_post, List.take_succ_eq_append_getElem hj']
    simp only [owedBits, List.foldl_append, List.foldl_cons, List.foldl_nil, i1_post]
  · rename_i hj
    have hj' : ¬ j.val < checks.val.length := by simpa using hj
    simp only [spec_ok]
    rw [a2, List.take_of_length_le (by omega)]

theorem owes_five (x : link.Link) (h : x.passed.bv = LinkMath.bitOf true key.CHECKED.val ||| LinkMath.bitOf true key.COINS.val |||
    LinkMath.bitOf true key.LISTS.val ||| LinkMath.bitOf true key.RANGE.val ||| LinkMath.bitOf true key.TIES.val) :
    x.owes (Array.make 5#usize [key.CHECKED, key.COINS, key.LISTS, key.RANGE, key.TIES] (by simp)).to_slice =
      ok (.Ok ()) := by
  unfold link.Link.owes
  obtain ⟨o, ho, hov⟩ := spec_imp_exists (owes_loop_spec
    (Array.make 5#usize [key.CHECKED, key.COINS, key.LISTS, key.RANGE, key.TIES] (by simp)).to_slice
    (by simp [key.CHECKED, key.COINS, key.LISTS, key.RANGE, key.TIES]) 0#u64 0#usize (by simp) (by simp [owedBits]))
  rw [ho, bind_tc_ok]
  have e : x.passed = o := by
    apply (UScalar.eq_equiv_bv_eq _ _).mpr
    simp only [hov, h]
    simp [owedBits, LinkMath.bitOf, key.CHECKED, key.COINS, key.LISTS, key.RANGE, key.TIES]
  simp [core.hint.black_box, e]
end Refine.MoulinMajorityFull
