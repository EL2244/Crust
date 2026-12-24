import Refine.MoulinMajorityFull.Proof.AuditRowsSum
import Refine.MoulinMajorityFull.Proof.CheckCalls
import Refine.MoulinMajorityFull.Proof.CheckOddFill
import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.Slots
import Rust.MoulinMajorityFull.Funs.PackedCheck
open Common _root_.Rust Moulin MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Moulin.Proof Finset
open Common (Bytes)

def coinVals (M : ℕ → Fp) (Q : ℕ → Fq) (n : ℕ) : Vals :=
  fun g => (M ((if n = 0 then 0 else 8 * n + 8) + g), if n = 0 then Q g else 0)
def coinForm (n : ℕ) : Form := if n = 0 then [(false, 8), (false, 8), (true, 16)] else [(false, 8)]

theorem listed_coins_spec {link2 : link.Link} {c : quorum.Quorum}
    (hcrew : alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link2.quorum = ok c) {inS : Bool}
    (hdl : c.is_dealer link2.place ⦃ b => b = inS ⦄) {own : Slice field.Fp} {N : ℕ} {M : ℕ → Fp}
    (hown : Check.Tab Check.IsP own.val N M) {rq : Slice field.Fq} {Q : ℕ → Fq} (hrq : Check.Tab Check.IsQ rq.val 16 Q)
    (n : Usize) (hn : n.val < 3) (hN : inS = true → 8 * n.val + 16 ≤ N ∧ 24 ≤ N) :
    packed.check.listed_coins (some link2) own rq n ⦃ data => ∃ d : alloc.vec.Vec U8, data.val = [d] ∧
      bytes d.val = if inS then MoulinMajority.pack (coinForm n.val) (coinVals M Q n.val) else [] ⦄ := by
  have hbig := Audit.usize_big
  have hol : own.val.length = N := hown.len
  unfold packed.check.listed_coins
  simp only [hcrew, bind_tc_ok]
  step with hdl as ⟨b, hb⟩
  subst hb
  have one : ∀ e : alloc.vec.Vec U8, (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 1#usize [e] (by simp)))).val = [e] :=
    fun _ => rfl
  cases b
  · simp only [Bool.false_eq_true, if_false, lift, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, one _, by simp [alloc.vec.Vec.new]⟩
  · obtain ⟨hN1, hN2⟩ := hN rfl
    simp only [if_true, core.slice.Slice.is_empty, bind_tc_ok]
    rw [if_neg (by simp [hol]; omega)]
    have e4 (a : ℕ) (y : Vals) (hy : ∀ i < 8, (y i).1 = M (a + i)) :
        MoulinMajority.pack [(false, 8)] (ofP fun i => M (a + i)) = MoulinMajority.pack [(false, 8)] y :=
      Byte.pack_congr _ _ _ (fun i hi => by have : i < 8 := hi; simp [ofP, hy i this])
        fun i hi => absurd hi (by simp [Form.span, span])
    by_cases h0 : n = 0#usize
    · have hn0 : n.val = 0 := by rw [h0]; rfl
      simp only [h0, if_true, bind_tc_ok]
      step as ⟨i, ei⟩
      step as ⟨s, hs, _⟩
      have h1 : Check.Tab Check.IsP s.val 8 (fun k => M (0 + k)) := by
        have := hown.slice (a := 0) (b := 8) (by omega); rw [hs, ei]; simpa using this
      step with Check.write_p h1 (by norm_num) as ⟨w, hw⟩
      unfold packed.check.first_listed
      simp only [secret.Secret.new, secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
      step as ⟨s2, hs2, _⟩
      have h2 : Check.Tab Check.IsP s2.val 8 (fun k => M (8 + k)) := by
        have := hown.slice (a := 8) (b := 16) (by omega); rw [hs2]; simpa using this
      step with Check.write_p h2 (by norm_num) as ⟨w2, hw2⟩
      have l1 : w.val.length ≤ 64 := by rw [Check.length_of_pack hw]; decide
      have l2 : w2.val.length ≤ 64 := by rw [Check.length_of_pack hw2]; decide
      step with Check.joined_spec (alloc.vec.Vec.deref w) (alloc.vec.Vec.deref w2)
        (by simp only [Check.deref_val]; scalar_tac) as ⟨e2, he2⟩
      step with Check.write_q hrq (by norm_num) as ⟨wq, hwq⟩
      have l3 : wq.val.length ≤ 64 := by rw [Check.length_of_pack hwq]; decide
      have l4 : e2.val.length ≤ 128 := by rw [he2]; simp only [Check.deref_val, List.length_append]; omega
      step with Check.joined_spec (alloc.vec.Vec.deref e2) (alloc.vec.Vec.deref wq)
        (by simp only [Check.deref_val]; scalar_tac) as ⟨e3, he3⟩
      simp only [lift, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, one _, ?_⟩
      rw [he3, Check.deref_val, bytes_append, he2, Check.deref_val, Check.deref_val, bytes_append, hw, hw2, Check.deref_val, hwq]
      simp only [show ((0#usize : Usize).val) = 0 from rfl]
      simp [MoulinMajority.pack, skip, span, coinForm, coinVals, ofP, ofQ, List.append_assoc]
    · have hn0 : n.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by simp [h]))
      simp only [h0, if_false]
      step as ⟨i0, ei0⟩
      step as ⟨fst, efst⟩
      step as ⟨i, ei⟩
      step as ⟨s, hs, _⟩
      have h1 : Check.Tab Check.IsP s.val 8 (fun k => M (8 * n.val + 8 + k)) := by
        have := hown.slice (a := 8 * n.val + 8) (b := 8 * n.val + 16) (by omega)
        rw [hs, efst, ei, efst, ei0]; simpa [show 8 * n.val + 8 + 8 = 8 * n.val + 16 by omega] using this
      step with Check.write_p h1 (by norm_num) as ⟨w, hw⟩
      simp only [lift, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, one _, ?_⟩
      rw [hw]
      simp only [coinForm, if_neg hn0]
      exact e4 _ _ (fun i _ => by simp [coinVals, hn0])
end Refine.MoulinMajorityFull.Packed
