import Refine.MoulinMajorityFull.Proof.PackedShapeCalls
import Rust.MoulinMajorityFull.Funs.PackedCommit
open moulin_majority_full.packed.commit
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority Finset
variable {G : Setup} {t : MoulinMajority.Task G}

theorem after_olds (hk : t.slots ≠ 0) : t.afterCommit.partyList = t.partyList.take #t.signers := by
  obtain ⟨S, key, K, k, w, rfl⟩ := Task.packed hk
  rw [← signersSort]; rfl

@[step] theorem commit_kept_spec {c : quorum.Quorum} (h : QuorumIs c t) (hk : t.slots ≠ 0) : kept c ⦃ c' => QuorumIs c' t.afterCommit ⦄ := by
  have hl : c.old.val.length = t.partyList.length := by simpa using congrArg List.length h.old
  have hw : c.w.val ≤ c.old.length := by
    simp only [Code.nums]; rw [h.w, hl]
    have := congrArg List.length (signersSort t); simp [Packed.holders, Task.partyList] at this ⊢; omega
  unfold kept
  step as ⟨s, hs, _⟩
  step as ⟨o, ho⟩
  have hov : o.val = s.val := by rw [ho]
  obtain ⟨S, key, K, k, w, rfl⟩ := Task.packed hk
  refine ⟨rfl, ?_, ?_, h.f, rfl, ?_, ?_, ?_, ?_⟩
  · show List.map (fun x : U8 => x.val) o.val = _
    rw [hov, hs, List.slice, List.drop_zero, Nat.sub_zero, List.map_take, h.old, h.w, after_olds hk, List.map_take]
  · rfl
  · simp [Array.repeat, List.replicate]
  · rfl
  · show (alloc.vec.Vec.len o).val = _
    have e1 : (alloc.vec.Vec.len o).val = c.w.val := by
      simp only [Code.nums] at hw
      simp only [Code.nums, hov, hs, List.slice, List.drop_zero, Nat.sub_zero, List.length_take]; omega
    rw [e1, h.w]; rfl
  · rfl

end Refine.MoulinMajorityFull.Packed
