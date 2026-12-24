import Refine.MoulinMajorityFull.Proof.PackedShapeCommit
import Refine.MoulinMajorityFull.Proof.WireRounds
open moulin_majority_full.packed.commit moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G}

@[step] theorem commit_committed_spec {c : Quorum} (h : QuorumIs c t) :
    committed c ⦃ l => ∃ f, l.val = [f] ∧ ∀ n kept, FieldIs t n kept f (if t.slots = 0 then
      .echo (nameOf .Committed) t.partyList t.partyList else .echo (nameOf .Committed) (sideParties t .Old) (targetParties t .Signers)) ⦄ := by
  unfold committed
  simp only [task.Kind.Insts.CoreCmpPartialEqKind.eq, bind_tc_ok]
  by_cases hk : t.slots = 0
  · have hkind : c.kind ≠ task.Kind.Packed := by rw [h.kind]; exact fun e => (kindOf_packed.1 e) hk
    rw [if_neg (by cases e : c.kind <;> simp_all [Aeneas.Std.Discriminant.read_discriminant, task.Kind.read_discriminant])]
    refine spec_mono (rounds_empty_zero (G := G) _) fun l ⟨f, e, hf⟩ => ⟨f, e, fun n kept => by rw [if_pos hk]; exact hf t n kept hk⟩
  · have hkind : c.kind = task.Kind.Packed := by rw [h.kind]; exact kindOf_packed.2 hk
    rw [if_pos (by rw [hkind]; simp)]
    refine spec_mono (rounds_between_spec (G := G) _ _ _) fun l ⟨f, e, hf⟩ => ⟨f, e, fun n kept => by
      rw [if_neg hk]; exact hf t n kept (fun _ => ⟨fun e => Side.noConfusion e, fun e => Side.noConfusion e⟩)⟩
end Refine.MoulinMajorityFull.Packed
