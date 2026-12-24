import Refine.SeedEngine.Witness.Run
import Refine.SeedEngine.Witness.Plans.Quarters
import Refine.SeedEngine.Statement.OnSlots
import Refine.SeedEngine.Proof.Keys.Keyed
/-! # A plan with parts and claims by slot keeps the rules, and a target joins on it -/
noncomputable section
namespace Refine.SeedEngine.Batch.Witness
open Aeneas Aeneas.Std Rust seed_engine OnSlots
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof

instance spreadsOn (f : Folds) : Decidable (BySlot f) := by unfold BySlot; infer_instance
set_option synthInstance.maxSize 2048 in
instance partsFit (P : Plan) : Decidable (PartsOk P) := by unfold PartsOk; dsimp only; infer_instance
instance slotPlaced (P : Plan) (f : Folds) (a : Alone) : Decidable (Check.Slots.Placed P f a) :=
  decidable_of_iff (_ ∧ _ ∧ _) ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩
instance overK (P : Plan) (f : Folds) (a : Alone) : Decidable (Check.Slots.OverField P f Check.checkK a) := by
  have h : Check.Slots.OverField P f Check.checkK a ↔ Check.Slots.OverField P f Check.checkK a := .rfl
  conv at h => rhs; unfold Check.Slots.OverField Check.groups Check.smallProducts; rw [takes_eq, @ite_inst _ (Check.checkK.small = .Large)]
  exact decidable_of_iff' _ h
def bySlot : Folds := quarters.folds.val[0]!
def single : Folds := quarters.folds.val[1]!
theorem two : quarters.folds.val = [bySlot, single] := rfl
theorem quarters_run : Runnable quarters ∧ Flows quarters := by
  have a : BySlot bySlot := by decide +kernel
  have b : ¬ BySlot single := by decide +kernel
  refine ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, rfl⟩,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  rw [two]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  constructor
  · rw [if_pos a]
    have each : ∀ x ∈ bySlot.by_slot.val, Check.Slots.Placed quarters bySlot x ∧ Check.Slots.OverField quarters bySlot Check.checkK x := by decide +kernel
    exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, each⟩,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · rw [if_neg b]
    have c : Check.FoldsOk Check.checkF quarters { single with further := us [45] } := by decide +kernel
    refine ⟨⟨rfl, rfl, ?_⟩, by decide +kernel, nofun⟩
    show Check.FoldsOn quarters single Check.checkF
    rw [Check.FoldsOn, if_neg (by decide +kernel)]
    exact ⟨⟨_, c⟩, rfl, by decide +kernel⟩

theorem joins_covering (aes : Cipher) {P : Plan} (h : Runnable P) (o : Flows P) (cov : P.covered = true) {j : ℕ} (hj : j ∈ allTargets P) :
    ∃ x, OnSlots.Reached aes x ∧ x.plan = P ∧ x.stage = .Joined := by
  have lt := h.plain.target_lt hj
  have := h.plain.n_le
  obtain ⟨k0, F, e1, e2⟩ := Refine.SeedEngine.Witness.fits P.terms h.plain.terms (u ⟨j, by omega⟩) lt
  let k : keys.Keys := { k0 with tag := { k0.tag with digest := v [0#u8] } }
  have K : Paired k := ⟨⟨F.keyed.1, F.keyed.2, F.keyed.3, F.keyed.4, F.keyed.5, F.keyed.6⟩, F.pairs, F.either.marks.1⟩
  replace e1 : k.terms = P.terms := e1
  replace e2 : k.me = _ := e2
  have me : k.me.val = j := by rw [e2]; rfl
  obtain ⟨q, s, A, b, a1, a2, a3⟩ := admits h.plain.toFramed e1 (me ▸ hj)
  exact ⟨_, .start k s q (.new U8) P _ _ K h o (by simp [b]) ((if_pos ⟨by simp [cov, k, v], F.tag.2.2.1⟩).trans
    (if_pos ⟨A, e1.symm, a1, a2, a3, (guardedAs_plain F.plain).2 h.unguarded⟩)), rfl, rfl⟩
theorem onSlotsMet_holds : OnSlots.Met := fun aes => by
  obtain ⟨x, R, e, s⟩ := joins_covering aes quarters_run.1 quarters_run.2 rfl (j := 0) (by decide +kernel)
  refine ⟨x, R, e ▸ quarters_run.2, s, ?_⟩
  rw [e]
  decide +kernel

end Refine.SeedEngine.Batch.Witness
