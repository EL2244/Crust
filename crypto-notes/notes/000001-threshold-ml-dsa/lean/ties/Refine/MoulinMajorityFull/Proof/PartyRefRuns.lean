import Refine.MoulinMajorityFull.Proof.PartyRefRunsDrop
import Rust.MoulinMajorityFull.Funs.SignerParty
open moulin_majority_full.participant moulin_majority_full.signer.party
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Classical Aeneas.Std.WP
namespace RefRuns

variable (X : MoulinMajority.Rust.Ext)

theorem mapIs_empty {K V K' V' A : Type} (o : LinearOrder K) (key : K → K') (R : V → V' → Prop) :
    Rel.MapIs o key R (⟨[]⟩ : alloc.collections.btree.map.BTreeMap K V A) (fun _ => none) :=
  ⟨List.Pairwise.nil, fun _ => .none, fun _ _ => rfl⟩

theorem sound_ref {p : Participant} {q : QM} (hp : MIs X p q) :
    (haveI := X; Participant.sound p) ⦃ y => ResIs (fun _ _ => True) y.1 q.sound.1 ∧ MIs X y.2 q.sound.2 ⦄ := by
  unfold MIs at hp ⊢
  unfold Participant.sound PartyQ.sound
  simp only [guard.clear, core.result.Result.is_err, bind_tc_ok, host.Host.sound, hp.host,
    Bool.false_eq_true, if_false]
  cases hs : q.host.sound
  · simp only [Bool.false_eq_true, if_false, bind_tc_ok, if_true, alloc.collections.btree.map.BTreeMapKVGlobal.new,
      spec_ok]
    exact ⟨rfl, { hp with host := rfl, waiting := mapIs_empty _ _ _, ready := mapIs_empty _ _ _ }⟩
  · simp only [if_true, bind_tc_ok, Bool.false_eq_true, if_false, spec_ok]
    exact ⟨trivial, hp⟩

theorem drop_steps_ref {p : Participant} {q : QM} (hp : MIs X p q) (r : participant.Run)
    (hn : p.waiting.items.length ≤ Usize.max) :
    (haveI := X; Participant.drop_steps p r) ⦃ p' => MIs X p' (q.dropSteps (Rel.num r)) ⦄ := by
  unfold MIs at hp ⊢
  unfold Participant.drop_steps
  simp only [alloc.collections.btree.map.BTreeMap.iter, bind_tc_ok]
  refine spec_bind (refruns_drop_loop r p.waiting.items (alloc.vec.Vec.new _) (by simpa using hn)) fun g hg => ?_
  refine spec_bind (refruns_forget p hp.waiting (alloc.vec.Vec.deref g)) fun p1 hp1 => ?_
  obtain ⟨e1, hw1⟩ := hp1
  have hr1 : Rel.MapIs Rel.runOrder Rel.num Eq p1.ready q.ready := by rw [e1]; exact hp.ready
  refine spec_bind (Rel.MapIs.remove Rel.num_inj Rel.run_cmp hr1 r) fun y hy => ?_
  obtain ⟨-, hy⟩ := hy
  obtain ⟨o', bm⟩ := y
  refine (spec_ok _).2 ?_
  have hg' : (alloc.vec.Vec.deref g).val = owned r p.waiting.items := by
    simp [alloc.vec.Vec.deref, hg]
  rw [e1] at hw1 ⊢
  refine ⟨hp.host, hp.committee, hp.keyGens, hp.messages, hp.phases, hp.approvals, ?_, hy, hp.started⟩
  convert hw1 using 1
  funext c
  simp only [PartyQ.dropSteps, hg']
  cases hx : q.waiting c with
  | none => simp
  | some x =>
    have := refruns_owned_iff (fun v x h => h.1) hp.waiting r hx
    by_cases h : c = Rel.num r ∨ x.1 = Rel.num r
    · simp [h, this.2 h]
    · have hn' : c ∉ List.map Rel.num (owned r p.waiting.items) := fun h' => h (this.1 h')
      simp only [hn', if_false, h]

theorem end_ref {p : Participant} {q : QM} (hp : MIs X p q) (r : participant.Run) (hn : p.waiting.items.length ≤ Usize.max) :
    (haveI := X; Participant.«end» p r) ⦃ p' => MIs X p' (q.dropSteps (Rel.num r)) ⦄ := by
  unfold Participant.«end»; exact drop_steps_ref X hp r hn

theorem signer_end_ref {p : Signer} {q : QS} (hp : SIs X p q) (h : signer.party.Run)
    (hn : p.participant.waiting.items.length ≤ Usize.max) :
    (haveI := X; Signer.«end» p h) ⦃ p' => SIs X p' (q.endRun (handle h)).2 ⦄ := by
  unfold SIs at hp ⊢
  obtain ⟨i, r⟩ := h
  unfold Signer.«end» Signer.own SignerQ.endRun SignerQ.own
  simp only [handle]
  by_cases hi : i = p.number
  · have hq : UScalar.val i = q.number := by rw [hi]; exact hp.number
    simp only [hi, if_true, bind_tc_ok, ← hq, Std.uncurry_apply_pair]
    refine spec_bind (end_ref X hp.party r hn) fun m hm => (spec_ok _).2 ?_
    exact { hp with party := hm, number := rfl }
  · have hq : UScalar.val i ≠ q.number := fun e => hi (UScalar.eq_of_val_eq (e.trans hp.number.symm))
    simp only [hi, if_false, bind_tc_ok, hq, spec_ok, Std.uncurry_apply_pair]
    exact hp
end RefRuns
end Refine.MoulinMajorityFull
