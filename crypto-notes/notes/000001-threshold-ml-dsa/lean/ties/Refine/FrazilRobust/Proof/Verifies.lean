import Refine.FrazilRobust.Proof.Verifies.Office
namespace Refine.FrazilRobust.Proof
open Tasks

theorem verifies_holds [frazil_robust.Ext] : Verifies := fun g t B R O F T => by
  obtain ⟨side, job⟩ := tasked_iff.1 T
  have few : card O.named ≤ g.profile.f.val := le_of_add_le_left F.queue.2.2.2.2.2
  have idle : At g O.task O.beside O.named { O with work := .none } := ⟨rfl, rfl, rfl, side, Nat.and_self _, few⟩
  refine ⟨fun x e => ?_, fun n short x e => ?_, fun l x N e => ?_⟩
  · unfold Office.resume at e
    cases k : need .. <;> rw [k] at e <;> cases e
    exact (At.next (O := { O with signing := true, work := .none }) idle.same).1
  · unfold Office.prepare at e
    cases k : O.order .. <;> rw [k] at e <;> cases e
    have free : O.work = .none := by_contra fun a => by
      simp only [Office.order, need] at k
      rw [if_neg fun c => c.1 (.inr a)] at k
      cases k
    refine And.left (At.send (g := g) (μ := O.task) (β := O.beside) (m := O.named) ?_ fun _ => nofun)
    exact ⟨free, rfl, rfl, side, idle.named⟩
  have stays : (¬ O.broken → O.Tasked) ∧ O.named &&& O.named = O.named ∧ card O.named ≤ g.profile.f.val := ⟨fun _ => T, Nat.and_self _, few⟩
  unfold rounds at e
  rw [acts_bind, acts_get, Aeneas.Std.bind_tc_ok] at e
  obtain ⟨_, _, u, ⟨⟩⟩ | ⟨_, _, u, e⟩ := acts_ok e <;> obtain ⟨_, k, ⟨⟩⟩ := inside_ok u
  · exact ⟨stays.1, stays.2.1, stays.2.2, nofun⟩
  obtain ⟨busy, -⟩ | ⟨-, ⟨⟩⟩ := test_ok k
  obtain ⟨_, _, u, ⟨⟩⟩ | ⟨y, _, u, e⟩ := acts_ok e <;> obtain ⟨_, k, ⟨⟩⟩ := inside_ok u
  · exact ⟨stays.1, stays.2.1, stays.2.2, nofun⟩
  have fit : FitWork g t O.asked O.beside.isSome O.work := F.work.1.resolve_right fun a => busy a.2
  obtain ⟨β, heard, same⟩ := idle.gather l
  have fine : Fine g O.task O.named y := heard.go job (same ▸ fit) _ y k
  split at e
  · obtain ⟨_, _, u, _⟩ | ⟨_, _, u, e⟩ := acts_ok e <;> cases ok_inj u
    cases ok_inj e
    exact ⟨fun a => (a ‹_ ∧ _›.1).elim, fine.2.1, fine.2.2.1, nofun⟩
  · obtain ⟨_, _, u, _⟩ | ⟨_, _, u, e⟩ := acts_ok e <;> cases ok_inj u
    cases ok_inj e
    exact ⟨fun _ => fine.1, fine.2.1, fine.2.2.1, fun σ n u a => fine.2.2.2 σ n u (Except.ok.inj a)⟩

end Refine.FrazilRobust.Proof
