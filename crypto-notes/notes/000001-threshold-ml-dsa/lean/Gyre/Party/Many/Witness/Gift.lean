import Gyre.Party.Many.Proof.Gifted
import Gyre.Party.Witness.HonestKept
/-! # The log of a member of a resharing is empty until the member gives -/
noncomputable section
namespace Gyre.Party.Many.Witness
open Common Classical
open Gyre.Party.Witness (answer_eq)
variable {O : Oracles} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {x : Member}

/-- The places of a resharing before the gift: a complaint, the echo before the lock, and the echo after it. -/
def Before (r : Run) : Prop := (r.locked = false ∧ (r.plan = .stop ∨ ∃ v, r.plan = .echo (.lock (.echo (.tell v .stop))))) ∨
  (r.locked = true ∧ ∃ v, r.plan = .echo (.tell v .stop))
/-- A member of a resharing that has not given. -/
structure Waits (x : Member) : Prop where
  kind : x.task.kind = .reshare
  log : x.log = []
  plan : ∀ r, x.phase = .running r → Before r
theorem Waits.empty (h : Waits x) : logOf x = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun e he => ?_
  obtain ⟨a, ha | ha, -⟩ := mem_logOf.1 he
  · obtain ⟨r, ph, ⟨-, lk, pl⟩, -⟩ := mem_gifted.1 ha
    rcases h.plan r ph with ⟨c, -⟩ | ⟨-, _, c⟩
    exacts [by simp [lk] at c, by simp [pl] at c]
  · simp [h.log] at ha
theorem Waits.begin (h : Waits x) (me own got failed D b req) : Waits (x.begin O H E Ends me own got failed D b req).2 := by
  have stop (r : Run) (lk : r.locked = false) : Waits (x.enter O E Ends me req r .stop).2 := ⟨h.kind, h.log, by rintro _ ⟨⟩; exact .inl ⟨lk, .inl rfl⟩⟩
  unfold Member.begin
  dsimp only
  generalize List.mapM (m := Option) _ _ = o
  rcases o with _ | v
  · exact stop _ rfl
  rw [Option.elim_some]
  split_ifs
  · exact stop _ rfl
  unfold Task.program
  rw [h.kind]
  split
  any_goals contradiction
  · exact ⟨h.kind, h.log, by rintro _ ⟨⟩; exact .inl ⟨rfl, .inr ⟨_, rfl⟩⟩⟩
  · exact stop _ rfl
/-- One message leaves the member waiting, or the reply is its gift and the log holds the view of the gift. -/
theorem Waits.handle (h : Waits x) {id kind b rep y} (e : x.handle O H E Ends (some id) kind b = .ok (rep, y)) :
    Waits y ∨ ∃ r v, rep = x.give O id r v ∧ logOf y = [(x.batch.sid, r.view, 0)] := by
  have bg : ∀ {own got failed D b req}, (pure (x.begin O H E Ends (some id) own got failed D b req) : Reply) = .ok (rep, y) → Waits y := fun e => by
    obtain rfl : _ = y := congrArg Prod.snd (Except.ok.inj e)
    exact h.begin ..
  have run {r} (p : x.phase = .running r) (e : x.run O E Ends (some id) r kind b = .ok (rep, y)) :
      Waits y ∨ ∃ r v, rep = x.give O id r v ∧ logOf y = [(x.batch.sid, r.view, 0)] := by
    have t := h.plan r p
    unfold Member.run at e
    rcases t with ⟨lk, pl | ⟨v, pl⟩⟩ | ⟨lk, v, pl⟩ <;> simp only [bind, Except.bind, Option.elim, lk, pl] at e <;> repeat' split at e
    all_goals first | contradiction | (cases e; done) | exact .inl (answer_eq e ▸ h) | (cases e; exact .inl h) |
      (cases e; exact .inl ⟨h.kind, h.log, by
        rintro _ ⟨⟩; first | exact h.plan r p | exact .inl ⟨rfl, .inl rfl⟩ | exact .inl ⟨rfl, .inr ⟨_, rfl⟩⟩⟩) | cases ‹Engine.Plan.echo _ = .echo _›
    · cases e; exact .inl ⟨h.kind, h.log, by rintro _ ⟨⟩; exact .inr ⟨rfl, _, rfl⟩⟩
    · rw [Member.enter, if_pos h.kind] at e
      cases e
      exact .inr ⟨_, _, rfl, by simp [logOf, gifted, Member.at', h.kind, h.log]⟩
  unfold Member.handle Member.start Member.test Member.answered at e
  simp only [bind, Except.bind] at e
  repeat' split at e
  all_goals first | (cases e; done) | exact .inl (answer_eq e ▸ h) | exact run (by assumption) e | exact .inl (bg e) |
    (cases e; refine .inl ⟨h.kind, h.log, fun _ e => ?_⟩; cases e; done) |
    (have := h.plan _ ‹x.phase = _›; cases e; refine .inl ⟨h.kind, h.log, fun _ e => ?_⟩; cases e; exact this)
/-- Witness for the rule on protection. A member that joins a resharing waits. While it waits its log is empty, and a message ends the wait only if the
reply is the member's gift. Then the log holds the batch, the view of the gift and the count 0. -/
theorem logs_gift : (∀ me task i link held fresh z, join O me task i link held fresh = some z → task.kind = .reshare → Waits z.1) ∧
    ∀ x, Waits x → logOf x = [] ∧ ∀ id kind b rep y, x.handle O H E Ends (some id) kind b = .ok (rep, y) →
      Waits y ∨ ∃ r v, rep = x.give O id r v ∧ logOf y = [(x.batch.sid, r.view, 0)] :=
  ⟨fun _ _ _ _ _ _ _ h k => by
    simp only [join] at h
    split_ifs at h
    cases h
    exact ⟨k, rfl, nofun⟩, fun _ h => ⟨h.empty, fun _ _ _ _ _ => h.handle⟩⟩
end Gyre.Party.Many.Witness
