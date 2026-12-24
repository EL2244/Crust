import Sylvanite.Proof.Math.Passwords.BridgeCostHarden
import Sylvanite.Spec.Passwords.HardenRaid
/-! Costs of the raid. -/
namespace Sylvanite.Pw.Raid
open Final Sylvanite.Comp Harden
variable [Channel]
variable {K St SK : Type} {a : Price} (shape : Bytes → Option Shape) (rates : Rate × Rate)

def Job.Small (j : Job St) : Prop := j.p.states.length ≤ 2 ∧ ∀ x, j.kind = .set x → x.length ≤ 32
def Site.Small (s : Site K St SK) : Prop := (∀ j, some j ∈ s.jobs → j.Small) ∧ ∀ o ∈ s.opened, o.secret.length ≤ 32

def Op.cost (a : Price) : Op → ℕ
  | .key => a.gen + a.load
  | .load .. => a.load
  | .corrupt _ => a.corrupt
  | .draw _ | .steal _ => 0
  | .send .. => a.block * 4 + a.eval * 2
  | .enrol .. => a.rand + a.block + a.start * 2
  | .verify .. | .again .. => a.block * 2 + a.start
  | .rekey .. => a.start * 2
  | .deliver .. => a.block * 8 + a.eval * 2 + a.fin * 2 + a.hard + a.rand
  | .reply .. => a.fin * 2 + a.block * 4 + a.hard + a.rand

namespace Site
variable {s : Site K St SK} (h : s.Small)
include h

theorem send_cost (tenant msg n) : Sp a (·.2.Small) (s.send shape rates tenant msg n) (a.block * 4 + a.eval * 2) :=
  (logged_cost (serve_cost shape ..).run _).bind fun ⟨r, _⟩ _ => SP.pure' (by cases r <;> exact h)

theorem begin_cost {c first n} (hf : ∀ w, SpP a (fun o => o.2.1.states.length ≤ 2 ∧ ∀ x, o.2.2 = Kind.set x → x.length ≤ 32)
    (first w) n) : Sp a (·.2.Small) (s.begin c first) n := by
  refine ((web_cost c _).zb fun w _ => hf w).run.bind fun r e => ?_
  rcases r with _ | ⟨m, p, k⟩ <;> refine SP.pure' ⟨fun j m => ?_, h.2⟩ <;>
    rcases List.mem_append.1 m with m | m
  · exact h.1 j m
  · simp at m
  · exact h.1 j m
  · cases List.mem_singleton.1 m; exact e

theorem close_small (j) : (s.close j).Small :=
  ⟨fun x m => h.1 x ((List.mem_or_eq_of_mem_set m).resolve_right (by simp)), h.2⟩

theorem finish_cost {j : Job St} (hj : j.Small) (r x) :
    Sp a (·.2.Small) (s.finish j r x) (a.fin * 2 + a.block * 4 + a.hard + a.rand) := by
  obtain ⟨t, m, p, _ | _ | _⟩ := j
  · exact (enrolled_cost 2 _ hj.1 (hj.2 _ rfl)).run.map fun _ _ => h
  all_goals
    refine (verified_cost 2 _ _ hj.1).run.map fun x e => ⟨h.1, fun o m => (List.mem_append.1 m).elim (h.2 o) fun m => ?_⟩
    cases x <;> simp [Except.toOption] at m
    exact m ▸ e

theorem step_cost (b q) : Sp a (·.2.Small) (Site.step shape rates b q s) (q.cost a) := by
  have job : ∀ {i : ℕ} {j : Job St}, s.jobs[i]?.join = some j → j.Small := fun e =>
    h.1 _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 e))
  cases q <;> simp only [Site.step, Op.cost]
  · refine SP.bind (m := a.gen) (SP.ask _) (fun r _ => ?_) (Nat.le_add_right ..)
    split
    · exact SP.bind (m := a.load) (SP.ask _) (fun r _ => h) (by omega)
    · exact h
  · exact (SP.ask _).map (fun _ _ => h) le_rfl
  · rename_i i
    cases s.secrets[i]?
    · exact h
    · exact (SP.ask _).map (fun _ _ => h) le_rfl
  · exact .ite (fun _ => h) fun _ => (SP.coin _).map fun _ _ => h
  · exact send_cost shape rates h ..
  · refine begin_cost h fun w => (SpP.check ..).zb fun _ e => (SpP.need ..).zb fun _ _ =>
      (enrol_cost shape ..).map (fun _ e' => ⟨e'.1, fun x hx => ?_⟩) le_rfl
    cases hx; rw [e'.2]; simp only [decide_eq_true_eq] at e; split_ifs <;> omega
  · exact begin_cost h fun w => (SpP.need ..).zb fun _ _ =>
      (verify_cost shape ..).map (fun _ e => ⟨e.trans one_le_two, fun _ x => by cases x⟩) le_rfl
  · exact begin_cost h fun w => (SpP.need ..).zb fun _ e => (rekey_cost shape ..).map
      (fun _ e' => ⟨e'.1, fun x hx => by cases hx; exact e'.2 ▸ h.2 _ (List.mem_of_getElem? e)⟩) le_rfl
  · rename_i i _
    cases s.made[i]?
    · exact h
    · refine begin_cost h fun w => (SpP.need ..).zb fun _ _ =>
        (verify_cost shape ..).map (fun _ e => ?_) le_rfl
      exact ⟨e.trans one_le_two, fun _ x => by cases x⟩
  · rename_i i _
    rcases e : s.jobs[i]?.join with _ | j
    · exact h
    refine (send_cost shape rates h ..).bind fun ⟨r, s'⟩ h' => ?_
    cases r
    · exact SP.pure' h'
    · exact (finish_cost (close_small h' i) (job e) ..).map fun _ e => e
  · rename_i i _
    rcases e : s.jobs[i]?.join with _ | j
    · exact h
    exact .ite (fun _ => (finish_cost (close_small h i) (job e) ..).map fun _ e => e) fun _ => h
  · rename_i i
    cases s.made[i]? <;> exact h
end Site

def raid_costed {α} (b) (win : ∀ {K St SK}, α → Site K St SK → Prop) (a : Price) :
    (raid shape rates b win).Costed a 0 (Op.cost a) (fun _ => 0) 0 where
  I _ s := s.Small
  init := ⟨by simp, by simp⟩
  step q _ _ h := Site.step_cost shape rates h b q
  tick _ _ _ h := h

end Sylvanite.Pw.Raid
