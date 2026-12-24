import Ml87.Glaze.Joined.Proof.Engine.Machine
-- A copy of `Glaze.Joined.Proof.Engine.Relog` at the constants of ML-DSA-87.
/-! # The log under another session -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
variable {Γ : Setting} {τ : Testing} {S : Session Γ}

def relog (S' : Session Γ) (w : Log (scheme₂ Γ τ S)) : Log (scheme₂ Γ τ S') :=
  ⟨w.pub, w.events.map fun | .step i run x y n => .step i run x y n | .corrupt i => .corrupt i⟩
variable (S' : Session Γ) (Qa Qs : ℕ) (w : Log (scheme₂ Γ τ S))
theorem started_eq : w.Started = (relog S' w).Started := by
  funext i n t
  simp only [Log.Started, relog, List.mem_map, eq_iff_iff]
  refine ⟨fun ⟨o, m, h⟩ => ⟨o, m, _, h, rfl⟩, fun ⟨o, m, e, h, c⟩ => ?_⟩
  cases e <;> cases c
  exact ⟨_, _, h⟩
theorem corrupt_eq : w.Corrupt = (relog S' w).Corrupt := by
  funext i
  simp only [Log.Corrupt, relog, List.mem_map, eq_iff_iff]
  exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨e, h, c⟩ => by cases e <;> cases c; exact h⟩
theorem noted_eq : w.Noted = (relog S' w).Noted := by
  funext i n y
  simp only [Log.Noted, relog, List.mem_map, eq_iff_iff]
  refine ⟨fun ⟨x, o, m, h, k⟩ => ⟨_, _, m, ⟨_, h, rfl⟩, k⟩, fun ⟨x, o, m, ⟨e, h, c⟩, k⟩ => ?_⟩
  cases e <;> cases c
  exact ⟨_, _, _, h, k⟩
theorem party_eq : w.Party = (relog S' w).Party := rfl
theorem honest_eq : (model₂ Γ τ S Qa Qs).Honest w = (model₂ Γ τ S' Qa Qs).Honest (relog S' w) := by
  funext h c; simp only [Model.Honest, party_eq S' w, corrupt_eq S' w, noted_eq S' w]; rfl
theorem enough_eq : (model₂ Γ τ S Qa Qs).Enough w = (model₂ Γ τ S' Qa Qs).Enough (relog S' w) := by
  funext h p; simp only [Model.Enough, honest_eq S' Qa Qs w]
theorem agreed_eq : (model₂ Γ τ S Qa Qs).Agreed w = (model₂ Γ τ S' Qa Qs).Agreed (relog S' w) := by
  funext s h n; simp only [Model.Agreed, enough_eq S' Qa Qs w, party_eq S' w, started_eq S' w]
theorem reach_eq : (model₂ Γ τ S Qa Qs).Reach w = (model₂ Γ τ S' Qa Qs).Reach (relog S' w) := by
  funext s h₀ h
  refine propext ⟨fun l => ?_, fun l => ?_⟩
  · induction l with
    | first => exact .first
    | next _ a ih => exact .next ih (agreed_eq S' Qa Qs w ▸ a)
  · induction l with
    | first => exact .first
    | next _ a ih => exact .next ih ((agreed_eq S' Qa Qs w).symm ▸ a)
theorem line_eq : (model₂ Γ τ S Qa Qs).Line w = (model₂ Γ τ S' Qa Qs).Line (relog S' w) := by
  funext s h₀ h
  refine propext ⟨fun l => ?_, fun l => ?_⟩
  · induction l with
    | first => exact .first
    | next _ a c b ih => exact .next ih (agreed_eq S' Qa Qs w ▸ a) c (started_eq S' w ▸ noted_eq S' w ▸ b)
  · induction l with
    | first => exact .first
    | next _ a c b ih => exact .next ih ((agreed_eq S' Qa Qs w).symm ▸ a) c ((started_eq S' w).symm ▸ (noted_eq S' w).symm ▸ b)
theorem protects_eq : (model₂ Γ τ S Qa Qs).Protects w = (model₂ Γ τ S' Qa Qs).Protects (relog S' w) := by
  funext s h; simp only [Model.Protects, Model.Fit, Log.Born, honest_eq S' Qa Qs w, reach_eq S' Qa Qs w, party_eq S' w, started_eq S' w, noted_eq S' w]; rfl
theorem approved_eq : w.Approved = (relog S' w).Approved := by funext c r; simp only [Log.Approved, party_eq S' w, started_eq S' w]
theorem answered_eq : w.Answered = (relog S' w).Answered := by
  funext c r; simp only [Log.Answered, Log.Released, party_eq S' w, started_eq S' w, noted_eq S' w]
theorem echoed_eq : w.Echoed = (relog S' w).Echoed := by funext c r; simp only [Log.Echoed, party_eq S' w, noted_eq S' w]
theorem new_eq : (model₂ Γ τ S Qa Qs).New w = (model₂ Γ τ S' Qa Qs).New (relog S' w) := by
  funext did x level f; simp only [Model.New, Model.Trivial, enough_eq S' Qa Qs w, honest_eq S' Qa Qs w, echoed_eq S' w, answered_eq S' w, line_eq S' Qa Qs w]
def asked : List (Sid × Order Γ) := w.events.filterMap fun | .step _ _ (.inr (.list id _ B)) _ _ => some (id, B) | _ => none
def answered : List (Sid × ℕ) := w.events.filterMap fun | .step _ _ (.inr (.answer id b ..)) (.inner (.response _)) _ => some (id, b) | _ => none
theorem asked_eq : asked (relog S' w) = asked w := by
  simp only [asked, relog, List.filterMap_map]
  refine congrArg (List.filterMap · w.events) (funext fun e => ?_)
  rcases e with ⟨_, _, x | x, _, _⟩ | _ <;> try rfl
  cases x <;> rfl
theorem answered_eq' : answered (relog S' w) = answered w := by
  simp only [answered, relog, List.filterMap_map]
  refine congrArg (List.filterMap · w.events) (funext fun e => ?_)
  rcases e with ⟨_, _, x | x, y, _⟩ | _ <;> try rfl
  cases x <;> try rfl
  cases y <;> first | rfl | (rename_i y; cases y <;> rfl)
theorem allows_list (i run id T B) : (model₂ Γ τ S Qa Qs).allows w i run (.inr (.list id T B)) =
    (∑ p ∈ insert (id, B) (asked w).toFinset, p.2.size ≤ Qa ∧ ∀ p ∈ asked w, p.2.sn = B.sn → p.2.file = B.file) := rfl
theorem allows_answer (i run id b ls m) : (model₂ Γ τ S Qa Qs).allows w i run (.inr (.answer id b ls m)) = ((insert (id, b) (answered w).toFinset).card ≤ Qs) := rfl
theorem allows_eq : (model₂ Γ τ S Qa Qs).allows w = (model₂ Γ τ S' Qa Qs).allows (relog S' w) := by
  funext i run x
  rcases x with x | x
  · rfl
  cases x <;> first | rfl | rw [allows_list, allows_list, asked_eq] | rw [allows_answer, allows_answer, answered_eq']

theorem verdict_eq (f) : verdict τ Qa Qs f (relog S' w) = verdict τ Qa Qs f w := by
  simp only [verdict, Model.valid, protects_eq S' Qa Qs w, new_eq S' Qa Qs w, approved_eq S' w]
theorem allowed_eq (C i run x) : Allowed τ C Qa Qs (relog S' w) i run x = Allowed τ C Qa Qs w i run x := by
  simp only [Allowed, started_eq S' w, allows_eq S' Qa Qs w]
theorem goal_eq (f) (g : Config (scheme₂ Γ τ S)) : (model₂ Γ τ S Qa Qs).unapproved 0 f g = verdict τ Qa Qs f g.log := by
  simp only [Model.unapproved, Model.forged, verdict, map_eq_pure_bind]

end Glaze.Game.Joined.OnEngine
