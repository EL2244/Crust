import Ml87.Glaze.Common.Tools.Prog
import Ml87.Glaze.Joined.Statement.Trials
-- A copy of `Glaze.Joined.Proof.Trials.Logs` at the constants of ML-DSA-87.
/-! # The log under another rule for the test -/
noncomputable section
namespace Glaze.Game.Joined.Trials
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
variable {Γ : Setting} {τ : Testing} {S : Session Γ}

def relog (τ' : Testing) (w : Log (scheme₂ Γ τ S)) : Log (scheme₂ Γ τ' S) :=
  ⟨w.pub, w.events.map fun | .step i run x y n => .step i run x y n | .corrupt i => .corrupt i⟩
variable (τ' : Testing) (Qa Qs : ℕ) (w : Log (scheme₂ Γ τ S))
theorem started_eq : w.Started = (relog τ' w).Started := by
  funext i n t
  simp only [Log.Started, relog, List.mem_map, eq_iff_iff]
  refine ⟨fun ⟨o, m, h⟩ => ⟨o, m, _, h, rfl⟩, fun ⟨o, m, e, h, c⟩ => ?_⟩
  cases e <;> cases c
  exact ⟨_, _, h⟩
theorem corrupt_eq : w.Corrupt = (relog τ' w).Corrupt := by
  funext i
  simp only [Log.Corrupt, relog, List.mem_map, eq_iff_iff]
  exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨e, h, c⟩ => by cases e <;> cases c; exact h⟩
theorem noted_eq : w.Noted = (relog τ' w).Noted := by
  funext i n y
  simp only [Log.Noted, relog, List.mem_map, eq_iff_iff]
  refine ⟨fun ⟨x, o, m, h, k⟩ => ⟨_, _, m, ⟨_, h, rfl⟩, k⟩, fun ⟨x, o, m, ⟨e, h, c⟩, k⟩ => ?_⟩
  cases e <;> cases c
  exact ⟨_, _, _, h, k⟩
theorem party_eq : w.Party = (relog τ' w).Party := rfl
theorem honest_eq : (model₂ Γ τ S Qa Qs).Honest w = (model₂ Γ τ' S Qa Qs).Honest (relog τ' w) := by
  funext h c; simp only [Model.Honest, party_eq τ' w, corrupt_eq τ' w, noted_eq τ' w]; rfl
theorem enough_eq : (model₂ Γ τ S Qa Qs).Enough w = (model₂ Γ τ' S Qa Qs).Enough (relog τ' w) := by
  funext h p; simp only [Model.Enough, honest_eq τ' Qa Qs w]
theorem agreed_eq : (model₂ Γ τ S Qa Qs).Agreed w = (model₂ Γ τ' S Qa Qs).Agreed (relog τ' w) := by
  funext s h n; simp only [Model.Agreed, enough_eq τ' Qa Qs w, party_eq τ' w, started_eq τ' w]
theorem reach_eq : (model₂ Γ τ S Qa Qs).Reach w = (model₂ Γ τ' S Qa Qs).Reach (relog τ' w) := by
  funext s h₀ h
  refine propext ⟨fun l => ?_, fun l => ?_⟩
  · induction l with
    | first => exact .first
    | next _ a ih => exact .next ih (agreed_eq τ' Qa Qs w ▸ a)
  · induction l with
    | first => exact .first
    | next _ a ih => exact .next ih ((agreed_eq τ' Qa Qs w).symm ▸ a)
theorem line_eq : (model₂ Γ τ S Qa Qs).Line w = (model₂ Γ τ' S Qa Qs).Line (relog τ' w) := by
  funext s h₀ h
  refine propext ⟨fun l => ?_, fun l => ?_⟩
  · induction l with
    | first => exact .first
    | next _ a c b ih => exact .next ih (agreed_eq τ' Qa Qs w ▸ a) c (started_eq τ' w ▸ noted_eq τ' w ▸ b)
  · induction l with
    | first => exact .first
    | next _ a c b ih => exact .next ih ((agreed_eq τ' Qa Qs w).symm ▸ a) c ((started_eq τ' w).symm ▸ (noted_eq τ' w).symm ▸ b)
theorem protects_eq : (model₂ Γ τ S Qa Qs).Protects w = (model₂ Γ τ' S Qa Qs).Protects (relog τ' w) := by
  funext s h; simp only [Model.Protects, Model.Fit, Log.Born, honest_eq τ' Qa Qs w, reach_eq τ' Qa Qs w, party_eq τ' w, started_eq τ' w, noted_eq τ' w]; rfl
theorem approved_eq : w.Approved = (relog τ' w).Approved := by funext c r; simp only [Log.Approved, party_eq τ' w, started_eq τ' w]
theorem answered_eq : w.Answered = (relog τ' w).Answered := by
  funext c r; simp only [Log.Answered, Log.Released, party_eq τ' w, started_eq τ' w, noted_eq τ' w]
theorem echoed_eq : w.Echoed = (relog τ' w).Echoed := by funext c r; simp only [Log.Echoed, party_eq τ' w, noted_eq τ' w]
theorem new_eq : (model₂ Γ τ S Qa Qs).New w = (model₂ Γ τ' S Qa Qs).New (relog τ' w) := by
  funext did x level f; simp only [Model.New, Model.Trivial, enough_eq τ' Qa Qs w, honest_eq τ' Qa Qs w, echoed_eq τ' w, answered_eq τ' w, line_eq τ' Qa Qs w]
/-- The verdict reads the log alone. -/
theorem goal_eq (l f) (g : Config (scheme₂ Γ τ S)) :
    (model₂ Γ τ S Qa Qs).unapproved l f g = (model₂ Γ τ' S Qa Qs).unapproved l f ⟨relog τ' g.log, g.state, g.shared⟩ := by
  simp only [Model.unapproved, Model.forged, Model.valid, protects_eq τ' Qa Qs g.log, new_eq τ' Qa Qs g.log, approved_eq τ' g.log]
def asked : List (Sid × Order Γ) := w.events.filterMap fun | .step _ _ (.inr (.list id _ B)) _ _ => some (id, B) | _ => none
def answered : List (Sid × ℕ) := w.events.filterMap fun | .step _ _ (.inr (.answer id b ..)) (.inner (.response _)) _ => some (id, b) | _ => none
theorem asked_eq : asked (relog τ' w) = asked w := by
  simp only [asked, relog, List.filterMap_map]
  refine congrArg (List.filterMap · w.events) (funext fun e => ?_)
  rcases e with ⟨_, _, x | x, _, _⟩ | _ <;> try rfl
  cases x <;> rfl
theorem answered_eq' : answered (relog τ' w) = answered w := by
  simp only [answered, relog, List.filterMap_map]
  refine congrArg (List.filterMap · w.events) (funext fun e => ?_)
  rcases e with ⟨_, _, x | x, y, _⟩ | _ <;> try rfl
  cases x <;> try rfl
  cases y <;> first | rfl | (rename_i y; cases y <;> rfl)
theorem allows_list (i run id T B) : (model₂ Γ τ S Qa Qs).allows w i run (.inr (.list id T B)) =
    (∑ p ∈ insert (id, B) (asked w).toFinset, p.2.size ≤ Qa ∧ ∀ p ∈ asked w, p.2.sn = B.sn → p.2.file = B.file) := rfl
theorem allows_answer (i run id b ls m) : (model₂ Γ τ S Qa Qs).allows w i run (.inr (.answer id b ls m)) = ((insert (id, b) (answered w).toFinset).card ≤ Qs) := rfl
theorem allows_eq : (model₂ Γ τ S Qa Qs).allows w = (model₂ Γ τ' S Qa Qs).allows (relog τ' w) := by
  funext i run x
  rcases x with x | x
  · rfl
  cases x <;> first | rfl | rw [allows_list, allows_list, asked_eq] | rw [allows_answer, allows_answer, answered_eq']

/-- The game's answers, where the steps of honest parties meet the rule `τ'`. -/
def twin : (x : Move (scheme₂ Γ τ S)) → Config (scheme₂ Γ τ S) → Prog _ (Hashes₂ Γ) (x.Reply × Config (scheme₂ Γ τ S))
  | .step i run x, g =>
    if ¬ g.log.Corrupt i ∧ (model₂ Γ τ S Qa Qs).allows g.log i run x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t) then do
      let ((y, s), z) ← ((scheme₂ Γ τ S).step i run x (← sample (scheme₂ Γ τ S).coins) (g.state i)).serve ((scheme₂ Γ τ' S).link g.log.Corrupt i) g.shared
      pure (some y, ⟨g.log.add (.step i run x y.1 y.2), @update _ _ (fun a b => Classical.propDecidable (a = b)) g.state i s, z⟩)
    else pure (none, g)
  | x, g => (model₂ Γ τ S Qa Qs).answer x g
theorem twin_self (x) (g : Config (scheme₂ Γ τ S)) : twin τ Qa Qs x g = (model₂ Γ τ S Qa Qs).answer x g := by cases x <;> rfl
/-- The calls of the adversary run no test. -/
theorem ideal_eq {bad : Party Γ.ρ → Prop} {c : Option (Party Γ.ρ)} (h : ∀ i ∈ c, bad i) (x z) : ideal₂ τ S bad c x z = ideal₂ τ' S bad c x z := by
  rcases x with x | x | x
  · rfl
  · rfl
  cases x <;> try rfl
  have no : ¬ ∃ i ∈ c, ¬ bad i := fun ⟨i, a, b⟩ => b (h i a)
  simp only [ideal₂, board, if_neg no]
def moved : (x : Move (scheme₂ Γ τ S)) → Prog (Move (scheme₂ Γ τ' S)) Move.Reply x.Reply
  | .oracle x => call (Q := Move (scheme₂ Γ τ' S)) (.oracle x) | .step i run x => call (Q := Move (scheme₂ Γ τ' S)) (.step i run x)
  | .ideal c x => call (Q := Move (scheme₂ Γ τ' S)) (.ideal c x) | .corrupt _ => pure none
def reconf (g : Config (scheme₂ Γ τ S)) : Config (scheme₂ Γ τ' S) := ⟨relog τ' g.log, g.state, g.shared⟩
theorem twin_moved (x) (g : Config (scheme₂ Γ τ S)) :
    (fun r => (r.1, reconf τ' r.2)) <$> twin τ' Qa Qs x g = (moved τ' x).serve (model₂ Γ τ' S Qa Qs).answer (reconf τ' g) := by
  rcases x with y | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · rfl
  · simp only [twin, Model.answer, moved, serve_call, corrupt_eq τ' g.log, started_eq τ' g.log, allows_eq τ' Qa Qs g.log]
    split
    · next h =>
      refine .trans ?_ (if_pos h).symm
      simp only [map_bind, map_pure]
      exact bind_congr fun _ => bind_congr fun ⟨⟨_, _⟩, _⟩ => rfl
    · next h => exact .trans rfl (if_neg h).symm
  · simp only [twin, Model.answer, moved, model₂, Model.static, false_and, if_false]; rfl
  · simp only [twin, Model.answer, moved, serve_call]
    split
    · next h =>
      refine .trans ?_ (if_pos (corrupt_eq τ' g.log ▸ h)).symm
      simp only [Functor.map_map, reconf, ← corrupt_eq τ' g.log, ideal_eq τ' h]
    · next h => exact .trans rfl (if_neg (corrupt_eq τ' g.log ▸ h)).symm
/-- The game of the recast adversary, on the states of the first game. -/
theorem game_twin (C) (A : Adversary (scheme₂ Γ τ S) (Forgery (types Γ))) :
    (model₂ Γ τ' S Qa Qs).game C ((model₂ Γ τ' S Qa Qs).unapproved 0) (recast A) = (scheme₂ Γ τ S).setup >>= fun x =>
      (A (x.1, fun i => if i ∈ C then some (x.2.1 i) else none)).serve (twin τ' Qa Qs) ⟨⟨x.1, C.toList.map .corrupt⟩, x.2.1, x.2.2⟩ >>= fun r =>
        (model₂ Γ τ S Qa Qs).unapproved 0 r.1 r.2 := by
  simp only [Model.game, Model.play, LawfulMonad.bind_assoc]
  refine bind_congr fun a => bind_congr fun z => ?_
  simp only [pure_bind]
  have e (p : Prog (Move (scheme₂ Γ τ S)) Move.Reply (Forgery (types Γ))) (g) : (p.serve (twin τ' Qa Qs) g >>= fun r => (model₂ Γ τ S Qa Qs).unapproved 0 r.1 r.2) =
      (p.via (moved τ')).serve (model₂ Γ τ' S Qa Qs).answer (reconf τ' g) >>= fun r => (model₂ Γ τ' S Qa Qs).unapproved 0 r.1 r.2 := by
    rw [serve_via, ← serve_abs (reconf τ') (twin_moved τ' Qa Qs), bind_map_left]
    exact bind_congr fun r => goal_eq ..
  rw [e]
  refine congrArg (· >>= _) (congrArg₂ _ rfl ?_)
  simp only [reconf, relog, List.map_map]; rfl

end Glaze.Game.Joined.Trials
