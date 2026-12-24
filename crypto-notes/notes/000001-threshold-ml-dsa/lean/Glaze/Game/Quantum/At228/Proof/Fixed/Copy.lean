import Glaze.Game.Quantum.At228.Statement.Fixed
import Common.Tools.Prog
import Glaze.Game.Proof.Fixed.Copy

/-! # With exact draws the copy runs as the protocol itself -/
namespace Glaze.Game.At228.Fixed.Copy
export Glaze.Game.Fixed.Copy (back₂ step₂_back)
end Glaze.Game.At228.Fixed.Copy
noncomputable section
namespace Glaze.Game.At228.Fixed
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
namespace Copy
variable {Γ : Setting}

section Logs
variable (D : Draws Γ.ρ Γ.R) (Qa Qs Qr : ℕ) (w : Log (Draws.scheme D))
theorem started_eq : w.Started = ((Draws.log D) w).Started := by
  funext i n t
  simp only [Log.Started, Draws.log, List.mem_map, eq_iff_iff]
  refine ⟨fun ⟨o, m, h⟩ => ⟨o, m, _, h, rfl⟩, fun ⟨o, m, e, h, c⟩ => ?_⟩
  cases e <;> cases c
  exact ⟨_, _, h⟩
theorem corrupt_eq : w.Corrupt = ((Draws.log D) w).Corrupt := by
  funext i
  simp only [Log.Corrupt, Draws.log, List.mem_map, eq_iff_iff]
  exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨e, h, c⟩ => by cases e <;> cases c; exact h⟩
theorem noted_eq : w.Noted = ((Draws.log D) w).Noted := by
  funext i n y
  simp only [Log.Noted, Draws.log, List.mem_map, eq_iff_iff]
  refine ⟨fun ⟨x, o, m, h, k⟩ => ⟨_, _, m, ⟨_, h, rfl⟩, k⟩, fun ⟨x, o, m, ⟨e, h, c⟩, k⟩ => ?_⟩
  cases e <;> cases c
  exact ⟨_, _, _, h, k⟩
theorem party_eq : w.Party = ((Draws.log D) w).Party := rfl
theorem honest_eq : ((Draws.model D) Qa Qs Qr).Honest w = (model₃ Γ Qa Qs Qr).Honest ((Draws.log D) w) := by
  funext h c; simp only [Model.Honest, party_eq, corrupt_eq, noted_eq]; rfl
theorem enough_eq : ((Draws.model D) Qa Qs Qr).Enough w = (model₃ Γ Qa Qs Qr).Enough ((Draws.log D) w) := by
  funext h p; simp only [Model.Enough, honest_eq]
theorem agreed_eq : ((Draws.model D) Qa Qs Qr).Agreed w = (model₃ Γ Qa Qs Qr).Agreed ((Draws.log D) w) := by
  funext s h n; simp only [Model.Agreed, enough_eq, party_eq, started_eq]
theorem reach_eq : ((Draws.model D) Qa Qs Qr).Reach w = (model₃ Γ Qa Qs Qr).Reach ((Draws.log D) w) := by
  funext s h₀ h
  refine propext ⟨fun l => ?_, fun l => ?_⟩
  · induction l with
    | first => exact .first
    | next _ a ih => exact .next ih (agreed_eq D Qa Qs Qr w ▸ a)
  · induction l with
    | first => exact .first
    | next _ a ih => exact .next ih ((agreed_eq D Qa Qs Qr w).symm ▸ a)
theorem line_eq : ((Draws.model D) Qa Qs Qr).Line w = (model₃ Γ Qa Qs Qr).Line ((Draws.log D) w) := by
  funext s h₀ h
  refine propext ⟨fun l => ?_, fun l => ?_⟩
  · induction l with
    | first => exact .first
    | next _ a c b ih => exact .next ih (agreed_eq D Qa Qs Qr w ▸ a) c (started_eq D w ▸ noted_eq D w ▸ b)
  · induction l with
    | first => exact .first
    | next _ a c b ih => exact .next ih ((agreed_eq D Qa Qs Qr w).symm ▸ a) c ((started_eq D w).symm ▸ (noted_eq D w).symm ▸ b)
theorem protects_eq : ((Draws.model D) Qa Qs Qr).Protects w = (model₃ Γ Qa Qs Qr).Protects ((Draws.log D) w) := by
  funext s h; simp only [Model.Protects, Model.Fit, Log.Born, honest_eq, reach_eq, party_eq, started_eq, noted_eq]; rfl
theorem approved_eq : w.Approved = ((Draws.log D) w).Approved := by funext c r; simp only [Log.Approved, party_eq, started_eq]
theorem answered_eq : w.Answered = ((Draws.log D) w).Answered := by
  funext c r; simp only [Log.Answered, Log.Released, party_eq, started_eq, noted_eq]
theorem echoed_eq : w.Echoed = ((Draws.log D) w).Echoed := by funext c r; simp only [Log.Echoed, party_eq, noted_eq]
theorem new_eq : ((Draws.model D) Qa Qs Qr).New w = (model₃ Γ Qa Qs Qr).New ((Draws.log D) w) := by
  funext did x level f; simp only [Model.New, Model.Trivial, enough_eq, honest_eq, echoed_eq, answered_eq, line_eq]
/-- The verdict reads the log alone. -/
theorem goal_eq (l f) (g : Config (Draws.scheme D)) (st) :
    ((Draws.model D) Qa Qs Qr).unapproved l f g = (model₃ Γ Qa Qs Qr).unapproved l f ⟨(Draws.log D) g.log, st, g.shared⟩ := by
  simp only [Model.unapproved, Model.forged, Model.valid, protects_eq, new_eq, approved_eq]
end Logs

/-! ## The drawn values go back to the vault -/
def back₃ (s : (Draws.scheme (Draws.exact Γ.ρ Γ.R)).State) : (scheme₃ Γ).State := (back₂ s.1.1 s.2, s.1.2)

theorem step_back (i run x) (s : (Draws.scheme (Draws.exact Γ.ρ Γ.R)).State) :
    (fun r => (r.1, back₃ r.2)) <$> (Draws.scheme (Draws.exact Γ.ρ Γ.R)).step i run x () s = (scheme₃ Γ).step i run x () (back₃ s) := by
  by_cases e : Empty₃ x
  · simp only [if_pos e]; rfl
  · simp only [if_neg e, back₃, ← step₂_back, serve_map, Functor.map_map]

/-- The move of the recast adversary. -/
def moved (D : Draws Γ.ρ Γ.R) : (x : Move (Draws.scheme D)) → Prog (Move (scheme₃ Γ)) Move.Reply x.Reply
  | .oracle x => call (Q := Move (scheme₃ Γ)) (.oracle x) | .step i run x => call (Q := Move (scheme₃ Γ)) (.step i run x)
  | .ideal c x => call (Q := Move (scheme₃ Γ)) (.ideal c x) | .corrupt _ => pure none
def backAll (g : Config (Draws.scheme (Draws.exact Γ.ρ Γ.R))) : Config (scheme₃ Γ) :=
  ⟨Draws.log _ g.log, fun i => back₃ (g.state i), g.shared⟩

theorem answer_back (Qa Qs Qr) (x : Move (Draws.scheme (Draws.exact Γ.ρ Γ.R))) (g : Config (Draws.scheme (Draws.exact Γ.ρ Γ.R))) :
    (fun r => (r.1, backAll r.2)) <$> ((Draws.model (Draws.exact Γ.ρ Γ.R)) Qa Qs Qr).answer x g =
      (moved _ x).serve (model₃ Γ Qa Qs Qr).answer (backAll g) := by
  rcases x with y | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · rfl
  · simp only [Model.answer, moved, serve_call, corrupt_eq, started_eq]
    split
    · next h =>
      refine .trans ?_ (if_pos h).symm
      have link (bad) : (Draws.scheme (Draws.exact Γ.ρ Γ.R)).link bad i = (scheme₃ Γ).link bad i := by funext y; cases y <;> rfl
      have e := step_back i run x (g.state i)
      simp only [map_bind, backAll, link] at e ⊢
      simp only [← e, serve_map, bind_map_left, map_pure]
      refine bind_congr fun c => bind_congr fun r => ?_
      refine congrArg (fun s => Prog.ret (some r.1.1, Config.mk (S := scheme₃ Γ) _ s r.2)) (funext fun j => ?_)
      by_cases e : j = i <;> simp [update, e]
    · next h => exact .trans rfl (if_neg h).symm
  · simp only [Model.answer, moved, Draws.model, Model.static, false_and, if_false]; rfl
  · simp only [Model.answer, moved, serve_call, corrupt_eq]
    split
    · next h => refine .trans ?_ (if_pos h).symm; rfl
    · next h => exact .trans rfl (if_neg h).symm

theorem run_back (Qa Qs Qr) (p : Prog (Move (Draws.scheme (Draws.exact Γ.ρ Γ.R))) Move.Reply (Forgery (types Γ))) (g) :
    (p.serve ((Draws.model (Draws.exact Γ.ρ Γ.R)) Qa Qs Qr).answer g >>= fun r => ((Draws.model (Draws.exact Γ.ρ Γ.R)) Qa Qs Qr).unapproved 0 r.1 r.2) =
      (p.via (moved _)).serve (model₃ Γ Qa Qs Qr).answer (backAll g) >>= fun r => (model₃ Γ Qa Qs Qr).unapproved 0 r.1 r.2 := by
  rw [serve_via, ← serve_abs backAll (answer_back Qa Qs Qr), bind_map_left]
  exact bind_congr fun r => goal_eq ..
end Copy

open Copy in
theorem copies : Copies := by
  intro Γ C n Qr A
  refine congrArg (world₃ Γ).env.Pr ?_
  simp only [Model.game, Model.play, bind_assoc, bind_map_left, pure_bind, run_back]
  refine bind_congr fun a => bind_congr fun d => bind_congr fun K => congrArg (· >>= _) (congrArg₂ _ ?_ ?_)
  · refine congrArg (Prog.via (moved _)) (congrArg (fun st => A (_, st)) (funext fun i => ?_))
    dsimp only
    split <;> rfl
  · simp only [backAll, Draws.log, List.map_map]; rfl

end Glaze.Game.At228.Fixed
