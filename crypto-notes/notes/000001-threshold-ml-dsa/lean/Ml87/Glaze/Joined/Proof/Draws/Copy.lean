import Ml87.Glaze.Common.Tools.Prog
import Ml87.Glaze.Joined.Proof.Draws.Logs
import Ml87.Glaze.Joined.Proof.Trials.Steps
-- A copy of `Glaze.Joined.Proof.Draws.Copy` at the constants of ML-DSA-87.
/-! # With exact draws the copy runs as the protocol itself -/
noncomputable section
namespace Glaze.Game.Joined.Redraw
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {S : Session Γ}

abbrev Stored (Γ : Setting) := (Draws.exact Γ).Store
def back (s : Vault Γ × Stored Γ) : Vault Γ := { s.1 with listed := s.2.listed, drawn := s.2.drawn }
def back₂ (s : State₂ Γ) (t : Stored Γ) : State₂ Γ := ((s.1.1, s.1.2.1, back (s.1.2.2, t)), s.2)
def back₃ (s : (State₂ Γ × Kept) × Stored Γ) : State₂ Γ × Kept := (back₂ s.1.1 s.2, s.1.2)
theorem operate_back (k i) (x : Op Γ) (s : Vault Γ × Stored Γ) :
    (fun r => (r.1, back r.2)) <$> (Draws.exact Γ).operate k i x s = operate k i x (back s) := by
  obtain ⟨s, t⟩ := s
  cases x
  case join id S B =>
    simp only [Draws.operate, operate, map_bind]
    refine bind_congr fun ok => ?_
    split <;> rfl
  case commit id S B b =>
    simp only [Draws.operate, operate, map_bind]
    refine bind_congr fun sd => bind_congr fun cm => bind_congr fun w => congrArg (· >>= _) (congrArg _ (funext fun n => ?_))
    simp only [back]
    rcases w with _ | w <;> rcases t.listed (id, B.number b n) with _ | p <;> rfl
  case score id S B n c =>
    simp only [Draws.operate, operate, map_bind]
    refine bind_congr fun E => ?_
    simp only [back]
    rcases E with _ | E <;> rcases t.listed (id, n) with _ | p <;> rcases t.drawn (id, n) with _ | d <;> rfl
  case respond id S n ct label c os ls =>
    simp only [Draws.operate, operate, map_bind]
    rfl
  all_goals rfl
theorem inner_back (i run) (sent x) (s : State₂ Γ) (t) :
    (fun r => (r.1.1, back₂ r.1.2 r.2)) <$> (Draws.exact Γ).inner i run (sent, x, s) t = inner false i run sent x (back₂ s t) := by
  simp only [Draws.inner, inner, back₂, ← serve_abs back (operate_back s.1.1 i), serve_map, Functor.map_map]
  rfl
theorem poolStep_back (i) (s : State₂ Γ) (t id x) :
    Trials.poolStep i (back₂ s t) id x = (fun a => (a.1, back₂ a.2 t)) <$> Trials.poolStep i s id x := by
  rw [Trials.poolStep, Trials.poolStep, show (back₂ s t).2 id = s.2 id from rfl]
  rcases s.2 id with _ | p
  · rfl
  simp only [Option.elim_some, map_bind, Functor.map_map]
  exact bind_congr fun a => congrArg (· <$> _) (funext fun o => by cases o <;> rfl)
theorem step₂_back (i run x) (s : State₂ Γ) (t) :
    (fun r => (r.1.1, back₂ r.1.2 r.2)) <$> (Draws.exact Γ).step₂ i run x s t = step₂ false i run x (back₂ s t) := by
  have still {α : Type} (p : Calls₂ Γ α) (t : Stored Γ) : p.serve (fun y t => (·, t) <$> call y) t = (·, t) <$> p := by
    rw [serve_still, via_self]
  have pool := poolStep_back i s t
  simp only [Trials.poolStep, bind_map_left] at pool
  rcases x with x | x
  · simp only [Draws.step₂, step₂, outer, serve_map, serve_call, via_map, via_call, ← inner_back, Functor.map_map]
  cases x
  case list id T B =>
    simp only [Draws.step₂, step₂, outer]
    split
    · rfl
    · simp only [serve_map, serve_call, via_map, via_call, ← inner_back, Functor.map_map]; rfl
  all_goals simp only [Draws.step₂, step₂, outer, serve_map, serve_call, via_map, via_call, ← inner_back, Functor.map_map, serve_via, via_via,
    still, via_self, serve_seq, via_bind, map_bind, bind_map_left, pool]
  all_goals rfl
theorem argue_exact (i : Party Γ.ρ) (os) : Tester.exact.argue i os = argue i os := by
  funext y s
  rcases y with (y | y) | y | y <;> try rfl
  cases y <;> rfl
theorem step₃_back (i run x) (s : (State₂ Γ × Kept) × Stored Γ) : (fun r => (r.1, back₃ r.2)) <$> (Draws.exact Γ).step₃ i run x s = step₃ i run x (back₃ s) := by
  simp only [Draws.step₃, step₃, back₃, ← step₂_back, serve_map, Functor.map_map, show (Draws.exact Γ).test = .exact from rfl, argue_exact]
def backAll (g : Config ((Draws.exact Γ).argued S).scheme) : Config (argued Γ S).scheme := ⟨relog g.log, fun i => back₃ (g.state i), g.shared⟩
theorem answer_back (Qa Qs) (x : Move ((Draws.exact Γ).argued S).scheme) (g : Config ((Draws.exact Γ).argued S).scheme) :
    (fun r => (r.1, backAll r.2)) <$> (((Draws.exact Γ).argued S).model Qa Qs).answer x g = (moved _ x).serve ((argued Γ S).model Qa Qs).answer (backAll g) := by
  rcases x with y | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · rfl
  · simp only [Model.answer, moved, serve_call, corrupt_eq g.log, started_eq g.log, allows_eq]
    split
    · next h =>
      refine .trans ?_ (if_pos h).symm
      have link (bad) : ((Draws.exact Γ).argued S).scheme.link bad i = (argued Γ S).scheme.link bad i := by funext y; cases y <;> rfl
      simp only [map_bind, backAll, link, ← step₃_back, via_map, serve_map, bind_map_left, map_pure, Functor.map_map]
      refine bind_congr fun c => bind_congr fun r => ?_
      refine congrArg (fun s => Prog.ret (some (r.1.1, []), Config.mk (S := (argued Γ S).scheme) _ s r.2)) (funext fun j => ?_)
      by_cases e : j = i <;> simp [update, e]
    · next h => exact .trans rfl (if_neg h).symm
  · simp only [Model.answer, moved, Below.model, Model.static, false_and, if_false]; rfl
  · simp only [Model.answer, moved, serve_call, corrupt_eq g.log]
    split
    · next h => refine .trans ?_ (if_pos h).symm; rfl
    · next h => exact .trans rfl (if_neg h).symm
theorem run_back (Qa Qs) (p : Prog (Move ((Draws.exact Γ).argued S).scheme) Move.Reply (Forgery (types Γ))) (g) :
    (p.serve (((Draws.exact Γ).argued S).model Qa Qs).answer g >>= fun r => (((Draws.exact Γ).argued S).model Qa Qs).unapproved 0 r.1 r.2) =
      (p.via (moved _)).serve ((argued Γ S).model Qa Qs).answer (backAll g) >>= fun r => ((argued Γ S).model Qa Qs).unapproved 0 r.1 r.2 := by
  rw [serve_via, ← serve_abs backAll (answer_back Qa Qs), bind_map_left]
  exact bind_congr fun r => goal_eq ..
theorem copies : Copies := by
  intro Γ S C n A
  refine congrArg (argued Γ S).world.env.Pr ?_
  simp only [Model.game, Model.play, bind_assoc, bind_map_left, pure_bind, recast_eq, dealing]
  refine bind_congr fun a => bind_congr fun d => bind_congr fun K => bind_congr fun z => (run_back ..).trans (congrArg (· >>= _) (congrArg₂ _ ?_ ?_))
  · refine congrArg (Prog.via (moved _)) (congrArg (fun st => A (_, st)) (funext fun i => ?_))
    split <;> rfl
  · simp only [backAll, relog, List.map_map]; rfl

end Glaze.Game.Joined.Redraw
