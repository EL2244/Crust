import Sylvanite.Spec.Math.Passwords.WebDefs
import Sylvanite.Proof.Math.Passwords.LimitKit
import Sylvanite.Proof.Math.Passwords.Login.Script
/-!
`plan` is `Back.step` without the shop: a layer that keeps the books and asks `Rogue` with the decoy in its state,
joined to the shop by `plan_sim` and costed by `plan_cost`. By `Game.play_along`, games whose steps agree along a map
of states play alike.
-/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Harden Privacy
open Sylvanite.Comp hiding pure
variable {K St SK Leak G α : Type} {RG : G → Type} (S : Scheme Bytes H Leak) (hard : Stretch → Bytes → Bytes → Bytes)
  {M : Model Bytes H}

theorem world_rand (n t) : compose (world S hard) (fun x t => M.step (.inr x) t) (.rand n) t = (bytes n).map (·, t) := by
  simp [compose, world, PMF.map_comp, Function.comp_def]

theorem Game.handle_call (g : Game G RG α) (x : G) (s : g.σ S.CK S.St S.SK × List Leak) (t : M.σ) :
    compose (g.handle S hard) M.step (.inr (.inl x)) (s, t) =
      ((g.step x s.1).run (compose (world S hard) fun x t => M.step (.inr x) t) (s.2, t)).map
        fun o => (o.1.1, (o.1.2, o.2.1), o.2.2) := by
  simp only [compose, Game.handle, hon, run_subst, Comp.run_map, run_ask, run_sim, PMF.map_comp]
  rfl

/-- Games whose steps agree along a map of states, where `rand` gives uniform bytes. -/
theorem Game.play_along {g g' : Game G RG α} (e : g'.σ S.CK S.St S.SK → g.σ S.CK S.St S.SK) {s₀}
    (i : g.init = pure (e s₀)) (i' : g'.init = pure s₀)
    (step : ∀ {τ} (h : ∀ q : Call S.CK S.St S.SK, τ → PMF (q.Ans × τ)), (∀ n t, h (.rand n) t = (bytes n).map (·, t)) →
      ∀ q s t, ((g'.step q s).run h t).map (fun o => ((o.1.1, e o.1.2), o.2)) = (g.step q (e s)).run h t)
    (tick : ∀ n s, g.tick n (e s) = e (g'.tick n s)) (judge : ∀ a s, g.judge a (e s) = g'.judge a s)
    (A : Adv M Leak G RG α) : g.play S hard A = g'.play S hard A := by
  rw [Game.play_eq, Game.play_eq, i, i', Model.run, Model.run]
  refine congrArg _ (funext fun t => ?_)
  have := run_map_state' (h := compose (g'.handle S hard) M.step) (h' := compose (g.handle S hard) M.step)
    (fun s => ((e s.1.1, s.1.2), s.2)) (by
      rintro (x | x | x) ⟨⟨s, l⟩, t⟩
      · simp only [compose, Game.handle, Comp.run_map, PMF.map_comp, tick]; rfl
      · erw [Game.handle_call, Game.handle_call, ← step _ (world_rand S hard), PMF.map_comp, PMF.map_comp]; rfl
      · simp [compose, Game.handle, PMF.pure_map]) A ((s₀, []), t)
  change (((fun o => g.judge o.1 o.2.1) <$> A.sim (g.handle S hard) (e s₀, [])).run M.step t).map _ =
    (((fun o => g'.judge o.1 o.2.1) <$> A.sim (g'.handle S hard) (s₀, [])).run M.step t).map _
  simp only [Comp.run_map, run_sim, ← this, PMF.map_comp, Function.comp_def, judge]

namespace Web
variable (shape : Bytes → Option Shape) (b : Bool)

def join (s : Back Unit Unit) (x : Shop K St) : Back K St := { s with shop := x }

def opening (s : Back Unit Unit) (q : Cfg → Rogue) (c : Cfg) (v : Sides) (enrols : Bool)
    (h : ∀ c, (q c).Ans = Except Err Bytes := by intro; rfl) : Comp Rogue Rogue.Ans (Except Err Bytes × Back Unit Unit) :=
  (fun o => (h _ ▸ o, { s with jobs := s.jobs ++ [(v, enrols)] })) <$> Comp.ask (q { c with decoy := s.decoy })

open Back in
/-- `Back.step` without the shop. -/
def plan : ∀ q : Blind, Back Unit Unit → Comp Rogue Rogue.Ans (q.Ans × Back Unit Unit)
  | .load pk kref, s => (·, s) <$> Comp.ask (R := Rogue.Ans) (.load pk kref)
  | .enrol c a pw secret, s => if secret.1.length ≠ secret.2.length then pure (.error .malformed, s) else
    opening s (.enrol · (pick b a) (pick b pw) (pick b secret)) c (a, pw) true
  | .verify c (.inl i) pw, s =>
    match s.stored[i]? with
    | some (r, a, e) => if (pw.1 = e.1) ≠ (pw.2 = e.2) then pure (.error .malformed, s) else
      opening s (.verify · (pick b a) (pick b pw) (some r)) c (a, pw) false
    | none => pure (.error .malformed, s)
  | .verify c (.inr a) pw, s =>
    if ∃ u ∈ s.unknown, (u.1 = a.1) ≠ (u.2 = a.2) then pure (.error .malformed, s) else
    opening { s with unknown := a :: s.unknown } (.verify · (pick b a) (pick b pw) none) c (a, pw) false
  | .rekey c i, s => s.opened[i]?.elim (pure (.error .malformed, s)) fun v => opening s (.rekey · i) c v true
  | .finish j resp, s => (fun o => (o.map fun _ => (), match o, s.jobs[j]? with
      | .ok r, some (v, true) => { s with stored := s.stored ++ [(r, v)] }
      | .ok _, some (v, false) => { s with opened := s.opened ++ [v] }
      | _, _ => s)) <$> Comp.ask (R := Rogue.Ans) (.finish j resp)

theorem plan_sim (q : Blind) (s) (x : Shop K St) : (Back.step shape b q (join s x) : Hon K St SK _) =
    (fun o => (o.1.1, join o.1.2 o.2)) <$> (plan b q s).sim (Shop.step shape) x := by
  rcases q with _ | _ | ⟨c, i | a, pw⟩ | ⟨c, i⟩ | ⟨j, r⟩ <;> simp only [Back.step, plan, join]
  · simp only [sim_map, sim_ask, Functor.map_map]; rfl
  · split
    · rfl
    · simp only [Back.begin, opening, sim_map, sim_ask, Functor.map_map]
  · rcases s.stored[i]? with _ | ⟨r, a, e⟩
    · rfl
    dsimp only
    split
    · rfl
    · simp only [Back.begin, opening, sim_map, sim_ask, Functor.map_map]
  · split <;> rename_i e
    · exact if_pos e
    · simp only [Back.begin, opening, sim_map, sim_ask, Functor.map_map]; exact if_neg e
  · cases s.opened[i]?
    · rfl
    · simp only [Option.elim, Back.begin, opening, sim_map, sim_ask, Functor.map_map]
  · simp only [sim_map, sim_ask, Functor.map_map]
    congr 1; funext ⟨o, _⟩
    rcases o with _ | _ <;> rcases s.jobs[j]? with _ | ⟨_, _ | _⟩ <;> rfl

theorem plan_cost (q s) : (plan b q s).Cost (fun _ => 1) 1 := by
  rcases q with _ | _ | ⟨c, i | a, pw⟩ | ⟨c, i⟩ | ⟨j, r⟩ <;> simp only [plan, opening]
  · exact (Cost.ask _).map _
  · split; exacts [.pure .., (Cost.ask _).map _]
  · split
    · split; exacts [.pure .., (Cost.ask _).map _]
    · exact .pure ..
  · split; exacts [.pure .., (Cost.ask _).map _]
  · cases s.opened[i]?; exacts [.pure .., (Cost.ask _).map _]
  · exact (Cost.ask _).map _

end Web
end Sylvanite.Pw
