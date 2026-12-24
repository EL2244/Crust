import Graupel.Turns.Keys.Proof.Relay
import Graupel.Turns.Keys.Strong.Statement.Plain
/-! # After key generation, the strong forms of Graupel: the relay plays the form on request exactly -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Plain
open Classical Finset Function Common Common.Threshold
open Graupel.OnRequest (rule agree_cut cut_finished cut_request cut_bodies cut_allows)
open Graupel.Release (Released)
open Graupel.Release.Marks (Mark points picked released releases ReleasedOn pointGoal moreGoal)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ}

namespace Cut
variable (w : Log (scheme F T N))
theorem cut_released (l) : Released F T N l ((rule F T N).cut w) = Released F T N l w := by
  funext y z c r; simp only [Released, cut_finished, (agree_cut (M := model F T N)).started]
theorem cut_points (msg P) : points F T N ((rule F T N).cut w) msg P = points F T N w msg P := by
  unfold points
  rw [cut_request, cut_bodies]
  refine congrArg (digest shake w.pub.pk msg >>= ·) (funext fun μ => congrArg (List.flatten <$> ·) ?_)
  unfold Graupel.OnRequest.Rule.cut
  rw [List.mapM_map]
  refine congrArg (w.events.mapM ·) (funext fun e => ?_)
  rcases e with ⟨_, _, _ | x, y, _⟩ | _
  · rfl
  · cases x <;> cases y <;> rfl
  · rfl
theorem cut_picked (l h msg) : picked F T N l ((rule F T N).cut w) h msg = picked F T N l w h msg := by
  have a := agree_cut (M := model F T N) (W := rule F T N) (w := w)
  simp only [picked, ReleasedOn, cut_points, cut_released, a.enough, a.honest]
theorem cut_count (l) : released F T N l ((rule F T N).cut w) = released F T N l w := by
  have a := agree_cut (M := model F T N) (W := rule F T N) (w := w)
  funext h msg
  simp only [released, releases, cut_released, a.enough, a.honest, a.started]
theorem cut_goal (form : Form) (l a) (g : Config (scheme F T N)) :
    goal F T N form l a { g with log := (rule F T N).cut g.log } = goal F T N form l a g := by
  obtain ⟨h, m, L⟩ := a
  cases form
  · simp only [goal, pointGoal, cut_picked, (agree_cut (M := model F T N)).protects]; rfl
  · simp only [goal, moreGoal, Model.oneMore, cut_count, (agree_cut (M := model F T N)).protects]; rfl
end Cut
theorem relays : Relays := fun _ F T N o C A => ⟨fun form test => Blind.relayed (win := goal F T N form)
  ⟨cut_allows, fun _ => rfl, Cut.cut_goal form,
    fun κ g i run x y => by
      rcases x with _ | _ | _ | _ | _ | _ | v' <;> rcases y with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, _⟩ <;> rfl,
    fun κ g i run x => by rcases x with _ | _ | _ | _ | _ | _ | _ <;> rfl,
    fun κ g x r n => by rcases x with _ | ⟨_, _, _ | _⟩ | _ | _ <;> first | exact (n _ _ _ rfl).elim | rfl⟩ C A,
  fun _ _ => BoundedHeld.relay,
  fun _ u _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Graupel.OnRequest.leaves_serve (u _) _ _) fun _ a => a⟩
end Graupel.Turns.Keys.Strong.Plain
