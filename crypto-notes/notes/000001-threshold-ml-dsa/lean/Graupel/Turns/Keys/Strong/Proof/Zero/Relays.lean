import Graupel.Turns.Keys.Proof.Relay
import Graupel.Turns.Keys.Strong.Statement.Zero
/-! # After key generation, the strong forms of form 0 by turns: the relay -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Zero
open Classical Function Common Common.Threshold
open Graupel.OnRequest (agree_cut)
open Graupel.Turns.Crew.Held (rule cut_plain cut_last cut_approved)
variable {E : Evaluator} {F : Crew.Primitives E} {Z : Crew.Sizes} (l : List Release.Entry) (w : Log (Crew.scheme F Z))

theorem cut_excuses : Excuses F Z l ((rule F Z).cut w) = Excuses F Z l w := by
  have a := agree_cut (M := Crew.model F Z) (W := rule F Z) (w := w)
  have r : Crew.Pass.Locked F Z l ((rule F Z).cut w) = Crew.Pass.Locked F Z l w := by
    ext rid y z S msg c
    refine ⟨fun ⟨run, cmd, I, m, k, x, x', a, p, q, v, n⟩ => ?_, fun ⟨run, cmd, I, m, k, x, x', a, p, q, v, n⟩ => ?_⟩
    · obtain ⟨u, v⟩ := (cut_last _).1 ⟨_, v⟩
      exact ⟨run, cmd, I, m, k, x, u, a, (cut_plain _ (y := .openers ..) nofun).1 p,
        (cut_plain _ (y := .other (.valueShares x)) nofun).1 q, v, n⟩
    · obtain ⟨u, v⟩ := (cut_last _).2 ⟨_, v⟩
      exact ⟨run, cmd, I, m, k, x, u, a, (cut_plain _ (y := .openers ..) nofun).2 p,
        (cut_plain _ (y := .other (.valueShares x)) nofun).2 q, v, n⟩
  funext h msg rid y z S
  simp only [Excuses, Crew.Pass.Passed, a.trivial, a.corrupt, cut_approved, r]
theorem cut_openedAt : openedAt F Z ((rule F Z).cut w) = openedAt F Z w := by
  funext c run
  refine (List.findSome?_map ..).trans (congrArg (List.findSome? · w.events) (funext ?_))
  rintro (⟨_, _, _ | _, _ | _ | y, _⟩ | _) <;> first | rfl | cases y <;> rfl
theorem cut_bodiesOf : bodiesOf F Z ((rule F Z).cut w) = bodiesOf F Z w := by
  funext c rid
  refine congrArg₂ Option.bind ?_ (funext fun run => ?_) <;>
    refine (List.findSome?_map ..).trans (congrArg (List.findSome? · w.events) (funext ?_))
  · rintro (⟨_, _, _, _ | _ | y, _⟩ | _) <;> first | rfl | cases y <;> rfl
  · rintro (⟨_, _, _ | x, _ | _ | y, _⟩ | _) <;> first | rfl | cases x <;> first | rfl | cases y <;> rfl
theorem cut_picked (h msg) : picked F Z l ((rule F Z).cut w) h msg = picked F Z l w h msg := by
  have a := agree_cut (M := Crew.model F Z) (W := rule F Z) (w := w)
  unfold picked
  rw [cut_excuses, cut_openedAt, cut_bodiesOf, a.corrupt]
  refine congrArg (Prog.via _) (congrArg (_ >>= ·) (funext fun μ => congrArg (List.flatten <$> ·) ?_))
  refine (List.mapM_map ..).trans (congrArg (List.mapM · w.events) (funext ?_))
  rintro (⟨_, _, _ | x, _ | _ | y, _⟩ | _) <;> first | rfl | cases x <;> first | rfl | cases y <;> rfl
theorem goal_cut (form l a) (g : Config (Crew.scheme F Z)) :
    goal F Z form l a { g with log := (rule F Z).cut g.log } = goal F Z form l a g := by
  have p := (agree_cut (M := Crew.model F Z) (W := rule F Z) (w := g.log)).protects
  cases form
  · simp only [goal, byPoints, cut_picked, p]; rfl
  · simp only [goal, oneMore, Model.oneMore, excused, cut_excuses, p]; rfl
theorem relays : Relays := fun _ F Z o C A => ⟨fun form test => Blind.relayed (win := goal F Z form)
  ⟨Crew.Held.cut_allows, fun _ => rfl, goal_cut form, fun κ g i run x y => Crew.Pass.meeting_read _ _ i run (.inr x) y,
    fun κ g i run x => by rcases x with _ | _ | _ | _ | _ | _ | _ <;> rfl,
    fun κ g x r n => by rcases x with _ | ⟨_, _, _ | _⟩ | _ | _ <;> first | exact (n _ _ _ rfl).elim | rfl⟩ C A,
  fun _ _ => BoundedHeld.relay, fun n short i => by
    have pass := relay_passes (K := FormZero.dealt F Z C) (o := o) (W := rule F Z) (α := Listed)
    obtain ⟨v, e⟩ := pass.first i
    rw [show (relay F Z o C).run A i = Prod.fst <$> (A v.1).serve (relay F Z o C).host v.2 by rw [Quantum.Code.run, e, pass.last]; rfl]
    exact Proof.Text.leaves_then (Proof.Text.leaves_serve (short _) _ _) fun _ u => u⟩
end Graupel.Turns.Keys.Strong.Zero
