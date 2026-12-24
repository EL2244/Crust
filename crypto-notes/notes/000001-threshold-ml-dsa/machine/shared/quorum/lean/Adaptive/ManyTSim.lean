import Adaptive.TSim
import Adaptive.ManyLog
import Adaptive.ManyT
/-! The game with a clock and the list of requests, as a game over step. -/
namespace Threshold.Moulin
open Skel Skel.Prog Classical Orc
variable {C : Clock} {T : Time} {σ : Type}

noncomputable def overMT (C : Clock) : Over (Timed XQ) σ (Time × Reqs) where
  cmd := Timed.cmd
  inn w t c := inner C w t.1 c
  post w t c r := (later C w t.1 r.2.procs.length c, (inner C w t.1 c).elim t.2 fun q => noteM w t.2 q r)
  alike w t := (overT C).alike w t.1
theorem clocked_overMT : Clocked C (overMT C) (·.1) (·.2) noteM := ⟨rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
theorem begins_idle (w : World σ) (t : Timed XQ) : t.cmd.toList.flatMap (begins w · w) = [] := by
  rcases t with _ | c
  · rfl
  · cases c <;> simp [Timed.cmd, begins]
theorem begins_inner {w : World σ} {t : Timed XQ} {q} (e : inner C w T t = some q) (w' : World σ) :
    t.cmd.toList.flatMap (begins w · w') = begins w q w' := by
  rcases t with _ | c
  · cases e
  · cases c with
    | call h en inp msg =>
      simp only [inner] at e
      split at e
      · split at e <;> cases e
        exact List.append_nil _
      · cases e
    | _ => cases e; rfl
theorem stepMT_eq (m : Machine XQ σ) : adaptive Timed.cmd (stepMT m C) = (overMT C).adaptive (step m) := by
  funext s t
  cases t with
  | corrupt p => rfl
  | base t =>
    have e : stepMT m C s.1 s.2 t = (overMT C).step (step m s.1) s.2 t := by
      simp only [stepMT, stepT_over, Over.step, overT, overMT]
      cases e : inner C s.2.1 s.2.2.1 t with
      | none => simp only [Prog.map, Prog.bind, begins_idle, List.nil_append, Option.elim]
      | some q => simp only [Prog.map, bind_bind, Prog.bind, begins_inner e, Option.elim, noteM]
    simp only [adaptive, Over.adaptive, e]; rfl
end Threshold.Moulin
