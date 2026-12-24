import Rime.BoundSessions.Proof.Game.MassWorkKey
import Rime.BoundSessions.Proof.Game.Sessions.MassWork
import Rime.Proof.Box.Built
open Common.Hop
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (width work)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model
export Rime.Model (setting)
end Rime.BoundSessions.Model
noncomputable section
namespace Rime.BoundSessions.Model
open Classical Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Masked Rime.BoundSessions.Keygen
variable {ρ : Row} {W : World ρ.n}
theorem spent_held {α : Type} {n : ℕ} (a : Held (setting ρ W)) {p : Z ρ W α} (h : Spent n p) : Spent n (p.via (a.answer (T := signer ρ W))) :=
  Law.calls_mono (calls_via (k := 1) h fun | .h _ | .f _ => calls_one _ | .own _ | .pair .. => trivial) (by omega)
theorem work_holds : Work := fun ρ _ W => by
  have n : ρ.n ≤ (setting ρ W).width := Nat.le_add_right ..
  have big : 200 * ((setting ρ W).width + 1) ≤ 200 * ((setting ρ W).width + 1) ^ 2 := by nlinarith
  unfold work
  refine ⟨?_, fun x y s => ?_, fun k least weak f s => ?_⟩
  · refine Spent.mono (Spent.bind (spent_sample _) fun _ => .bind (.each fun _ => .ite (cost_H _) (.pure0 _)) fun _ => .pure0 _) ?_
    omega
  · cases y <;> simp only [answer] <;> (try split) <;> (try split) <;> (try exact trivial)
    · exact Spent.mono (Spent.bind (cost_round1 ..) fun _ => .pure0 _) (by omega)
    · exact Spent.mono (Spent.bind (cost_round ..) fun _ => .pure0 _) (by omega)
    · exact Spent.mono (Spent.bind (cost_recover ..) fun _ => .pure0 _) (by dsimp only [setting] at *; nlinarith)
    · exact Spent.mono (Spent.bind (spent_sample _) fun _ => .map (cost_sign ..)) (by omega)
    · exact Spent.mono (Spent.map (spent_held _ (spent_session ..))) (by omega)
  · unfold final
    refine Spent.mono (Spent.elim (.pure0 _) fun _ => .bind (cost_check ..) fun _ => .elim (.pure0 _) fun _ =>
      .bind (n := 7) (Core.calls_pointOf (fun _ => calls_one _) ..) fun _ => .pure0 _) ?_
    dsimp only [setting] at *; omega
end Rime.BoundSessions.Model
