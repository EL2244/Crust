import Rime.BoundSessions.Proof.Agreement.KeyOpenFactor
import Rime.BoundSessions.Proof.KeyGeneration.OpenClimb
open Common.Hop
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (Caller)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen.Opening
export Rime.Keygen.Opening (init)
end Rime.BoundSessions.Agreement.Keygen.Opening
namespace Rime.BoundSessions.Agreement.Keygen.Opening
export Rime.BoundSessions.Keygen.Opening (Dead Held' host ν)
end Rime.BoundSessions.Agreement.Keygen.Opening
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen.Opening
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} (C' : PieceSet G) (ld : Party G)
def final (c : Event) (a : Option Dealt.Output) (s : Held' T) : ℝ≥0∞ := lazy (ν T) (ending c a s.1) s.2 true
theorem boxed_val (lv c) (B : Caller T) : (boxed C' ld lv T c).chance B =
    (avg (unif _) fun x => Hop.val (host C' ld lv) (final c) (B ()) (init x, fun _ => none)).toReal := by
  rw [boxed_eq, chance_on]
  exact congrArg _ ((bind_true ..).trans (congrArg _ (funext fun x => lazy_run ..)))
theorem dead_final (c a) (s : Held' T) (d : Dead s) : final c a s = 0 := by simp [final, ending, d.1, d.2, lazy_pure]
end Rime.BoundSessions.Agreement.Keygen.Opening
