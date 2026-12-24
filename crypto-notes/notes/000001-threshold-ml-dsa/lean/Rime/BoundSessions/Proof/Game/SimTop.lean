import Rime.BoundSessions.Proof.Game.Plan
import Rime.BoundSessions.Proof.Game.SimBase
namespace Rime.BoundSessions.Model
export Rime.Model (Counts)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Sim

end Rime.BoundSessions.Model.Sim
noncomputable section
namespace Rime.BoundSessions.Model.Sim
open Classical Function Shared.Games Shared.GamesRime Common
open Common.Hop (avg_map)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {O : Type} {Rep : O → Type} (g : Model.Table ρ W) (a : (o : O) → Rep o)

theorem bare_lower : bare (lower g a) = low g a := by
  funext c b; rcases c with (o | y) | e
  exacts [rfl, rfl, e.elim]
theorem host_step {k : Counts} (all : ∀ y, Moves g k y) (x : O ⊕ Move ρ W) (s : State ρ W) (u : Links × Low ρ W)
    (F : Upper ρ W Rep x × State ρ W → ℝ≥0∞) (F' : Upper ρ W Rep x × Links × Low ρ W → ℝ≥0∞) (h : Rel g s u.1 u.2)
    (hF : ∀ r s (u : Links × Low ρ W), Rel g s u.1 u.2 → F (r, s) ≤ F' (r, u)) (dF : ∀ r s, Over k s → F (r, s) = 0) :
    avg (upper g a strict x s) F ≤ avg (nested (low g a) (down ρ W Rep).host x u) F' := by
  refine le_of_le_of_eq ?_ (avg_map ..).symm
  rcases x with o | y
  · refine (avg_pure _ _).trans_le ((hF _ _ _ h).trans_eq ?_)
    have e : lawWith (low g a) ((down ρ W Rep).host (.inl o) u.1) u.2 = .pure ((a o, u.1), u.2) := PMF.pure_bind ..
    exact ((congrArg (avg · (F' ∘ fun r => (r.1.1, r.1.2, r.2))) e).trans (avg_pure _ _)).symm
  · exact all y O Rep a s u.1 u.2 F _ h (fun r s L b e => hF r s (L, b) e) dF
end Rime.BoundSessions.Model.Sim

namespace Rime.BoundSessions.Model.Plan
open Shared.Games Shared.GamesRime Common Rime.BoundSessions.Model.Sim
theorem sim : Sim := fun opening every stays loses last ρ hρ W Φ k weak A st so un => by
  refine same_of_tables st _ k False weak _ A fun g a => opening ρ hρ W g k so un _ _ _ fun vk s b h => ?_
  rw [bare_lower]
  refine Roster.Core.Sim.live _ _ _ _ (fun s (u : Links × Low ρ W) => Rel g s u.1 u.2) (Over k)
    (fun f s d => loses ρ hρ W g k so un weak (f, 0) s d) ?_ (fun f s u r => last ρ hρ W g k so un weak f 0 s u.1 u.2 r)
    (host_step g a (every ρ hρ W g k so un)) (A vk) s (Links.first, b) h
  rintro (o | y) s d r hr
  · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact d
  · exact stays ρ hρ W g k so un _ y s d r hr
end Rime.BoundSessions.Model.Plan
