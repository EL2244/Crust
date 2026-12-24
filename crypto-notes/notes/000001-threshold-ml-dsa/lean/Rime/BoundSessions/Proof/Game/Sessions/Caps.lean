import Rime.BoundSessions.Proof.Game.Sessions.CapsLog
import Rime.BoundSessions.Proof.Game.Sessions.Plan
open Rime.BoundSessions.Model.Caps
noncomputable section
namespace Rime.BoundSessions.Model
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Model.Caps
variable {ρ : Row} {W : World ρ.n}

theorem Logs.quiet {l l' : Log ρ W} (h : Logs l l') : Caps.quiet (G := setting ρ W) l = Caps.quiet l' := by
  have e := h.same.symm
  unfold Caps.quiet
  convert e using 2 <;> (funext ⟨_, _, n⟩; cases n <;> rfl)
theorem offers_append (l l' : Log ρ W) : offers (l ++ l') = offers l + offers l' := List.countP_append
theorem room_offer {l : Log ρ W} (gid : Dig) (h : offers l < W.qOff) : (room (G := setting ρ W) l gid).offer := by
  refine decide_eq_true (lt_of_eq_of_lt ?_ h)
  exact List.countP_congr fun ⟨_, _, n⟩ _ => by cases n <;> rfl
theorem Fits.commits {k : Counts} {l : Log ρ W} (h : Fits k l) (gid : Dig) {p : Fin ρ.n × Note (setting ρ W) → Bool}
    (hp : ∀ y, p y → y.2 = .commit) : (under (G := setting ρ W) l gid).countP p ≤ k.qC :=
  (List.countP_mono_left fun y _ e => by rw [hp y e]).trans (h.2 gid).1
namespace Plan
theorem logged : Logged := fun ρ W l l' h => by
  have b := h.twice
  refine ⟨fun n => ⟨?_, ?_⟩, fun n gid j o => ⟨?_, ?_⟩, fun gid j x e => ?_⟩
  · rw [List.filter_append, List.filter_append, h.same]
  · rw [offers_append, offers_append]; omega
  · rw [List.filter_cons_of_neg (by simp), List.filter_append, List.filter_append, h.same]
  · rw [show offers ((gid, j, .offer) :: (n ++ l')) = offers (n ++ l') + 1 from List.countP_cons_of_pos rfl,
      offers_append, offers_append]; omega
  · rw [mem_under, mem_under, mem_eq h.quiet]
    rintro (rfl : x = _); exact e rfl
end Plan
end Rime.BoundSessions.Model
