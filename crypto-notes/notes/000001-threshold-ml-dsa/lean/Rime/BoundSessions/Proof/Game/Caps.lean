import Rime.BoundSessions.Proof.Game.EndBase
import Rime.BoundSessions.Proof.Game.Plan
import Rime.BoundSessions.Proof.Game.Sessions.Caps
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Caps

end Rime.BoundSessions.Model.Caps
noncomputable section
namespace Rime.BoundSessions.Model
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Model.Caps
variable {ρ : Row} {W : World ρ.n}

namespace Plan
theorem stays : Stays := fun _ _ _ g k _ _ x y _ h => fixed_leaves g (answer_over x k False y h)
theorem loses : Loses := fun _ _ _ g k _ _ weak f _ h => by
  by_contra e
  exact Bool.noConfusion (fixed_leaves g (final_over k False weak f h) true e)
theorem room' : Room := fun ρ _ W _ k _ ⟨u₁, u₂, u₃, u₄, u₅⟩ => by
  refine ⟨fun s h => (not_not.1 h).2.2, fun s j o h => ?_, fun l l' gid h => ⟨fun n w => ?_, fun n j m w => ?_, fun j S c msg w => ?_⟩⟩
  · obtain ⟨a, ⟨i, -, b, c⟩, -⟩ := not_not.1 h
    refine ⟨by simp at a; omega, ?_⟩
    rintro rfl
    obtain rfl := b.resolve_left id
    simp only [List.countP_append, List.countP_singleton, decide_true, if_true] at c
    omega
  · have a := w.1; have b := h.twice
    rw [offers_append] at a
    exact room_offer gid (by omega)
  · refine room_commit h.quiet u₄ (le_trans ?_ (w.commits gid (p := (·.2 = .commit)) fun _ => of_decide_eq_true))
    rw [under_append, List.countP_append, add_comm]
    refine Nat.add_le_add (List.countP_pos_iff.2 ⟨(j, .commit), mem_under.2 m, by simp⟩) ?_
    exact List.countP_mono_left fun ⟨_, n⟩ _ => by cases n <;> simp
  · exact room_bind h.quiet u₅ (contents_bind l gid j S c msg ▸ (w.2 gid).2)
end Plan
end Rime.BoundSessions.Model
