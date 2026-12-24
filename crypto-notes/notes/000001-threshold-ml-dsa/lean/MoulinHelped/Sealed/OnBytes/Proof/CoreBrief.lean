import MoulinHelped.Sealed.OnBytes.Proof.CoreMoves
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Shared.Games Moulin.Proof
variable {G : Setup} {g : Fix G} {z : GameState G} {u : Shelf G}

/-- A test of the next step on a waiting run reads its last padded message and changes nothing. -/
theorem game_peek {r₁ r : Broadcast G} {b : Phase G} {n d y f k'} (h : Waits z r₁ b n d y) (e : ∀ k ∈ b.wait, k r 0 = .send f k') :
    rights g (move (.online (.peek n r))) (z, u) = .pure (if f.holds y then f.step else .commit, z, u) := by
  obtain ⟨a', ha, seat, -, -, -, ⟨k, hk, w⟩, mk⟩ := h
  have e := e _ w
  refine rights_same (fun _ _ _ e => by cases e) none ?_
  rw [core_online]
  simp only [State.answerProbed, Option.mem_def.1 ha, Option.mem_def.1 hk, seat, mk, Option.getD_some]
  generalize k r 0 = p at e
  rcases p with _ | _ | ⟨f₀, k₀⟩ | _
  any_goals cases e
  exact PMF.pure_map ..
end MoulinHelped.Sealed.OnBytes.Core
