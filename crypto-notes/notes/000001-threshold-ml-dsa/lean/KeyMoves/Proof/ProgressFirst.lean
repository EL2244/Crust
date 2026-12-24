import KeyMoves.Proof.Kept
import KeyMoves.Statement.Progress

/-! # The first committee holds the first key -/
namespace KeyMoves
open Finset Function Common

theorem firstHeld : FirstHeld := fun _ D _ hH => always_of_trace fun st tr h σ G gens first j hj sound => by
  subst first
  have hs : st ∈ st :: tr := List.mem_cons_self
  obtain ⟨p, line, -, e⟩ := h.first_held hH hs gens hj sound
  simp only [Com.owner, line, Option.getD_some]
  intro stays
  rcases e with e | e | ⟨v, e⟩
  · simp [stays] at e
  · obtain ⟨-, G', a, b, e | e | e⟩ := h.stored_holds hH hs e
    · obtain ⟨z, hz, -, -, -, -, lost⟩ := sound
      cases line.symm.trans hz; exact (lost e).elim
    · simp [stays] at e
    · obtain ⟨y, hy, f⟩ := List.mem_map.1 e
      rcases e' : (st.place p).rows.lookup G.kid with _ | row
      · simpa [f] using List.lookup_eq_none_iff.1 e' y hy
      · exact ⟨_, .inl ⟨G', a, b, row, e', rfl⟩⟩
  · exact ⟨v, .inr e⟩

end KeyMoves
