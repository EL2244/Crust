import Graupel.Keygen.Quantum.Statement.Committees
import Graupel.Keygen.Quantum.Proof.Claim.Coded
/-! # The oracles of the other committees have finite answers -/
set_option maxRecDepth 8000
namespace Graupel.Keygen.Quantum.Committees
open Links KeySeed

theorem small_all : ∀ l : List Committee, Small (all l).V
  | [] => small_nothing
  | _ :: l => (Claim.small_hash _).two (small_all l)
theorem small_toward (c : Committee) (l : List Committee) : ∀ p, Small (toward c l p).V
  | [] => small_all l
  | _ :: p => (Claim.small_hash _).two (small_toward c l p)
theorem coded : Coded := fun c l p =>
  have h : KeySeed.Coded (down c l p).V fun _ => true := (small_toward c l p).two small_nothing
  ⟨h, fun _ _ _ _ _ _ a => by
    obtain ⟨n, a⟩ := a.card; obtain ⟨m, b⟩ := h.card
    exact .of_card (max n m) fun
      | .inl x, u => ⟨(a (.inl x) u).1, le_max_of_le_left (a (.inl x) u).2⟩
      | .inr (.inl x), _ => ⟨(b x rfl).1, le_max_of_le_right (b x rfl).2⟩
      | .inr (.inr x), _ => ⟨(a (.inr x) rfl).1, le_max_of_le_left (a (.inr x) rfl).2⟩⟩
end Graupel.Keygen.Quantum.Committees
