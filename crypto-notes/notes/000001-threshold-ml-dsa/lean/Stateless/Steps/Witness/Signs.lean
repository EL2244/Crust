import Stateless.Steps.Statement.Completes
import Stateless.Proof.CanComplete
/-! # The premises of `HonestRunSigns` can be met together -/
noncomputable section
namespace Stateless.Steps.Witness
open Classical Finset Function Common
open Stateless.Sessions (Index KeyPiece Pieces)

/-- For every hash, matrix, short key and message, some key pieces, pieces of items and two sessions on one message, with other roles
and plans, meet the premises of `HonestRunSigns` together. -/
theorem signs_premises (H : Bytes → Out) (a : Rho × Mat) (sk : Pair) (msg : Bytes) (h1 : size sk.1 ≤ 4) (h2 : size sk.2 ≤ 4) :
    ∃ (key : Party → KeyPiece) (F : Pieces) (s₀ s : Sess) (hi : ℕ) (x : Index),
      ∑ j, key j = (modq sk.1, modq sk.2) ∧ s₀.kind = .nonces ∧ s.kind = .attempts ∧ s₀.S.Distinct ∧ s.S.Distinct ∧
      Set.range s₀.party = Set.range s.party ∧ s₀.S.msg = s.S.msg ∧
      (∀ ν, s₀.S.items ν = if ν = 0 then some (0, 1) else none) ∧ (∀ ν, s.S.items ν = if ν = 0 then some (0, hi) else none) ∧
      (x : ℕ) < hi ∧ hi ≤ 16 ∧ s.S.msg = msg ∧ s₀.S.D = s.S.E₁ ∧ s₀.plan ≠ s.plan ∧
      Sessions.Signs H a.2 sk F (muOf H (PK.of a (image a.2 sk)) s.S.msg) (0, x) := by
  obtain ⟨F, hF⟩ := Sessions.canComplete H a.2 sk (muOf H (PK.of a (image a.2 sk)) msg) h1 h2
  refine ⟨Pi.single 0 (modq sk.1, modq sk.2), F, ⟨.nonces, false, ⟨msg, 0, 1, 2, fun ν => if ν = 0 then some (0, 1) else none⟩⟩,
    ⟨.attempts, true, ⟨msg, 1, 0, 2, fun ν => if ν = 0 then some (0, 16) else none⟩⟩, 16, 0, by simp, rfl, rfl,
    by unfold Sessions.Session.Distinct; dsimp only; decide, by unfold Sessions.Session.Distinct; dsimp only; decide, ?_, rfl, fun _ => rfl, fun _ => rfl, by norm_num, le_rfl,
    rfl, rfl, Bool.false_ne_true, hF⟩
  simp only [Sess.party, Matrix.range_cons, Matrix.range_empty, Set.union_empty]
  exact Set.union_left_comm ..
end Stateless.Steps.Witness
