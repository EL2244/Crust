import Graupel.Moves.Proof.JoinCoinsSteps
import Graupel.Moves.Proof.JoinDeals
import Graupel.Moves.Proof.JoinSettle
import Graupel.Moves.Proof.JoinSteps
import Graupel.Moves.Proof.JoinSync
/-! # Across resharing, the join: each request keeps the invariant -/
namespace Graupel.Reshare.Moves.Wide.Scene
variable {E : Evaluator} {L : Line} (G : Scene E L)
theorem goal_all : ∀ x, (∀ i, x ≠ .mark i) → G.Goal x
  | .ora q, _ => by
    by_cases c : ∃ tid v p, q = .coin tid v p
    · obtain ⟨_, _, _, rfl⟩ := c; exact goal_coinOracle _ _ _
    · exact G.goal_oracle q fun tid v p e => c ⟨tid, v, p, e⟩
  | .read .., _ => G.goal_read _ _ | .give .., _ => G.goal_give _ _ _ | .coin .., _ => G.goal_coin _ _ _
  | .reveal .., _ => G.goal_reveal _ _ _ | .toss .., _ => goal_toss _ _ _ | .bind .., _ => G.goal_bind _ _
  | .fix .., _ => G.goal_fix _ _ _ | .ask .., _ => G.goal_ask _ _ _ _ _ | .settle .., _ => goal_settle _ _
  | .bare .., _ => G.goal_bare _ _ | .unseal .., _ => G.goal_unseal _ _ _ | .emit .., _ => G.goal_emit _ _
  | .steer .., _ => goal_steer _ _ _ _ | .tell .., _ => goal_tell _ _ _ | .close .., _ => goal_close _ _ _ _
  | .mark i, n => absurd rfl (n i) | .sync .., _ => goal_sync _ _ _ _ | .finish, _ => G.goal_finish
end Graupel.Reshare.Moves.Wide.Scene
