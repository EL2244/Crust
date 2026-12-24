import Graupel.Adaptive.Whole.Proof.JoinPlainSteps
import Graupel.Adaptive.Whole.Proof.JoinTop
/-! # The join, from the requests that read coins and sums -/
namespace Graupel.Falls.Wide
theorem joins_from (coin : ∀ E (G : Scene E) tid L p, G.Goal (.ora (.inl (.coin tid L p)))) (toss : ∀ E (G : Scene E) j s o, G.Goal (.toss j s o))
    (steer : ∀ E (G : Scene E) j B a o, G.Goal (.steer j B a o)) (settle : ∀ E (G : Scene E) W a, G.Goal (.settle W a))
    (tell : ∀ E (G : Scene E) j B a, G.Goal (.tell j B a)) (close : ∀ E (G : Scene E) j B a v, G.Goal (.close j B a v))
    (sync : ∀ E (G : Scene E) j B a k, G.Goal (.sync j B a k)) : Joins := joins_of fun E G x => by
  cases x with
  | ora q =>
    by_cases c : ∃ tid L p, q = .inl (.coin tid L p)
    · obtain ⟨_, _, _, rfl⟩ := c; exact coin _ _ _ _ _
    · exact G.goal_oracle q fun tid L p e => c ⟨tid, L, p, e⟩
  | coin => exact G.goal_coin _ _ _
  | reveal => exact G.goal_reveal _ _ _
  | toss => exact toss _ _ _ _ _
  | bind => exact G.goal_bind _ _
  | fix => exact G.goal_fix _ _ _
  | ask => exact G.goal_ask _ _ _ _ _
  | settle => exact settle _ _ _ _
  | bare => exact G.goal_bare _ _
  | «unseal» => exact G.goal_unseal _ _ _
  | emit => exact G.goal_emit _ _
  | steer => exact steer _ _ _ _ _ _
  | tell => exact tell _ _ _ _ _
  | close => exact close _ _ _ _ _ _
  | mark => exact G.goal_mark _
  | sync => exact sync _ _ _ _ _ _
  | finish => exact G.goal_finish
end Graupel.Falls.Wide
