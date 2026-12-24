import Common.Hops.Statement.Layers
import Common.OracleGames.Proof.RuleTop
import Common.Hops.Proof.ReprogramMany
-- A copy of `Common.Hops.Proof.PassMeets`, cut to its classical half, with no constant changed.
/-! # Programs with q calls meet their gains -/
noncomputable section
namespace Common.Hop.Pass
open Classical Function

theorem meetsCounted {I Q α : Type} {R : Q → Type} {o : Q → Bool} (A : I → Prog Q R α) (q : ℕ) (h : ∀ i, Law.Calls o (A i) q) :
    (Gains.counted q).Bounds o A := by
  intro k n
  have c := relayed.2 _ _ _ _ A o q h
  refine ⟨fun μ hμ => ?_, fun M hM => (counted.2.2 _ _ _ _ q k n 0 M 0 c).2 hM⟩
  obtain ⟨-, a, b, e⟩ := counted.2.1 _ _ _ _ _ q k n μ c
  exact ⟨a, b, e hμ, fun m => ReprogramMany.counted _ _ _ _ q k n m μ hμ c⟩

end Common.Hop.Pass
