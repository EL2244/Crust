import LargeFew.Proof.Wire.Rules.Sum
import LargeFew.Proof.Wire.Rules.Counts

/-! # The caller keeps the rules of both boards -/
namespace LargeFew.Wire

theorem partToss : PartToss := fun _ _ _ _ _ _ A _ _ _ _ _ _ fine calls => ⟨Toss.just fine A, Toss.calls calls _ _⟩
theorem partSum : PartSum := fun _ _ _ _ _ _ A _ _ _ _ _ _ fine calls => ⟨Sum.just fine A calls.2.2.2.2 (.inl le_rfl), Sum.calls calls _ _⟩
theorem partKits : PartKits := fun _ _ _ _ _ _ A _ _ _ _ _ _ fine calls => Sum.just fine A calls.2.2.2.2 (by omega)

end LargeFew.Wire
