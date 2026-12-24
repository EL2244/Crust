import OneOracleAdaptive.Stmt
import OneOracleAdaptive.GuessStmt
/-! At the form dual, with two oracles, the statements are those of the games with two oracles. -/
namespace Threshold.Moulin.OneOracle
theorem sameA : SecureA dual = Moulin.SecureA ∧ SecureTA dual = Moulin.SecureTA ∧ SecureS dual = Moulin.SecureS ∧ SecureTS dual = Moulin.SecureTS ∧
    HiddenA dual = Moulin.HiddenA ∧ StrongA dual = Moulin.StrongA ∧ BoundA dual = Moulin.BoundA ∧ StrongTA dual = Moulin.StrongTA ∧
    @SecureOnA dual = @Moulin.SecureOnA ∧ @SecureOnTA dual = @Moulin.SecureOnTA ∧ @SecureOnS dual = @Moulin.SecureOnS ∧
    @SecureOnTS dual = @Moulin.SecureOnTS ∧ @HiddenOnA dual = @Moulin.HiddenOnA ∧ @StrongOnA dual = @Moulin.StrongOnA ∧
    @BoundOnA dual = @Moulin.BoundOnA ∧ @StrongOnTA dual = @Moulin.StrongOnTA := by
  delta SecureA SecureTA SecureS SecureTS HiddenA StrongA BoundA StrongTA
  delta SecureOnA SecureOnTA SecureOnS SecureOnTS HiddenOnA StrongOnA BoundOnA StrongOnTA
  delta Three BoundsM Bounds BoundsS dual
  dsimp only
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem sameG : Picked dual = Guess.Secure ∧ PickedT dual = Guess.SecureT ∧ PickedQ dualQ = Guess.SecureQ ∧ PickedTQ dualQ = Guess.SecureTQ ∧
    @PickedOn dual = @Guess.SecureOn ∧ @PickedOnT dual = @Guess.SecureOnT ∧ @PickedOnQ dualQ = @Guess.SecureOnQ ∧
    @PickedOnTQ dualQ = @Guess.SecureOnTQ := by
  delta Picked PickedT PickedQ PickedTQ PickedOn PickedOnT PickedOnQ PickedOnTQ Bounded BoundedQ dual dualQ
  dsimp only
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
end Threshold.Moulin.OneOracle
