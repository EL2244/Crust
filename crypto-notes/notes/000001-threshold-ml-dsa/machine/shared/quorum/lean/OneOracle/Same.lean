import OneOracle.Stmt
/-! At the form dual, with two oracles, the statements are those of the games with two oracles. -/
namespace Threshold.Moulin.OneOracle
theorem sameM : Secure dual = Moulin.Secure ∧ SecureT dual = Moulin.SecureT ∧ Hidden dual = Moulin.Hidden ∧ SecureQ dualQ = Moulin.SecureQ ∧
    SecureTQ dualQ = Moulin.SecureTQ ∧ @SecureOn dual = @Moulin.SecureOn ∧ @SecureOnT dual = @Moulin.SecureOnT ∧
    @HiddenOn dual = @Moulin.HiddenOn ∧ @SecureOnQ dualQ = @Moulin.SecureOnQ ∧ @SecureOnTQ dualQ = @Moulin.SecureOnTQ := by
  delta Secure SecureT Hidden SecureQ SecureTQ SecureOn SecureOnT HiddenOn SecureOnQ SecureOnTQ Bounded BoundedH BoundedQ dual dualQ
  dsimp only
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem back {α β : Sort _} {f g : α → β → Prop} (e : f = g) {a b} (h : g a b) : f a b := e ▸ h
end Threshold.Moulin.OneOracle
