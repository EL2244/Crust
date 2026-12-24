import Glaze.Game.Quantum.At228.Quantum.Proof.Wire.ShortEnd
import Glaze.Game.Quantum.At228.Quantum.Proof.Whole.Born
import Glaze.Game.Quantum.At228.Quantum.Proof.Joined.Sizes
/-! # The bounds at the forger and the circuits on points -/
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (hardnessBy keyRoot)
end Glaze.Game.At228.Quantum
namespace Glaze.Game.At228.Quantum.Joining
export Glaze.Game.Quantum.Joining (fits_of_specified)
end Glaze.Game.At228.Quantum.Joining
namespace Glaze.Game.At228.Quantum.Tossing
export Glaze.Game.Quantum.Tossing (allAdvantages allTotal)
end Glaze.Game.At228.Quantum.Tossing
namespace Glaze.Game.At228.Quantum.Whole
export Glaze.Game.Quantum.Whole (pr_within)
end Glaze.Game.At228.Quantum.Whole
noncomputable section
namespace Glaze.Game.At228.Quantum.Tossing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Classical JointTest _root_.Quantum OnEngine

attribute [local irreducible] allTotal OnWire.forgery joinedBound hardness JointTest.keyOnly wholeForger in
theorem shortSecure_of (hS : AllSecure) (hM : ShortSame) : ShortSecure := by
  intro Γ P oneKey k C R n Qr Φ r U j Z V cV ν 𝒜 q d h l m sub u b e fit tame e0 e1 meets A B h'
  obtain ⟨s₁, s₂, -⟩ := hS Γ P oneKey k C R n Qr Φ r U j Z V ν 𝒜 q d h l m sub u b e fit tame e0 e1 meets
  obtain ⟨-, n₁, n₂⟩ := (hM Γ P.draws oneKey k C R n Qr Φ r Z V ν 𝒜).2 U j (2 * l)
  exact ⟨n₁ ▸ s₁, n₂ ▸ s₂⟩
attribute [local irreducible] allAdvantages OnWire.forgery hardnessBy hardness wholeCircuit wholeForger InFigures keyRoot in
theorem shortInFigures_of (hF : AllInFigures) (hN : ShortNamed) : ShortInFigures := by
  intro Γ P oneKey k C R n Qr Φ r U j Z V cV ν 𝒜 q d h l m sub u b hk meets h' z A
  have f := hF Γ P oneKey k C R n Qr Φ r U j Z V ν 𝒜 q d h l m sub u b hk meets z
  obtain ⟨-, n₂⟩ := hN Γ P oneKey k C R n Qr Φ r U j Z V ν 𝒜 q d h l m sub u b (Joining.fits_of_specified z.specified.1).1
  exact n₂ ▸ f
theorem shortBorn_of (hS : ShortSolvers) : ShortBorn := by
  intro Γ P oneKey k C R n Qr Φ r U j Z V _ ν 𝒜 q d h l m sub u b fit J pre last e i he μ ℬ L E
  refine ⟨_root_.Quantum.Lifting.advantages.2.1 _ _ _ _, fun T => ?_⟩
  have w := (hS Γ P oneKey k C R n Qr Φ r U j Z V ν 𝒜 q d h l m sub u b fit J Prop pre last e he).2.1
  unfold wholeCircuit
  exact Whole.pr_within T ((stacked n Qr C ℬ).through L) w i
end Glaze.Game.At228.Quantum.Tossing
