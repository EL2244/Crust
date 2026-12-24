import RimeCapped.Statement.Any.Bound
import Pingo.Statement.Continuous
/-! # Any T of N: the theorem from MLWE with continuous errors

As in Statement/Continuous, at the variances σ̂² - 2^-18 for 1/σ̂² = 1/σ² + g Π. -/
noncomputable section
namespace RimeCapped.Any
open Common
variable {G : Sharing} (D : Draws G)

/-- The distinguisher toRounded after the change to normal form, and its advantage. -/
def toContinuous (w : Win) (B : Core.Caller G) : Pingo.Continuous := Pingo.normalForm (toRounded D w B)
def continuousTerm (w : Win) (B : Core.Caller G) : ℝ :=
  Pingo.mlweC (√(kept G.σ1 (holders G * G.ρ.pool1) - 1 / 2 ^ 18), √(kept G.σ2 (holders G * G.ρ.pool2) - 1 / 2 ^ 18)) (toContinuous D w B)
/-- **The term for the key,** on grid pieces. The distinguisher is measurable and at most 1. -/
def ContinuousKey : Prop := ∀ G κ ℓ, Fit G κ ℓ → ¬ G.stock → ∀ (D : Draws G) w (B : Core.Caller G),
  keyTerm D w B ≤ (1 + 1 / 2 ^ 14) * continuousTerm D w B ∧
    (∀ M b, Measurable (toContinuous D w B M · b)) ∧ ∀ M f b, toContinuous D w B M f b ≤ 1
/-- **Theorem 1 for any signer set at the premise of proofs/rime-capped-any.md,** on grid pieces. -/
def UnforgeableContinuous : Prop := ∀ G κ ℓ, Fit G κ ℓ → ¬ G.stock → ∀ D : Draws G, D.Near κ → ∀ w (𝒜 : Adversary D) q n, Counted D 𝒜 q n →
  chance D w 𝒜 ≤ bound (G := G) κ ℓ w q n ((1 + 1 / 2 ^ 14) * continuousTerm D w (front D 𝒜)) (World.rom.stmsis65 (toTarget D (front D 𝒜)))
end RimeCapped.Any
