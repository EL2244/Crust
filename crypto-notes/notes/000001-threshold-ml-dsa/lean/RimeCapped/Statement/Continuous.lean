import RimeCapped.Statement.Bound
import Pingo.Statement.Continuous
/-! # Theorem 1 from MLWE with continuous errors

For pieces on the grid the premise of proofs/rime-capped.md is MLWE with a uniform secret and real normal errors of the variances σ̂² - 2^-18, in the form
Pingo.mlweC: A x + e against u + e, which is not ML-DSA-65's instance. The change to normal form (Pingo.normalForm) cancels the secret with the upper square matrix, and gives up if that matrix is singular. It
scales the advantage against the rounded secret by the chance of an invertible matrix, so this bound rests on the same ground as Unforgeable. -/
noncomputable section
namespace RimeCapped
open Common
variable {ρ : Row} (D : Draws ρ)

/-- The distinguisher toRounded after the change to normal form, and its advantage. -/
def toContinuous (w : Win) (B : Core.Caller ρ) : Pingo.Continuous := Pingo.normalForm (toRounded D w B)
def continuousTerm (w : Win) (B : Core.Caller ρ) : ℝ :=
  Pingo.mlweC (√(kept ρ.σ1 ρ.pool1 - 1 / 2 ^ 18), √(kept ρ.σ2 ρ.pool2 - 1 / 2 ^ 18)) (toContinuous D w B)
/-- **The term for the key,** on grid pieces. The distinguisher is measurable and at most 1. -/
def ContinuousKey : Prop := ∀ ρ κ, Fit ρ κ → ¬ ρ.stock → ∀ (D : Draws ρ) w (B : Core.Caller ρ),
  keyTerm D w B ≤ (1 + 1 / 2 ^ 14) * continuousTerm D w B ∧
    (∀ M b, Measurable (toContinuous D w B M · b)) ∧ ∀ M f b, toContinuous D w B M f b ≤ 1
/-- **Theorem 1 at the premise of proofs/rime-capped.md,** on grid pieces. -/
def UnforgeableContinuous : Prop := ∀ ρ κ, Fit ρ κ → ¬ ρ.stock → ∀ D : Draws ρ, D.Near κ → ∀ i w (𝒜 : Adversary D) q n, Counted D 𝒜 q n →
  chance D i w 𝒜 ≤ bound κ D w q n ((1 + 1 / 2 ^ 14) * continuousTerm D w (front D i 𝒜)) (World.rom.stmsis65 (toTarget D (front D i 𝒜)))
end RimeCapped
