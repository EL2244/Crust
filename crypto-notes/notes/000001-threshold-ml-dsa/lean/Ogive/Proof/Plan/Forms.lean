import Ogive.Proof.Plan.Core
import AllLive.Proof.Plan.Facts
/-! # What the two forms give to the core -/
noncomputable section
namespace Ogive
open Classical Common Real
open Rime.Constants (Good ec EvenTable)
open AllLive.Proof (Balanced)

/-- Few matrices are not good, and few tables are not balanced or not even. -/
def FewBad : Prop := chance (unif Mat) (¬ Good ·) ≤ 1 / 2 ^ 219 ∧ chance (unif Core.Table) (¬ Balanced ·) ≤ 1 / 2 ^ 540 ∧
  chance (unif Core.Table) (¬ EvenTable ·) ≤ 1 / 2 ^ 250
/-- Three signers: stakes and the loop on exact laws. -/
def Three.Sounds : Prop := ∀ (Γ : Setting) κ δ, Three.Fit Γ.ρ κ → Three.Near Γ δ →
  Core.Sound (Three.model Γ) (Three.exact Γ) Balanced κ.α (4 / 2 ^ 200)
    (((1 + δ.kit) * ec ^ 6) ^ κ.α * (1 + 1.21 * (1.01 * Γ.ρ.omega κ.α κ.cut))) (1 / 2 ^ 197)
def Three.Nears : Prop := ∀ (Γ : Setting) κ δ, Three.Fit Γ.ρ κ → Three.Near Γ δ →
  Core.Nearby (Three.sampled Γ) (Three.exact Γ) Γ.ρ.dist.exact 3 δ.piece δ.nonce (3 * δ.count)
/-- Two pairs: the same. On exact nonces the accept test reads the 64 low bits of its exponent, as on sampled ones. -/
def Pairs.Sounds : Prop := ∀ slots (Γ : Setting) K (α : ℝ), (Γ.ρ, K) ∈ Pairs.rows → 2 ≤ α →
  ∃ Λ : Core.Laws (Pairs.model slots Γ), Core.Sound (Pairs.model slots Γ) Λ EvenTable α 0 (ec ^ α * exp (Pairs.loss Γ.ρ α 1)) (1 / 2 ^ 401) ∧
    ∀ δp δn, Γ.D.Near Γ.ρ δp δn → Core.Nearby (Pairs.sampled slots Γ) Λ Γ.ρ.dist.exact 1 δp δn 0
end Ogive
