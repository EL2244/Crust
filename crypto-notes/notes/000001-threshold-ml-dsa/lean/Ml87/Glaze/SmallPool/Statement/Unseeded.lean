import Ml87.Glaze.Joined.Statement.Unseeded
import Ml87.Glaze.SmallPool.Statement.Secure
-- At the constants of ML-DSA-87.
/-! # Glaze on a pool of squares with a dealer that draws directly, up to `2²⁵⁶` calls

The bounds `Closed` and `WithCode` of `Statement/Secure` in the games of `Joined/Statement/Unseeded`, on the engine with ideal channels. The cap on calls is `2²⁵⁶`, past the count at which the bound
reaches 1, and collisions on 384 bits stand as a term of their own. All else that `Statement/Secure` lists stays ideal, its ranges on `r` hold, `R` is free and work is not counted. -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Squares.Unseeded
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest
open Joined.Unseeded (strict loweredFrom)

/-- **On the engine**, for the setting of a list and at most `r` runs of single parties. The solver makes at most `2³⁴ Qa` hash calls beside the total. -/
def Closed : Prop := ∀ ρ ∈ keys, ∀ L : Listing ρ, L.Checks → ∀ cut more,
  let Γ := L.written cut more
  ∀ r (R : ℝ) Qa Qs q qM C (U : PieceSet ρ) j (A : Adversary (scheme₇ (argued Γ (engine Γ C r))) _), let n := Numbers.proved R Qa Qs q qM
  ((deal ρ).toOuterMeasure {x | Γ.Δ.pass x}).toReal * R = 1 → C ⊆ U.1 → Moves n A → Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 → n.total ≤ 2 ^ 256 →
  let n' := n.unnamed.extracted; let A' := Joined.Unseeded.lowered n C A; let B := solver n'.delayed C U j (reduce A')
  strict n C A ≤ otherTerms n' A' + Moulin.Engine.soundnessError r + Moulin.Engine.factor r * Joined.Unseeded.wide n (hardness U B) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (n.total + 2 ^ 34 * Qa)
/-- **The same for the programs of the code**, if the starting values of the Newton steps have 21 bits. -/
def WithCode : Prop := ∀ ρ ∈ keys, ∀ L : Listing ρ, L.Checks → ∀ cut more reciprocal root, Starts reciprocal root →
  let Γ := L.written cut more
  ∀ r (R : ℝ) Qa Qs q qM C (U : PieceSet ρ) j (A : Adversary (scheme₇ (Draws.argued (Γ := Γ) (Joined.coded Γ.line reciprocal root) (engine Γ C r))) _), let n := Numbers.proved R Qa Qs q qM
  ((deal ρ).toOuterMeasure {x | Γ.Δ.pass x}).toReal * R = 1 → C ⊆ U.1 → Moves n A → Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 → n.total ≤ 2 ^ 256 →
  let n' := n.unnamed.extracted; let A' := loweredFrom n C A; let B := solver n'.delayed C U j (reduce A')
  strict n C A ≤ nameLoss n + 2⁻¹ ^ 290 + Qa / 2 ^ 204 + 2 ^ (0.58 : ℝ) *
    max (2⁻¹ ^ 192) (otherTerms n' A' + Moulin.Engine.soundnessError r + Moulin.Engine.factor r * Joined.Unseeded.wide n (hardness U B)) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (n.total + 2 ^ 34 * Qa)

end Glaze.Game.Joined.OnEngine.Squares.Unseeded
