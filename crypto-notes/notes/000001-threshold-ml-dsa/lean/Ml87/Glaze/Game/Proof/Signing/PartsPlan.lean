import Ml87.Glaze.Game.Statement.SigningParts
import Ml87.Glaze.Game.Proof.Signing.Plan
-- A copy of `Glaze.Game.Proof.Signing.PartsPlan` at the constants of ML-DSA-87.
/-! # The norm of the response and the range of the hints: the steps -/
noncomputable section
namespace Glaze.Game.Signing
open Common hiding Vec
open Common.KeyOnly JointTest Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting}

/-- The variance of a coefficient of the key, in units of the squared widths of the row. -/
def keyVar (ρ : Row) : ℝ := (ρ.α₀.getD (ρ.N.choose (ρ.T - 1) * ρ.α) : ℚ)
/-- No coefficient of `c s` passes 9.3 times a bound on its deviation. -/
def Capped {ρ : Row} (d : Deal ρ) (c : Chal) : Prop :=
  (∀ j, |((scale c d.secret.1 j : ℤ) : ℝ)| ≤ 9.3 * 8 * ρ.width.1 * √(keyVar ρ)) ∧ ∀ i, |((scale c d.secret.2 i : ℤ) : ℝ)| ≤ 9.3 * 8 * ρ.width.2 * √(keyVar ρ)
def ShortKey {ρ : Row} (d : Deal ρ) : Prop := ∑ j, (d.secret.1 j : ℝ) ^ 2 ≤ 1792 * 1.35 * ρ.width.1 ^ 2 * keyVar ρ ∧
  mean (Common.unif Out) (fun o => ind ¬ Capped d (sampleInBall o)) ≤ .ofReal 0.000002
def ShortMostly : Prop := ∀ ρ ∈ rows, mean (deal ρ) (fun d => ind ¬ ShortKey d) ≤ 2⁻¹ ^ 30
/-- Each rest of the set passes the key check. -/
structure Rested (S : Finset (Party Γ.ρ)) (d : Deal Γ.ρ) : Prop where
  row : Γ.row #S ∈ rows
  size : #S = (Γ.row #S).T'
  check : ∀ i ∈ S, (Γ.row #S).Passes (Γ.Δ.rest d S i) (Γ.Δ.shape #S (Γ.Δ.rest d S i))
/-- The summed nonce of the experiment. -/
def noiseAt (S : Finset (Party Γ.ρ)) (d : Deal Γ.ρ) (c : Chal) : PMF Pair :=
  around (√(Γ.row #S).T' * (Γ.row #S).dev.1, √(Γ.row #S).T' * (Γ.row #S).dev.2) (-shifted c ((Γ.ρ.D : ℝ)⁻¹ • real (∑ i ∈ S, Γ.Δ.rest d S i)))
def LongSmall : Prop := ∀ (Γ : Setting) (S : Finset (Party Γ.ρ)) d c o, Rested S d → ShortKey d → Fit c → Capped d c →
  mean (noiseAt S d c) (fun y => #{j | 524288 - 120 ≤ |(offsetVec o + y.1 + scale c d.secret.1) j|}) ≤ .ofReal (Γ.row #S).long
def RangeRare : Prop := ∀ (Γ : Setting) (S : Finset (Party Γ.ρ)) (k : Public) d, Rested S d → Γ.rules = Γ.Δ.steering →
  mean (indep fun _ : S => inside) (fun w => mean (freshly (Γ.rules #S) k (∑ i, cells (w i))) fun p => p.elim 0 fun p =>
    ind (Capped d p.c) * mean (noiseAt S d p.c) fun y =>
      let r := k.1.2.app (modq p.offset) + ∑ i, w i + modq (scale p.c (low k.2 - d.secret.2) - y.2)
      ind ¬ ∀ i, useHint (highBits r i ≠ p.high i) (r i) = p.high i) ≤ .ofReal 0.0016

end Glaze.Game.Signing
