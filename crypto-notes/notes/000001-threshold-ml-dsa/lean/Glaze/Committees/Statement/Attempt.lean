import Glaze.Committees.Statement.Test
/-! # One attempt (Lemma 5)

An attempt has h hidden groups, one in case I and three in case II, and n' is the sum of the known counts. Here v is the integer E - n, of which the protocol shows the residue. -/
noncomputable section
namespace Glaze.Committees
open Classical Finset Function Common Real Ogive
open scoped ENNReal
open Rime (Challenge)
open Rime.Constants (wide Good ec onCoset)
open AllLive (Filter)
open RimeCapped (partly)
variable (ρ : Row) (τ : Test) (h : ℕ) (n' : ℤ)

/-- g(v), and f(v), the chance that E° - n° - n' = v with n° + n' in the range, for the sum n° of h normal counts. -/
def onWindow (v : ℤ) : ℝ := (1 - ρ.ϱ) * ρ.ϱ ^ (v + n') * exp (-(h * ρ.Λ / 3))
def offWindow (v : ℤ) : ℝ :=
  chance (do pure (← ideal ρ τ, ← ρ.normalCount h) : PMF (ℕ × ℤ)) fun x => x.1 - x.2 - n' = v ∧ τ.InRange (x.2 + n')
/-- The mass that 𝒬 gives to v, times wt. -/
def mass (v : ℤ) : ℝ := if τ.Inside v then onWindow ρ h n' v else offWindow ρ τ h n' v
/-- The draw of v in 𝒬. It gives none, the abort, with the mass that is left. -/
def shownLaw : PMF (Option ℤ) := partly fun v => .ofReal (mass ρ τ h n' v / ρ.weight h n')
/-- q, the mass of 𝒬 on the window. -/
def rate : ℝ := chance (shownLaw ρ τ h n') fun v => ∃ x ∈ v, τ.Inside x

/-- The conditions on a row and on the choices of the proof. -/
structure Fit : Prop where
  sizes : ρ.L = 0 ∧ 2 * 1183 ^ 2 ≤ ρ.V ∧ 2 ≤ τ.α
  ranged : Ranged ρ τ
  range : chance (ρ.normalCount 3) (· < τ.low) ≤ 1 / 2 ^ 200 ∧ chance (ρ.normalCount 3) (τ.high < ·) ≤ 1 / 2 ^ 200
  tails : chance (ρ.normalCount 2) (· < τ.cut) ≤ 1 / 2 ^ 200 ∧ chance (ρ.normalCount 2) (τ.top < ·) ≤ 1 / 2 ^ 200
  pad : Row.D₂ ^ 2 < ρ.ζ * ρ.B ^ 2 ∧ ρ.B < 37 * Row.D₂
  weights : ρ.weight 1 τ.cut ^ τ.α - 1 < 2 ^ 130 ∧ 1 / 2 ^ 70 < ρ.omega τ.α τ.cut
  rates : 0.004 ≤ rate ρ τ 1 τ.top ∧ 0.004 ≤ rate ρ τ 3 0

section
variable {h} (number : PMF ℕ) (A : Mat) (c : Challenge) (X : Fin h → Pair)
/-- What an attempt shows: the images of h hidden nonces, the integer v, and the nonces if v lies in the window. -/
abbrev Outcome (ρ : Row) (h : ℕ) := (Fin h → ρ.Value) × ℤ × Option (Fin h → Pair)
/-- An attempt with exact draws at the challenge c. It is none if the total leaves the range (the abort of Game 9). -/
def realAttempt : PMF (Option (Outcome ρ h)) := do
  let y ← each h fun _ => ρ.exactNonce A; let n ← each h fun g => ρ.exactCount (y g) c (X g); let E ← number
  let total := n' + ∑ g, n g
  pure (if τ.InRange total then some (fun g => ρ.value (image A (y g)), E - total, if τ.Inside (E - total) then some y else none) else none)
/-- The law 𝒬: uniform images, then v, and on the window each nonce on its coset around -c x_G. -/
def idealAttempt : PMF (Option (Outcome ρ h)) := do
  let w ← unif (Fin h → ρ.Value); let v ← shownLaw ρ τ h n'
  let y ← each h fun g =>
    onCoset A (wide 1 ρ.V (fun e => -(scale c (X g).1 e : ℤ) / 3, fun e => -(scale c (X g).2 e : ℤ) / 3)) (ρ.point (w g))
  pure (v.map fun v => (w, v, if τ.Inside v then some y else none))
end
/-- **The masses fit.** They sum to at most wt, so 𝒬 gives v the mass of Lemma 5 in proofs/glaze-committees.md, and q = (1 - ϱ^W) ϱ^n' e^(-h Λ/3) / wt. -/
def MassesFit : Prop := ∀ ρ τ, Ranged ρ τ → ∀ h n', ∑' v, ENNReal.ofReal (mass ρ τ h n' v) ≤ .ofReal (ρ.weight h n') ∧
  (∀ v, shownLaw ρ τ h n' (some v) = .ofReal (mass ρ τ h n' v / ρ.weight h n')) ∧ rate ρ τ h n' = (1 - ρ.ϱ ^ τ.W) * ρ.rate h n'
/-- **Lemma 5 (one attempt),** at each challenge that the filter admits. The lemma in proofs/glaze-committees.md fixes the challenge by the images, and the claim holds at each image for each
challenge. -/
def OneAttempt : Prop := ∀ ρ τ, Fit ρ τ → ∀ (h : ℕ) (n' : ℤ) (number : PMF ℕ) (εE : ℝ) A o (X : Fin h → Pair), 0 ≤ εE →
  RatioLe (.ofReal (1 + εE)) number (ideal ρ τ) → Good A → Filter (sampleInBall o) → (∀ g, ρ.Passes (X g)) → ∀ x,
    realAttempt ρ τ n' number A (sampleInBall o) X (some x) ≤
      .ofReal ((1 + εE) * ec ^ h * ρ.weight h n') * idealAttempt ρ τ n' A (sampleInBall o) X (some x)
end Glaze.Committees
