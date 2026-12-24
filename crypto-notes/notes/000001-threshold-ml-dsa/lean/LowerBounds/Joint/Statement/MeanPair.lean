import LowerBounds.Joint.Statement.Nonce

/-!
# Calls for the mean pair

Statement only; `LowerBounds.Joint.Main` proves the claim.

At a deficit of one bit for each coordinate the bound on a single pair ends. A bound on the mean pair remains: order the parties
at random and charge each call to its later end.
-/

noncomputable section
open Finset

namespace LowerBounds.Joint

/-- The number of calls between two different parties. -/
def allCalls {ι : Type} [DecidableEq ι] {X : ι → Type} {M A B : Type} : List (Step ι X M A B) → ℕ
  | [] => 0
  | .send .. :: P => allCalls P
  | .call i j _ _ :: P => (if i ≠ j then 1 else 0) + allCalls P

/-- **The mean pair.** Let each of `T` parties hide at least `H` bits of a short sum of pieces from the others, and let the
`T (T - 1) / 2` pairs make `ν` calls each on average, each hiding at most `L` values on either side. Then the bounds on calls
hold with `0, ν, 2 ν, …, (T - 1) ν` calls charged to the parties. A coordinator with no coins hides nothing and would void the
premise, so it is merged with one signer. -/
def ClaimMeanPair : Prop :=
  ∀ {T : ℕ} {X : Fin T → Type} [∀ i, Fintype (X i)] {K : Type} [Fintype K] {M A B : Type} [Fintype A] [Fintype B]
    [DecidableEq M] (π : Protocol (Fin T) X K M A B) (L n : ℕ) (q W : ℤ) (Y : (K × ∀ i, X i) → Fin n → ℤ) (H ν : ℝ),
    2 ≤ T → 0 < n → Hides π.f L L → π.ShortSum q W Y → 2 * W < q → (∀ h, H ≤ condEnt π.wt (π.others h) Y) →
    ∑ κ, π.key κ * allCalls (π.steps κ) = ν * (T * (T - 1) / 2) →
    ∑ p : Fin T, (2 : ℝ) ^ ((H - p * ν * Real.logb 2 L) / n) ≤ W + T ∧
    ∑ p : Fin T, (2 : ℝ) ^ (2 * (H - p * ν * Real.logb 2 L) / n) / (2 * Real.pi * Real.exp 1) ≤
      (∑ k, π.var fun z => Y z k) / n + T / 12

end LowerBounds.Joint
