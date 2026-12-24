import GyreHelped.Standard.Statement
/-! # The masks at their own width

In each bound with the suffix 65, each bound of `GyreHelped.Standard` and each bound on the code, a solver of MLWE has the form
`widenM widening D`. Its advantage equals that of `D` against decision MLWE at the distribution of the masks, `maskKey` (`Terms`). To take
this problem as harder than ML-DSA-65's is a further assumption. `OnLinks` writes the result out for the bound on real links down to FIPS 204. -/
noncomputable section
namespace GyreHelped.Own
open Classical Finset Common Common.Channels Common.Regularity Fips204 GyreHelped.Engine GyreHelped.Links
open Gyre.Standard (forging)
open scoped BigOperators

/-- Each term at ML-DSA-65's instance equals a term at the masks' width. -/
def Terms : Prop := ∀ (W : World) (D : W.Distinguisher (Vec 6 Fq)), W.mlwe65 (Ladder.widenM widening D) = W.mlwe maskKey D
/-- The inequality of `Standard.OnLinks`, with these terms. -/
def OnLinks : Prop := ∀ (p : Setup) (lock : Layer.LockField) (sl : Key.Slots lock) (κ : Capsule Key) (cap : Cap p) (X : Xof) (b : Bound)
    (𝒜 : Places.Adversary p lock κ) (count n Q Nn Qc QG Qb Rk k : ℕ) pre S, p.Ok → lock.ℓ * sl.d ≤ 3124 →
    Counted cap X.out (matrixOf X.G b) sl (Places.lift 𝒜) Q Nn Qc QG Qb Rk → 6 ≤ b.tries → b.ball ≤ 256 →
  let H := X.out
  let x := matrixOf X.G b
  let W : World := .plain H x
  let B₁ (g : ℕ) := Layer.toOnline H x p.T (Bare.toLayer H x lock p.Cs (Engine.Lazy.toBare H x sl g n (Places.simulator cap H x sl 𝒜)))
  let B₂ (g : ℕ) := Online.toWrapped H x (B₁ g)
  Kem.chance (net p lock).host false (Net.onKem cap.runs (Links.ends H x sl cap.n (HeldWins H x sl count n) (Places.lift 𝒜))) ≤
    ∑ g ∈ range count, (forging X b pre S k false (prep.toStock H x b.tries (B₂ g)) n +
      ∑ τ ∈ range n, (W.mlwe maskKey (Online.lieTest H x true (B₁ g) τ) - W.mlwe maskKey (Online.lieTest H x false (B₁ g) τ) +
        W.mlwe maskKey (prep.test H x b.tries (B₂ g) τ)) +
      n * (𝔼 rho, min 1 (7 / 4 * fine (x rho))) + n / 2 ^ 299 + 2 * QG / Fintype.card lock.F) + luck p Qc Qb Rk +
    terms (Places.onKem cap H x sl (Links.Lazy.wins H x sl count n) 𝒜) Q Nn
end GyreHelped.Own
