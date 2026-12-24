import GyreHelped.Engine.Statement.Lazy
import Fips204.ReadsOn.Statement
/-! # Helped Gyre where the last verifier reads on

The parties read SampleInBall on 256 bytes of `X.out` and go on with a lighter challenge if these run out.
The verifier of the forged signature reads on (`Fips204/ReadsOn`). -/
noncomputable section
namespace GyreHelped.ReadsOn
open Common Common.Regularity Finset Engine _root_.ReadsOn
open scoped BigOperators
variable {p : Setup} {lock : Layer.LockField} (H H' : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots lock) (count n : ℕ)
  (𝒜 : Adversary p lock)

/-- The chance of a forgery in `Engine.game` where the parties use H and the last test uses H'. -/
def wins : ℝ := (World.plain H expandA).Pr do
  let ((r, m, σ), s, ω) ← play H expandA sl 𝒜
  let pk := keyOf expandA ω s r
  pure ((← accepts (fun x => pure (H' x)) 55 (PK.of pk.1 pk.2) m σ) ∧ r ∈ s.born ∧ ¬ s.Signed r m ∧
    s.born.length ≤ count ∧ ∀ r' ∈ s.born, (s.lanes r').length ≤ n)
/-- The chance that key, message and signature at the end of the run meet C. -/
def ends (C : PK × Bytes × Sig → Prop) : ℝ := (World.plain H expandA).Pr do
  let ((r, m, σ), s, ω) ← play H expandA sl 𝒜
  pure (C (PK.of (keyOf expandA ω s r).1 (keyOf expandA ω s r).2, m, σ))
/-- The chance that the run ends with a signature whose commitment hash has a short answer. -/
def finds : ℝ := ends H expandA sl 𝒜 fun o => RunsOut H o.2.2.ct
def Step : Prop := ∀ (p : Setup) (lock : Layer.LockField) (sl : Key.Slots lock) expandA count n (𝒜 : Adversary p lock),
  (∀ H, wins H H expandA sl count n 𝒜 = (World.plain H expandA).Pr (game H expandA sl count n 𝒜)) ∧
  ∀ X : Fips204.Xof, wins X.out (whole X) expandA sl count n 𝒜 ≤ wins X.out X.out expandA sl count n 𝒜 + finds X.out expandA sl 𝒜
/-- The bound of `Engine.Lazy.Unforgeable65`. -/
def Lead : Prop := ∀ (p : Setup) (lock : Layer.LockField) (sl : Key.Slots lock) (X : Fips204.Xof) (expandA : Rho → Mat)
    (𝒜 : Adversary p lock) (count n Qc QG Qb Rk passes : ℕ), p.Ok → lock.ℓ * sl.d ≤ 3124 → Bounded 𝒜 Qc QG Qb Rk →
    6 ≤ passes →
  let H := X.out
  let W : World := .plain H expandA
  let B₁ (g : ℕ) := Layer.toOnline H expandA p.T (Bare.toLayer H expandA lock p.Cs (Lazy.toBare H expandA sl g n 𝒜))
  let B₂ (g : ℕ) := Online.toWrapped H expandA (B₁ g)
  wins H (whole X) expandA sl count n 𝒜 ≤ ∑ g ∈ range count, (W.euf65 true passes (prep.toStock H expandA passes (B₂ g)) +
      ∑ τ ∈ range n, (W.mlwe65 (Ladder.widenM widening (Online.lieTest H expandA true (B₁ g) τ)) -
        W.mlwe65 (Ladder.widenM widening (Online.lieTest H expandA false (B₁ g) τ)) +
        W.mlwe65 (Ladder.widenM widening (prep.test H expandA passes (B₂ g) τ))) +
      n * (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) + n / 2 ^ 299 + 2 * QG / Fintype.card lock.F) + luck p Qc Qb Rk +
    finds H expandA sl 𝒜
/-- The last test reads H' alone: a run is won only if its output passes the games' verifier at H'. The term is 0 if no string of 48 bytes has a short answer. -/
def Pins : Prop := ∀ (p : Setup) (lock : Layer.LockField) (sl : Key.Slots lock) H expandA count n (𝒜 : Adversary p lock),
  (∀ H', wins H H' expandA sl count n 𝒜 ≤ ends H expandA sl 𝒜 fun o => fixed H' (accepts call 55 o.1 o.2.1 o.2.2) = PMF.pure True) ∧
  ((∀ x, ¬ RunsOut H x) → finds H expandA sl 𝒜 = 0)
end GyreHelped.ReadsOn
