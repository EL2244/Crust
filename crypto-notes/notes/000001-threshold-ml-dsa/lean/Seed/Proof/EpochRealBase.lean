import Seed.Statement.EpochReal
import Common.Tools.Same
/-! # The epoch over the real layers: the games between the hops -/
noncomputable section
namespace Seed.EpochReal.World
open Classical Finset Common Seed.Keys Seed.KeysSim
open Session.Real (XCall XDraws xAnswer sState expand xPlay)
variable {w : World} (c : Phase.Real.Code w.keys.keys w.Dg)

/-- toOpen with true tails in the session, and tests of seeds answered from a table of its own if own holds. -/
def toOpenBy (own : Bool) (𝒜 : w.Adversary) : KeysOpen.Adversary w.keys w.Dg w.Sd w.Cn w.Lb (Bool × Bool) := do
  let y ← sample (unif w.Seeds)
  let g ← sample (unif (w.Run → w.U → w.Y))
  Prod.fst <$> (inner 𝒜).serve (fun u (xs : List w.SeedCall) => match u with
    | .seed x => pure (relay (if own then some g else none) x
        (xAnswer (signing (phaseKeys y.1)) true w.kem y.2 xs x), x :: xs)
    | .begin r v _ => (·, xs) <$> call (KeysOpen.Call.begin (left r (phaseKeys y.1) y.2 xs) v)
    | .keys x => (·, xs) <$> call (KeysOpen.Call.play x)
    | .seal x => (·, xs) <$> call (KeysOpen.Call.seal x)
    | .sign π m c => pure (w.key.sign (w.key.keygen (y.1 π)).2 m c, xs)
    | .secret π => pure (y.1 π, xs)) []
/-- The mean chance of an event on the output of toSession in the session's game. -/
def xMean (real own : Bool) (𝒜 : w.Adversary) (D : Bool × Bool → Bool → Prop) : ℝ :=
  (∑ ψ, xPlay (signing (phaseKeys ψ)) real w.kem (toSession c ψ own 𝒜) fun o _ _ _ => D o.1 o.2) /
    Fintype.card (w.Pr → w.Ss)
/-- The mean chance that the session ends untrue. -/
def untrue (own : Bool) (𝒜 : w.Adversary) : ℝ :=
  (∑ ψ, xPlay (signing (phaseKeys ψ)) true w.kem (toSession c ψ own 𝒜) fun _ _ z σ => Session.Real.Untrue z σ) /
    Fintype.card (w.Pr → w.Ss)
def forge (seeds : Bool) (𝒜 : w.Adversary) : ℝ := ∑ π, w.key.euf (toEuf seeds π 𝒜)
end Seed.EpochReal.World
