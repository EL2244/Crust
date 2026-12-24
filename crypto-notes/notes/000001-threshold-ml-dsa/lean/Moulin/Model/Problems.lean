import Moulin.Proof.Gauss.Game
/-! # SelfTargetMSIS as the verifier calls the hash -/
noncomputable section
namespace Shared.Gauss
open Classical Function Common
/-- The advantage against SelfTargetMSIS with the hash called as Verify calls it, at the bound 724,481. -/
def selfTarget (B : Mat × Vec 6 Fq → P (Bytes × Vec 6 (ZMod 16) × Vec 5 Fq)) : ℝ := Pr do
  let (A, t) ← sample (unif (Mat × Vec 6 Fq)); let (mu, w1, z) ← B (A, t)
  let c := sampleInBall (← call (take 48 (← call (mu ++ w1Encode w1))))
  pure (mu.length = 64 ∧ size (centred z) ≤ 724481 ∧
    size (centred ((fun k => (523776 * (w1 k).val : Fq)) - (A.app z - scale c t))) ≤ 724481)
def Use.law : (u : Use) → PMF u.Ans
  | id .. | nonce _ | mask .. | sd _ | rnd _ | coins _ | piece _ | seeds _ | dither _ => unif _
end Shared.Gauss
