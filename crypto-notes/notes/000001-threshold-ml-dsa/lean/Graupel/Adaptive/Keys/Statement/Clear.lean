import Graupel.Adaptive.Keys.Statement.Game
import Graupel.Adaptive.Whole.Statement.Claim
/-! # Graupel with a dealer under adaptive corruption: the count at a release, with v and b read in the clear

The game is that of Adaptive.Game, with a dealer whose output is not altered. Its record reads the value v and the bit b of
the rejection test on the dealer's keys, by the test of Release.Clear and with the limits that are named there. The step
from the record on ciphertexts costs ε once more, and no claim gives this count at one ε. Corollaries takes the bound to
MLWE and SelfTargetMSIS. -/
noncomputable section
namespace Graupel.Adaptive
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)

/-- The chance that A forges on a message for which no request was released, by the test in the clear. -/
def forgeClear (A : Adversary F T N) : ℝ := (Env.random Query.law).Pr do
  let y ← (Tamper.dealer F T N).via fun z => call (R := Query.Ans) (.inl z)
  let r ← (A (y.1.table, fun _ => none)).serve (fun x (g : Config (scheme F T N) × List Release.Entry) =>
      (fun r => (r.1, r.2, After.entries F T N Tamper.Release.Clear y.1 g.1 x r.1 ++ g.2)) <$> (model F T N).answer x g.1)
    (⟨⟨y.1.table, []⟩, fun i => (y.2 i, []), ()⟩, [])
  (model F T N).forged 4 (fun w f => ∀ y z, (model F T N).New w (Released F T N r.2.2 w y z) true 4 f) r.1 r.2.1
/-- The counts on ciphertexts and in the clear differ by ε at most, so the bound at a release holds in the clear at 2 ε. -/
def InClear : Prop := Always fun _ F T N A ε qH M =>
  |forgeClear F T N A - forgeUnreleased F T N A| ≤ ε ∧ forgeClear F T N A ≤ limit F T N A true (2 * ε) qH M
end Graupel.Adaptive
