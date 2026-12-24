import Ml87.Glaze.Common.KeyOnly.Statement.Unguarded
import Ml87.Glaze.Common.KeyOnly.Proof.GameSpec
-- A part of `Common.KeyOnly.Statement.Unguarded` at the constants of ML-DSA-87.
/-! # From the game with no test on attempts to the game with one

This is a step of the proof of `JointTest.Forges`, and no claim reads it. -/
noncomputable section
namespace Common.KeyOnly
open Classical
variable (F : Signer) (C : Caps)
/-- Under a good key each attempt fits, from every state, reached or not. -/
def Fresh (good : Key → Prop) : Prop := ∀ k x s, good k → Only C.Fit (F.step k x s)
def gameAll (A : Forger F) : P Prop := do
  let k ← sample F.key
  let ((msg, s), st, l) ← A.serve (hostAll F C k) (F.start, [])
  pure ((← accepts call 75 k.pub.pk msg s) ∧ F.valid st ∧ msg ∉ l)
def Unguarded : Prop := ∀ (F : Signer) (C : Caps) good (A : Forger F), Fresh F C good →
  Pr (gameAll F C A) ≤ Pr (game F C A) + spoilt F good
end Common.KeyOnly
