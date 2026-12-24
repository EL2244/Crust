import Sylvanite.Spec.Code.Pw.RaidPlay
import Sylvanite.Spec.Code.Pw.PlayApi
import Sylvanite.Spec.Math.Passwords.RaidLin
import Sylvanite.Spec.Lemmas.Math.Passwords.Enc
import Sylvanite.Spec.Math.Passwords.BridgeCost
import Sylvanite.Spec.Passwords.RaidClaims
/-!
`wins`, the probability that the game on the code says yes on average over the hash function, and `Setting.played`,
the games played with the setting's scheme.
-/
open ENNReal
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Final Code
variable (X : Setting) {M : Model Bytes H} (N : M.Slices)

/-- The probability that the game on the code says yes, on average over the hash function. -/
noncomputable def wins {G α RG} (cg : (Bytes → Block) → CodeGame (Bytes × List (Option Bool)) G RG α)
    (A : Adv M (Option Bool) G RG α) : ℝ≥0∞ := mean (R := H) fun O => (cg O).play (M := N.slice O) A (some true)

noncomputable abbrev Setting.played : Played M (Option Bool) := fun g => g.play (X.S.mapLeak noAttempt) X.hard

end Sylvanite.Impl.Pw
