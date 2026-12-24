import Sylvanite.Spec.Code.Pw.YardSealedPlay
import Sylvanite.Spec.Code.Pw.YardCode
/-! The game with stand-ins, played by code/pw on the core's API. -/
open Aeneas Aeneas.Std sylvanite_pw ENNReal

namespace Sylvanite.Impl.Pw.YardPlay
open Sylvanite.Pw Sylvanite.Pw.Yard Final Final.Model Code
variable [Pw.Raid.Channel] (X : Setting)
open Classical in
noncomputable def onKept {α} (rates tenant tested real)
    (win : ∀ {K St SK}, α → Raid.Site K St SK → Option (Raid.Site K St SK) → Prop) (O : Bytes → Block) :=
  @kept _ (X.hs O).toHasher _ _ _ _ (X.host O) ((X.coins O).ans X.hard) rates tenant tested real α
    fun a b f v => decide (win a b f ∧ v.Whole)

/-- The verdict of `Yard.sealed`. -/
noncomputable def onSealed (rates tenant tested g p real) := onKept X rates tenant tested real fun (x : Bool) b f =>
  x ∧ b.Fair false g g p ∧ f = none

end Sylvanite.Impl.Pw.YardPlay
