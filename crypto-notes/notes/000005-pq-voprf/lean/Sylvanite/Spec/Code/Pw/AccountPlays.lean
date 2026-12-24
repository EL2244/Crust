import Sylvanite.Spec.Code.Pw.Joined
import Sylvanite.Spec.Passwords.AccountCode
/-! `onPorter`: the game with the host, hasher and coins of the setting under the hash function `O`. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw.AccountPlay
open Sylvanite.Pw Sylvanite.Pw.Account HardenPlay Ind
open Web (Act)
open WebPlay (flaky ledger Shelf Lim answerC okDesk errC)
section
open Final Code
variable (X : Setting)
noncomputable def onPorter (O : Final.Bytes → Block) := @game (X.hs O).toHasher _ _ _ _ (X.host O) ((X.coins O).ans X.hard)

end

end Sylvanite.Impl.Pw.AccountPlay
