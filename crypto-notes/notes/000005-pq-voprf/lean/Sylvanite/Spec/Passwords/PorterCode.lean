import Sylvanite.Spec.Passwords.WebCode
import Sylvanite.Spec.Passwords.Account
/-! How the values of code/pw/src/porter.rs are read. Host, ledger and store are those of WebCode. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw.AccountPlay
open Sylvanite.Pw Sylvanite.Pw.Account
open Web (Why)
open WebPlay (Shelf)

variable [sylvanite_core.Hasher] {η K St SK : Type} (I : host.Host η K St SK)

def shelf : porter.Records Shelf := ⟨WebPlay.shelf.get, WebPlay.shelf.swap⟩

def renewalV (n : porter.Renewal) : Renewal := ⟨bV n.account, bV n.password, n.handle.map bV, n.stale.map bV, bV n.secret, bV n.old⟩
def errandV : porter.Errand St → Account.Job St
  | .Check p record _ new moves => .check (waitingV p) (record.map bV) (new.map bV) moves
  | .Set p secret old => .set (waitingV p) (bV secret) (old.map bV)
/-- `Retired` reads as a denial: the caller must show it so at the web server. -/
def nextV : porter.Next St → Except Why (Next St)
  | .Send m j => .ok (.send (bV m) (errandV j))
  | .Passed n => .ok (.passed (renewalV n))
  | .Done r => failV (.done <| bV ·) r
  | .Retired => .error (some .denied)

/-- `local` on a cell in memory. -/
def secret (cell : Option Bytes) : Run η Bytes := fun h =>
  (Code.value (porter.local I mapCell h (cell.map buf))).bind fun o => (o.2.2.map bV).map (·, o.2.1)

end Sylvanite.Impl.Pw.AccountPlay
