import Sylvanite.Spec.Math.Passwords.AccountDefs
import Sylvanite.Spec.Passwords.AccountInd
import Sylvanite.Proof.Math.Passwords.BridgeDefs
import Sylvanite.Proof.Math.Protocol.ConcreteSmall
/-! The bad event `Rear.bad` of the accounts' state, and the games `slip` and `mildSlip` that judge by it. -/
namespace Sylvanite.Pw.Account
open Final Harden Web Ind

variable {K St SK α : Type} (shape : Bytes → Option Shape)

def Rear.bad (s : Rear K St) : Bool :=
  (binding shape).judge (SK := Unit) () s.back.shop || !(s.back.stored.map (·.1)).Nodup

def slip (b : Bool) : Game More More.Ans Bool := { more shape b with judge := fun _ s => s.bad shape }

def mildSlip (b : Bool) : Game More More.Ans Bool := { mild shape b with judge := fun _ s => s.bad shape }

end Sylvanite.Pw.Account
