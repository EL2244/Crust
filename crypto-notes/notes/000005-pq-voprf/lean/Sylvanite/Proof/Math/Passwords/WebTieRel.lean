import Sylvanite.Proof.Math.Passwords.WebTieKit
/-! Waiting calls that are well formed. -/
namespace Sylvanite.Pw.Web
open Final Harden Back

variable {K St : Type} (b : Bool)

def Fits (p : Waiting St) : Prop :=
  p.states ≠ [] ∧ p.record.handle.length = 32 ∧ p.record.kref.length < 256 ∧ p.record.stretch.ok

end Sylvanite.Pw.Web
