import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Passwords.AccountMoreSlip
import Sylvanite.Proof.Math.Passwords.LimitNotedFree
import Sylvanite.Proof.HeadlinePasswordsRogueQ
/-! `Slips` for both suites. -/
namespace Sylvanite.Pw.Account
open Final Final.Uc Suites Harden Headline Quantum Nizk
variable {Leak : Type} (f : ℕ → Leak) (hard : Stretch → Final.Bytes → Final.Bytes → Final.Bytes)
  (shape : Final.Bytes → Option Pw.Shape)

theorem slips_rom (s : SuiteId) (ht : s.tagged) :
    Slips (M := Rom) (s.D.played f hard) shape (rogueWork (2 ^ 31) (2 ^ 42)) fun _ => romErr 0 :=
  slips_of shape _ hard (s.harden f hard shape ht).1.2.2.2

theorem slips_qrom (M : Reg Final.Bytes) (s : SuiteId) :
    Slips (M := Qrom M) (s.D.played f hard) shape (rogueWork 57 (2 ^ 47)) fun _ => qromErr 0 :=
  slips_of shape _ hard (binding_free (M := M) (a := 57) (b := 2 ^ 47) s.std f hard shape (by norm_num) (by norm_num))

end Sylvanite.Pw.Account
