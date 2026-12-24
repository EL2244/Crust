import Sylvanite.Proof.Math.Passwords.WebTieServe
import Sylvanite.Proof.Math.Passwords.LimitKit
import Sylvanite.Proof.Math.Passwords.WebTieRel
import Sylvanite.Proof.Math.Passwords.Enc
import Sylvanite.Proof.Math.Passwords.Login.Script
import Sylvanite.Proof.Math.Final.TransferFamily
/-! Steps that change nothing. -/
open ENNReal
namespace Sylvanite.Pw.Web
open Final Final.Model Harden Ind
open Sylvanite.Comp hiding pure
variable {Leak : Type} {M : Model Bytes H} (S : Scheme Bytes H Leak) (hard) (shape : Bytes → Option Shape) {b : Bool}

theorem still (O) : Still fun q l => (world S hard q l).eval O where
  block s := ⟨O (domain ++ s), fun _ => by simp [world, PMF.pure_map]⟩
  rand _ _ := by simp [world]
  hard c s x := ⟨hard c s x, fun _ => by simp [world]⟩

end Sylvanite.Pw.Web
