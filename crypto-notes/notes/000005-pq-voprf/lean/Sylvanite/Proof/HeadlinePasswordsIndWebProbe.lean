import Sylvanite.Spec.Suite
import Sylvanite.Spec.Forms.PasswordsIndWebProbe
import Sylvanite.Proof.Math.Passwords.WebProbe
import Sylvanite.Proof.Impl.Pw.WebProbe
/-! Steps towards the claims of Challenge/Hardening.lean, which states their limits. -/
namespace Sylvanite.Headline
open Final Final.Uc Suites Pw Pw.Probe Impl Impl.Pw Impl.Code ENNReal

section
variable {Leak : Type} (f : ℕ → Leak) (hard : Stretch → Final.Bytes → Final.Bytes → Final.Bytes)
  (shape : Final.Bytes → Option Pw.Shape)

theorem pw_probe (s : SuiteId) : Unsounded (M := Rom) shape (s.D.played f hard) probeWork probeRom :=
  unsounded_rom f s fun S => parts shape S hard .rom

theorem pw_q_probe (M : Quantum.Reg Final.Bytes) (s : SuiteId) :
    Unsounded (M := Qrom M) shape (s.D.played f hard) probeWork probeQrom :=
  unsounded_qrom f M s fun S => parts shape S hard (slicesQ M)
end

variable (g : Given)

theorem pw_probe_code (s : SuiteId) : ProbePlay.OnCode (g.on s) .rom probeWork probeRom :=
  ProbePlay.onCode (g.on s) _ (pw_probe noAttempt g.hard _ s)

theorem pw_q_probe_code (M : Quantum.Reg Final.Bytes) (s : SuiteId) : ProbePlay.OnCode (g.on s) (slicesQ M) probeWork probeQrom :=
  ProbePlay.onCode (g.on s) _ (pw_q_probe noAttempt g.hard _ M s)

end Sylvanite.Headline
