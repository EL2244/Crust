import Sylvanite.Proof.Math.Passwords.WebProbeLocal
import Sylvanite.Spec.Passwords.WebDrawn
/-! The records that the web server makes have a uniform handle, like those that Spec/Passwords/WebProbe seeds. -/
namespace Sylvanite.Pw.Probe
open Final Harden

theorem drawn : Drawn := fun shape w a pw keep =>
  ⟨fun k h => do
      let n ← enrolment shape (w.blank h).kref
      let (m, p) ← start shape w a (← input pw) (w.blank h) n
      pure (m, p, k), rfl,
    fun _ _ => Yields.run <| (Yields.any _).bind fun _ _ => (Yields.any _).bind fun _ _ => (Yields.start ..).bind fun _ y => .pure' y.2⟩

end Sylvanite.Pw.Probe
