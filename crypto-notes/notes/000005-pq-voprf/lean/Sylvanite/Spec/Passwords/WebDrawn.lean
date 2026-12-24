import Sylvanite.Spec.Passwords.Harden
import Sylvanite.Spec.Math.Passwords.ToolsDefs
/-! The records that the web server makes have a uniform handle, like those that WebProbe.lean seeds. -/
namespace Sylvanite.Pw.Probe
open Final Harden

/-- An enrolment or a change draws 32 bytes, and they are the handle of the record that it goes on to store. -/
def Drawn : Prop := ∀ {K St SK : Type} (shape : Bytes → Option Shape) (w : Web K) (a pw : Bytes) (keep : Option Bytes),
  ∃ rest : Bytes → Bytes → Party K St SK (Bytes × Waiting St × Bytes),
    enrol shape w a pw keep = (do rest (← keep.elim (rand 32) pure) (← rand 32)) ∧
    ∀ k h, (rest k h).run.All fun r => ∀ o, r = .ok o → o.2.1.record = w.blank h

end Sylvanite.Pw.Probe
