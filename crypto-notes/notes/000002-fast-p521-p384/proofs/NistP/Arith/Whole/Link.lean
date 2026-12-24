import NistP.Arith.Whole.NormSound
import NistP.Arith.CertSound
/-! # A certificate for the function without saturation -/
namespace NistP.Arith.Whole
open Isa NistP.Word

def normal (f g : Fn) : Bool := closed f && norm f == g && wfBody g.nIn g.body

theorem refines {c : Cert} {m i o f g t} (e : normal f g = true) (h : c.check m i o [] g t = true) (F : Calls) : Refines m i o (f.eval F) (f.Pre F) t.eval := by
  simp only [normal, Bool.and_eq_true, beq_iff_eq] at e
  obtain ⟨⟨a, rfl⟩, b⟩ := e
  intro y hy
  obtain ⟨u, v⟩ := Cert.refines h F calls_nil y hy
  obtain ⟨e, q⟩ := norm_sound a b u
  exact ⟨q, e ▸ v⟩

end NistP.Arith.Whole
