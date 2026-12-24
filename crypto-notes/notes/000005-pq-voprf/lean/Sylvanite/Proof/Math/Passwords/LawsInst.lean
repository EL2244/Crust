import Sylvanite.Proof.Math.Passwords.RevealOne
import Sylvanite.Proof.Math.Passwords.RevealKeys
import Sylvanite.Proof.Math.Passwords.Rom
import Sylvanite.Proof.Math.Passwords.Qrom
/-! The laws for classical and for quantum adversaries. -/
namespace Sylvanite.Pw
variable {O : Type} [Fintype O] [Nonempty O] (blank : O)

theorem laws_rom : Laws ((Effect.rom O).model blank) Loss.rom :=
  laws_of peeks_rom concave_rom hlaws_rom (fun _ _ _ => le_rfl) fun _ _ _ => by
    simp only [Loss.rom, zero_add, two_mul]; exact add_le_add le_self_add le_rfl

theorem laws_qrom (M : Quantum.Reg X) : Laws ((Effect.quantum O M).model blank) Loss.qrom :=
  laws_of peeks_quantum concave_quantum hlaws_quantum (fun _ _ _ => le_rfl) fun _ _ _ => by
    simpa only [Loss.qrom, mul_zero, zero_add] using qf_le ..

theorem vlaws_rom : VLaws (Effect.rom O) blank Loss.rom fun T lam => T * lam :=
  vlaws_of peeks_rom concave_rom hlaws_rom (fun _ _ _ => le_rfl) (keysR_of peeks_rom concave_rom)
    (keyOne_rom _)

theorem vlaws_qrom (M : Quantum.Reg X) :
    VLaws (Effect.quantum O M) blank Loss.qrom fun T lam => 4 * Quantum.rt (T * (T * lam)) :=
  vlaws_of peeks_quantum concave_quantum hlaws_quantum (fun _ _ _ => le_rfl)
    (keysR_of peeks_quantum concave_quantum) (keyOne_qrom _ _)

end Sylvanite.Pw
