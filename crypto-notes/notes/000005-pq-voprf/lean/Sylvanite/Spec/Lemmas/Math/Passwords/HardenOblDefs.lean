import Sylvanite.Spec.Lemmas.Math.Final.AverageRom
import Sylvanite.Spec.Math.Passwords.BridgeCost
import Sylvanite.Spec.Lemmas.Math.Passwords.Thief
import Sylvanite.Spec.Lemmas.Math.Passwords.Enc
/-! `Uc.Index` is countable. -/
open ENNReal
namespace Sylvanite.Pw.Obl
open Final Final.Model Sylvanite.Comp Harden

def idx : Uc.Index → ℕ ⊕ Bytes × Option Bytes
  | .own i => .inl i
  | .other r l => .inr (r, l)
theorem idx_inj : Function.Injective idx := by rintro (_ | _) (_ | _) h <;> simp_all [idx]
instance : Countable Uc.Index := idx_inj.countable

end Sylvanite.Pw.Obl
