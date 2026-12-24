import Sylvanite.Spec.Passwords.HardenArgon
import Sylvanite.Spec.Math.Passwords.RaidDefs
/-! `Stretch` and `Index` are countable. -/
open ENNReal
namespace Sylvanite.Pw.Raid.Argon
open Harden Final Final.Uc Final.Model
instance : Countable Stretch := Function.Injective.countable (f := fun c : Stretch => (c.kib, c.passes, c.lanes))
  (by rintro ⟨⟩ ⟨⟩ e; simp_all)
instance : Countable Index := Function.Injective.countable
  (f := fun | .own i => (Sum.inl i : ℕ ⊕ Bytes × Option Bytes) | .other r l => .inr (r, l))
  (by rintro (_ | _) (_ | _) e <;> simp_all)
end Sylvanite.Pw.Raid.Argon
