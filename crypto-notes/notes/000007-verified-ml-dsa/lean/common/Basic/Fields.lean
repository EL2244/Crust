import Basic.Finite
import Basic.Residues
set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace FinSum
open Lean.Grind Modular

instance (p : Nat) : FinT (Zp p) := inferInstanceAs (FinT (Fin p))
/-- The residue of a natural number. -/
def nat {p : Nat} [FermatPrime p] (n : Nat) : Zp p := Zp.ofNat p n

theorem nat_inj {p : Nat} [FermatPrime p] {a b : Nat} (ha : a < p) (hb : b < p) (h : (nat a : Zp p) = nat b) :
    a = b := by
  have := congrArg Zp.val h
  rwa [nat, nat, Zp.val_ofNat, Zp.val_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

instance : FermatPrime 7 := ⟨by decide, fun x hx => by
  have : ∀ r, r < 7 → r ≠ 0 → r ^ 6 % 7 = 1 := by decide
  rw [Nat.pow_mod]; exact this _ (Nat.mod_lt _ (by decide)) hx⟩
instance : FermatPrime 11 := ⟨by decide, fun x hx => by
  have : ∀ r, r < 11 → r ≠ 0 → r ^ 10 % 11 = 1 := by decide
  rw [Nat.pow_mod]; exact this _ (Nat.mod_lt _ (by decide)) hx⟩
instance : FermatPrime 13 := ⟨by decide, fun x hx => by
  have : ∀ r, r < 13 → r ≠ 0 → r ^ 12 % 13 = 1 := by decide
  rw [Nat.pow_mod]; exact this _ (Nat.mod_lt _ (by decide)) hx⟩

end FinSum
