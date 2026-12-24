import Basic.Primes
import Ring.Fp
set_option autoImplicit true
set_option relaxedAutoImplicit true
open Lean.Grind

namespace Modular

/-- Residues modulo p.  A type of its own, so that division is the field's and not that of Fin. -/
abbrev Zp (p : Nat) : Type := Sig.ZP p

/-- What the construction needs of p: p ≥ 3 and Fermat's little theorem (proved for q in Primes.lean). -/
class FermatPrime (p : Nat) : Prop where
  three_le : 3 ≤ p
  fermat : ∀ x : Nat, x % p ≠ 0 → x ^ (p - 1) % p = 1

instance {p : Nat} [h : FermatPrime p] : NeZero p := ⟨by have := h.three_le; omega⟩
instance {p : Nat} [h : FermatPrime p] : Sig.PrimeMod p := ⟨h.three_le, h.fermat⟩
instance : FermatPrime q := ⟨by decide +kernel, fermat_q⟩

namespace Zp
variable {p : Nat} [FermatPrime p]

/-- The representative in [0, p). -/
abbrev val {p : Nat} (x : Zp p) : Nat := Sig.ZP.val x
/-- The residue of a natural number. -/
abbrev ofNat (p : Nat) [FermatPrime p] (n : Nat) : Zp p := Sig.ZP.ofNat n

omit [FermatPrime p] in
theorem val_lt (x : Zp p) : x.val < p := Fin.isLt x
theorem val_ofNat (n : Nat) : (ofNat p n).val = n % p := rfl
end Zp

/-- Residues modulo q. -/
abbrev Fq := Zp q

end Modular
