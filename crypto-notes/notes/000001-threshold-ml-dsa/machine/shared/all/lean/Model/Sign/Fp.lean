import Model.Sign.SBase
import Model.Sign.Primes
set_option linter.unusedSectionVars false
namespace Sig
open Lean.Grind

/-- What the field structure needs of an odd prime p. -/
class PrimeMod (p : Nat) : Prop where
  three_le : 3 ≤ p
  fermat : ∀ x : Nat, x % p ≠ 0 → x ^ (p - 1) % p = 1

instance : PrimeMod 𝐏ₙ := ⟨by decide, by have := fermat_P; unfold P at this; exact this⟩
instance : PrimeMod 𝐪ₙ := ⟨by decide, by have := fermat_q; unfold q at this; exact this⟩

namespace Fp
variable {p : Nat} [NeZero p]

theorem pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)

theorem val_ofNat' (n : Nat) : (Fin.ofNat p n).val = n % p := rfl

theorem val_pow (a : Fin p) (n : Nat) : (a ^ n).val = a.val ^ n % p := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Lean.Grind.Fin.pow_succ, Fin.val_mul, ih, Nat.pow_succ, Nat.mod_mul_mod]

theorem pow_eq_powMod (a : Fin p) (n : Nat) : a ^ n = Fin.ofNat p (powMod a.val n p) := by
  apply Fin.ext; rw [val_pow, val_ofNat', powMod_eq, Nat.mod_mod]

/-- a⁻¹ = a^(p-2), computed by square and multiply. -/
def inv (a : Fin p) : Fin p := Fin.ofNat p (powMod a.val (p - 2) p)

theorem inv_eq_pow (a : Fin p) : inv a = a ^ (p - 2) := (pow_eq_powMod a _).symm

variable [h : PrimeMod p]

theorem val_one' : (1 : Fin p).val = 1 := by
  have := h.three_le
  show 1 % p = 1
  exact Nat.mod_eq_of_lt (by omega)

theorem val_ne_zero {a : Fin p} (ha : a ≠ 0) : a.val % p ≠ 0 := by
  rw [Nat.mod_eq_of_lt a.isLt]
  intro e; apply ha; apply Fin.ext; rw [e]; rfl

theorem pow_card_sub_one {a : Fin p} (ha : a ≠ 0) : a ^ (p - 1) = 1 := by
  apply Fin.ext; rw [val_pow, h.fermat _ (val_ne_zero ha), val_one']

theorem mul_inv {a : Fin p} (ha : a ≠ 0) : a * inv a = 1 := by
  have := h.three_le
  rw [inv_eq_pow, ← pow_card_sub_one ha, show p - 1 = (p - 2) + 1 by omega,
    Lean.Grind.Fin.pow_succ, Lean.Grind.Fin.mul_comm]

theorem inv_zero' : inv (0 : Fin p) = 0 := by
  have := h.three_le
  rw [inv_eq_pow, show p - 2 = (p - 3) + 1 by omega, Lean.Grind.Fin.pow_succ]
  exact Semiring.mul_zero _

theorem zero_ne_one' : (0 : Fin p) ≠ 1 := by
  intro e
  have := congrArg Fin.val e
  rw [val_one'] at this
  exact absurd this (by show ¬ (0 % p = 1); simp)

theorem inv_inv' (a : Fin p) : inv (inv a) = a := by
  by_cases ha : a = 0
  · rw [ha, inv_zero', inv_zero']
  · have h1 := mul_inv ha
    have hb : inv a ≠ 0 := by
      intro e; rw [e, Semiring.mul_zero] at h1; exact zero_ne_one' h1
    have h2 := mul_inv hb
    generalize inv (inv a) = c at *
    generalize inv a = b at *
    calc c = (a * b) * c := by rw [h1, Semiring.one_mul]
      _ = a * (b * c) := Semiring.mul_assoc _ _ _
      _ = a := by rw [h2, Semiring.mul_one]

theorem inv_one' : inv (1 : Fin p) = 1 := by
  have := mul_inv (a := (1 : Fin p)) (fun e => zero_ne_one' e.symm)
  rwa [Semiring.one_mul] at this

/-- Integer powers. -/
def zpow (a : Fin p) : Int → Fin p
  | .ofNat n => a ^ n
  | .negSucc n => inv (a ^ (n + 1))

end Fp

namespace Fp
variable {p : Nat} [NeZero p]
attribute [local instance] Semiring.natCast Ring.intCast

theorem val_natCast (n : Nat) : ((n : Fin p)).val = n % p := rfl

theorem val_intCast (a : Int) : (((a : Fin p)).val : Int) = a % p := by
  have hp : 0 < p := pos
  rcases Int.eq_nat_or_neg a with ⟨n, rfl | rfl⟩
  · rw [Ring.intCast_natCast, val_natCast]; rfl
  · rw [Ring.intCast_neg, Ring.intCast_natCast, Fin.val_neg', val_natCast]
    have h1 := Nat.mod_lt n hp
    have h2 := Nat.div_add_mod n p
    rw [Int.natCast_emod, Int.natCast_sub (by omega)]
    have h3 : (-(n : Int)) = ((p : Int) - ((n % p : Nat) : Int)) + (p : Int) * (-((n / p : Nat) : Int) - 1) := by
      have : (n : Int) = (p : Int) * ((n / p : Nat) : Int) + ((n % p : Nat) : Int) := by
        rw [← Int.natCast_mul, ← Int.natCast_add, h2]
      grind
    rw [h3, Int.add_mul_emod_self_left]

theorem intCast_eq_iff (a b : Int) : (a : Fin p) = (b : Fin p) ↔ a % p = b % p := by
  rw [← val_intCast, ← val_intCast]
  constructor
  · intro e; rw [e]
  · intro e; exact Fin.ext (by omega)

theorem intCast_val (a : Fin p) : (((a.val : Int)) : Fin p) = a := by
  apply Fin.ext
  have := val_intCast (p := p) (a.val : Int)
  have h2 := a.isLt
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at this
  omega

theorem natCast_val (a : Fin p) : ((a.val : Nat) : Fin p) = a := by
  apply Fin.ext; rw [val_natCast, Nat.mod_eq_of_lt a.isLt]

theorem intCast_emod (a : Int) : ((a % p : Int) : Fin p) = (a : Fin p) := by
  rw [intCast_eq_iff, Int.emod_emod]

theorem intCast_eq_zero_iff (a : Int) : (a : Fin p) = 0 ↔ a % p = 0 := by
  rw [← Ring.intCast_zero (α := Fin p), intCast_eq_iff, Int.zero_emod]

end Fp

/-- Integers modulo p. -/
def ZP (p : Nat) : Type := Fin p

namespace ZP
variable {p : Nat} [NeZero p]

instance instCommRing : CommRing (ZP p) := inferInstanceAs (CommRing (Fin p))
instance : DecidableEq (ZP p) := inferInstanceAs (DecidableEq (Fin p))
instance : IsCharP (ZP p) p := inferInstanceAs (IsCharP (Fin p) p)

/-- The representative in [0, p). -/
def val (a : ZP p) : Nat := Fin.val a
/-- The class of a natural number. -/
def ofNat (n : Nat) : ZP p := Fin.ofNat p n
/-- An element from a representative. -/
def mk (n : Nat) (h : n < p) : ZP p := Fin.mk n h

theorem val_lt (a : ZP p) : a.val < p := Fin.isLt a
theorem ext {a b : ZP p} (h : a.val = b.val) : a = b := Fin.ext h
theorem val_ofNat (n : Nat) : (ofNat n : ZP p).val = n % p := rfl
theorem ofNat_val (a : ZP p) : ofNat a.val = a := ext (Nat.mod_eq_of_lt a.val_lt)
theorem val_zero : (0 : ZP p).val = 0 := Nat.zero_mod p
theorem val_add (a b : ZP p) : (a + b).val = (a.val + b.val) % p := Fin.val_add a b
theorem val_mul (a b : ZP p) : (a * b).val = (a.val * b.val) % p := Fin.val_mul a b
theorem val_neg (a : ZP p) : (-a).val = (p - a.val) % p := Fin.val_neg' a
theorem val_pow (a : ZP p) (n : Nat) : (a ^ n).val = a.val ^ n % p := Fp.val_pow a n
theorem pow_eq_powMod (a : ZP p) (n : Nat) : a ^ n = ofNat (powMod a.val n p) := Fp.pow_eq_powMod a n
theorem val_eq_zero_iff {a : ZP p} : a.val = 0 ↔ a = 0 :=
  ⟨fun h => ext (by rw [h, val_zero]), fun h => by rw [h, val_zero]⟩

attribute [local instance] Semiring.natCast Ring.intCast

theorem val_natCast (n : Nat) : ((n : ZP p)).val = n % p := rfl
theorem val_intCast (a : Int) : (((a : ZP p)).val : Int) = a % p := Fp.val_intCast a
theorem intCast_eq_iff (a b : Int) : (a : ZP p) = (b : ZP p) ↔ a % p = b % p := Fp.intCast_eq_iff a b
theorem intCast_val (a : ZP p) : (((a.val : Int)) : ZP p) = a := Fp.intCast_val a
theorem natCast_val (a : ZP p) : ((a.val : Nat) : ZP p) = a := Fp.natCast_val a
theorem intCast_emod (a : Int) : ((a % p : Int) : ZP p) = (a : ZP p) := Fp.intCast_emod a
theorem intCast_eq_zero_iff (a : Int) : (a : ZP p) = 0 ↔ a % p = 0 := Fp.intCast_eq_zero_iff a

variable [h : PrimeMod p]

/-- a⁻¹ = a^(p-2), by square and multiply. -/
def inv (a : ZP p) : ZP p := Fp.inv a

instance instField : Field (ZP p) where
  toCommRing := instCommRing
  inv := inv
  div a b := a * inv b
  zpow := ⟨Fp.zpow⟩
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := Fp.zero_ne_one'
  inv_zero := Fp.inv_zero'
  mul_inv_cancel := Fp.mul_inv
  zpow_zero _ := rfl
  zpow_succ a n := by
    show Fp.zpow a (Int.ofNat (n + 1)) = Fp.zpow a (Int.ofNat n) * (show Fin p from a)
    exact Lean.Grind.Fin.pow_succ a n
  zpow_neg a n := by
    show Fp.zpow a (-n) = Fp.inv (Fp.zpow a n)
    match n with
    | .ofNat 0 => exact Fp.inv_one'.symm
    | .ofNat (k + 1) => rfl
    | .negSucc k => exact (Fp.inv_inv' _).symm

theorem val_one : (1 : ZP p).val = 1 := Fp.val_one'
theorem pow_card_sub_one {a : ZP p} (ha : a ≠ 0) : a ^ (p - 1) = 1 := Fp.pow_card_sub_one ha

end ZP

/-- The field 𝔽_P of shared values. -/
abbrev FP := ZP 𝐏ₙ
/-- The field 𝔽_q of FIPS 204. -/
abbrev Fq := ZP 𝐪ₙ

theorem pow_mul' {R : Type _} [CommRing R] (a : R) (m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => rw [Nat.mul_zero, Semiring.pow_zero, Semiring.pow_zero]
  | succ n ih => rw [Nat.mul_succ, Semiring.pow_add, ih, Semiring.pow_succ]

/-- specs/moulin-majority-bytes.md, section 1: ψ = 7^{(P−1)/512} = 11602859195429, as an element of 𝔽_P. -/
def ψ : FP := ZP.mk 11602859195429 (by decide)
/-- specs/moulin-signing.md, section 3.1: ς = 7^{(P−1)/3} = 15,615,747,618,011, as an element of 𝔽_P. -/
def ς : FP := ZP.mk 15615747618011 (by decide)

theorem ψ_pow_256 : ψ ^ 256 = -1 := by rw [ZP.pow_eq_powMod]; decide +kernel
theorem ψ_pow_512 : ψ ^ 512 = 1 := by rw [ZP.pow_eq_powMod]; decide +kernel

theorem ψ_pow_ne_one {d : Nat} (h0 : 0 < d) (h1 : d < 512) : ψ ^ d ≠ 1 := by
  intro e
  have := congrArg ZP.val e
  rw [ZP.val_pow, ZP.val_one] at this
  exact psi_order.2.2 d h0 h1 this

theorem ψ_pow_two_mul_ne_one {m : Nat} (h0 : 0 < m) (h1 : m < 256) : ψ ^ (2 * m) ≠ 1 :=
  ψ_pow_ne_one (by omega) (by omega)

theorem ς_cube : ς ^ 3 = 1 := by rw [ZP.pow_eq_powMod]; decide +kernel
theorem ς_ne_one : ς ≠ 1 := by decide +kernel
theorem two_ne_zero_P : (2 : FP) ≠ 0 := by decide +kernel
theorem n256_ne_zero_P : (256 : FP) ≠ 0 := by decide +kernel
theorem FP.fermat {a : FP} (ha : a ≠ 0) : a ^ (𝐏ₙ - 1) = 1 := ZP.pow_card_sub_one ha
end Sig
