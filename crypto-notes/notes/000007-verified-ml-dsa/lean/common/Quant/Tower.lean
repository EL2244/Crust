import Basic.Finite
/-! Finite fields with 2^(2^n) elements, as a tower of quadratic extensions. -/
namespace MlDsa.Quant
open Lean.Grind FinSum
attribute [local instance] Semiring.natCast Ring.intCast

/-- K[x] / (x^2 - x - κ): the pair (a, b) is a + b x. -/
def Ext {K : Type} (_ : K) : Type := K × K
namespace Ext
variable {K : Type} [CommRing K] {κ : K}
def mul (a b : Ext κ) : Ext κ := (a.1 * b.1 + κ * (a.2 * b.2), a.1 * b.2 + a.2 * b.1 + a.2 * b.2)
def pow (a : Ext κ) : Nat → Ext κ
  | 0 => (1, 0)
  | n + 1 => mul (pow a n) a
local macro "both" : tactic => `(tactic| (intros; refine Prod.ext ?_ ?_ <;> (dsimp only [mul]; grind)))
instance : CommRing (Ext κ) where
  add a b := (a.1 + b.1, a.2 + b.2)
  mul := mul
  neg a := (-a.1, -a.2)
  sub a b := (a.1 - b.1, a.2 - b.2)
  natCast := ⟨fun n => (n, 0)⟩
  ofNat n := ⟨(OfNat.ofNat n, 0)⟩
  nsmul := ⟨fun n a => (n * a.1, n * a.2)⟩
  npow := ⟨pow⟩
  intCast := ⟨fun n => (n, 0)⟩
  zsmul := ⟨fun n a => (n * a.1, n * a.2)⟩
  add_zero a := Prod.ext (Semiring.add_zero _) (Semiring.add_zero _)
  add_comm a b := Prod.ext (Semiring.add_comm ..) (Semiring.add_comm ..)
  add_assoc a b c := Prod.ext (Semiring.add_assoc ..) (Semiring.add_assoc ..)
  mul_assoc a b c := by show mul (mul a b) c = mul a (mul b c); both
  mul_comm a b := by show mul a b = mul b a; both
  mul_one a := by show mul a (1, 0) = a; both
  one_mul a := by show mul (1, 0) a = a; both
  left_distrib a b c := by show mul a (b.1 + c.1, b.2 + c.2) = ((mul a b).1 + (mul a c).1, (mul a b).2 + (mul a c).2); both
  right_distrib a b c := by show mul (a.1 + b.1, a.2 + b.2) c = ((mul a c).1 + (mul b c).1, (mul a c).2 + (mul b c).2); both
  zero_mul a := by show mul (0, 0) a = (0, 0); both
  mul_zero a := by show mul a (0, 0) = (0, 0); both
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := Prod.ext (Semiring.ofNat_succ n) (Semiring.add_zero _).symm
  ofNat_eq_natCast n := Prod.ext (Semiring.ofNat_eq_natCast n) rfl
  nsmul_eq_natCast_mul n a := by show ((n : K) * a.1, (n : K) * a.2) = mul ((n : K), 0) a; both
  neg_add_cancel a := Prod.ext (Ring.neg_add_cancel _) (Ring.neg_add_cancel _)
  sub_eq_add_neg a b := Prod.ext (Ring.sub_eq_add_neg ..) (Ring.sub_eq_add_neg ..)
  neg_zsmul i a := by
    show (((-i : Int) : K) * a.1, ((-i : Int) : K) * a.2) = (-((i : K) * a.1), -((i : K) * a.2))
    rw [Ring.intCast_neg]; both
  zsmul_natCast_eq_nsmul n a := by
    show ((((n : Nat) : Int) : K) * a.1, (((n : Nat) : Int) : K) * a.2) = ((n : K) * a.1, (n : K) * a.2)
    rw [Ring.intCast_natCast]
  intCast_ofNat n := Prod.ext (Ring.intCast_ofNat n) rfl
  intCast_neg i := Prod.ext (Ring.intCast_neg i) (by show (0 : K) = -0; grind)
instance [FinT K] : FinT (Ext κ) := inferInstanceAs (FinT (K × K))
end Ext

/-- A finite ring. -/
structure Level : Type 1 where
  T : Type
  [ring : CommRing T]
  [fin : FinT T]
attribute [instance] Level.ring Level.fin
open Classical in
/-- A value that x^2 - x does not take. -/
noncomputable def missed (K : Type) [CommRing K] : K := if h : ∃ κ : K, ∀ x, x * x - x ≠ κ then choose h else 0
noncomputable def tower : Nat → Level
  | 0 => ⟨Fin 2⟩
  | n + 1 => ⟨Ext (missed (tower n).T)⟩
/-- The elements as numbers below 2^(2^n). -/
def num : ∀ n, (tower n).T → Nat
  | 0, a => Fin.val a
  | n + 1, a => num n (Prod.fst a) + 2 ^ 2 ^ n * num n (Prod.snd a)
def ofNum : ∀ n, Nat → (tower n).T
  | 0, m => Fin.ofNat 2 m
  | n + 1, m => ((ofNum n m, ofNum n (m / 2 ^ 2 ^ n)) : _ × _)
end MlDsa.Quant
