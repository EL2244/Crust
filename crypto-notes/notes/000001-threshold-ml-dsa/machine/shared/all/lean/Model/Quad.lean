import Model.Primes
import Model.Sign.Fp
open Lean.Grind

namespace Fields

section FieldOfInv
variable {K : Type} [CommRing K]

def zpowOfInv (inv : K → K) (a : K) : Int → K
  | Int.ofNat k => a ^ k
  | Int.negSucc k => inv (a ^ (k + 1))

theorem inv_unique_aux {inv : K → K} (hmul : ∀ a : K, a ≠ 0 → a * inv a = 1) (h01 : (0 : K) ≠ 1)
    {a b : K} (h : a * b = 1) : inv a = b := by
  have ha : a ≠ 0 := by intro h0; subst h0; apply h01; rw [← h]; grind
  have := hmul a ha
  grind

@[reducible] def fieldOfInv (inv : K → K) (h01 : (0 : K) ≠ 1) (hi0 : inv 0 = 0)
    (hmul : ∀ a : K, a ≠ 0 → a * inv a = 1) : Field K where
  inv := inv
  div a b := a * inv b
  zpow := ⟨zpowOfInv inv⟩
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := h01
  inv_zero := hi0
  mul_inv_cancel := fun {a} h => hmul a h
  zpow_zero a := Semiring.pow_zero a
  zpow_succ a n := Semiring.pow_succ a n
  zpow_neg a n := by
    show zpowOfInv inv a (-n) = inv (zpowOfInv inv a n)
    match n with
    | Int.ofNat 0 =>
      show a ^ 0 = inv (a ^ 0)
      rw [Semiring.pow_zero]
      exact (inv_unique_aux hmul h01 (Semiring.mul_one 1)).symm
    | Int.ofNat (k + 1) => rfl
    | Int.negSucc k =>
      show a ^ (k + 1) = inv (inv (a ^ (k + 1)))
      by_cases h : a ^ (k + 1) = 0
      · rw [h, hi0, hi0]
      · have h1 := hmul _ h
        exact (inv_unique_aux hmul h01 (by rw [CommSemiring.mul_comm]; exact h1)).symm

end FieldOfInv

/-- Residues modulo p.  A type of its own, so that division is the field's and not that of Fin. -/
abbrev Zp (p : Nat) : Type := Sig.ZP p

/-- What the construction needs of p: p ≥ 3 and Fermat's little theorem (proved for P and q in Primes.lean). -/
class FermatPrime (p : Nat) : Prop where
  three_le : 3 ≤ p
  fermat : ∀ x : Nat, x % p ≠ 0 → x ^ (p - 1) % p = 1

instance {p : Nat} [h : FermatPrime p] : NeZero p := ⟨by have := h.three_le; omega⟩
instance {p : Nat} [h : FermatPrime p] : Sig.PrimeMod p := ⟨h.three_le, h.fermat⟩
instance : FermatPrime P := ⟨by decide +kernel, fermat_P⟩
instance : FermatPrime q := ⟨by decide +kernel, fermat_q⟩

namespace Zp
variable {p : Nat} [FermatPrime p]

/-- The representative in [0, p). -/
abbrev val {p : Nat} (x : Zp p) : Nat := Sig.ZP.val x
/-- The residue of a natural number. -/
abbrev ofNat (p : Nat) [FermatPrime p] (n : Nat) : Zp p := Sig.ZP.ofNat n

omit [FermatPrime p] in
theorem val_lt (x : Zp p) : x.val < p := Fin.isLt x
omit [FermatPrime p] in
theorem ext {x y : Zp p} (h : x.val = y.val) : x = y := Fin.ext h
theorem val_ofNat (n : Nat) : (ofNat p n).val = n % p := rfl
theorem val_lit (n : Nat) : (OfNat.ofNat n : Zp p).val = n % p := rfl
theorem val_add (x y : Zp p) : (x + y).val = (x.val + y.val) % p := Fin.val_add x y
theorem val_mul (x y : Zp p) : (x * y).val = (x.val * y.val) % p := Fin.val_mul x y
theorem val_zero : (0 : Zp p).val = 0 := by rw [val_lit, Nat.zero_mod]
theorem val_one : (1 : Zp p).val = 1 := by
  show 1 % p = 1
  exact Nat.mod_eq_of_lt (by have := FermatPrime.three_le (p := p); omega)
theorem val_pow (x : Zp p) (k : Nat) : (x ^ k).val = x.val ^ k % p := by
  induction k with
  | zero => rw [Semiring.pow_zero, val_lit, Nat.pow_zero]
  | succ k ih => rw [Semiring.pow_succ, val_mul, ih, Nat.pow_succ, Nat.mod_mul_mod]
theorem val_neg_one : (-1 : Zp p).val = p - 1 := by
  have h3 := FermatPrime.three_le (p := p)
  have h : (-1 : Zp p) + 1 = 0 := by grind
  have h1 := congrArg val h
  rw [val_add, val_one, val_zero] at h1
  have h2 := val_lt (-1 : Zp p)
  by_cases h4 : (-1 : Zp p).val + 1 < p
  · rw [Nat.mod_eq_of_lt h4] at h1; omega
  · omega
theorem ne_zero_iff (x : Zp p) : x ≠ 0 ↔ x.val % p ≠ 0 := by
  rw [Nat.mod_eq_of_lt x.val_lt]
  constructor
  · intro h h0; exact h (ext (by rw [h0, val_zero]))
  · intro h h0; exact h (by rw [h0, val_zero])

end Zp

/-- specs/moulin-signing.md, section 1: shared values [x] lie in 𝔽_P. -/
abbrev FP := Zp P
/-- specs/moulin-majority.md, section 1: sharings modulo P or q. -/
abbrev Fq := Zp q

/-- K[√a]: pairs re + im √a. -/
structure Quad (K : Type) (a : K) where
  re : K
  im : K

namespace Quad
variable {K : Type} {a : K}

theorem ext' {x y : Quad K a} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

instance [DecidableEq K] : DecidableEq (Quad K a) := fun x y =>
  if h : x.re = y.re ∧ x.im = y.im then isTrue (ext' h.1 h.2)
  else isFalse (fun e => h (e ▸ ⟨rfl, rfl⟩))

section Ring
variable [CommRing K]
attribute [local instance] Semiring.natCast Ring.intCast

protected def add (x y : Quad K a) : Quad K a := ⟨x.re + y.re, x.im + y.im⟩
protected def mul (x y : Quad K a) : Quad K a := ⟨x.re * y.re + a * (x.im * y.im), x.re * y.im + x.im * y.re⟩
protected def neg (x : Quad K a) : Quad K a := ⟨-x.re, -x.im⟩
protected def sub (x y : Quad K a) : Quad K a := ⟨x.re - y.re, x.im - y.im⟩
protected def npow (x : Quad K a) : Nat → Quad K a
  | 0 => ⟨1, 0⟩
  | n + 1 => Quad.mul (Quad.npow x n) x

instance : CommRing (Quad K a) where
  add := Quad.add
  mul := Quad.mul
  neg := Quad.neg
  sub := Quad.sub
  natCast := ⟨fun n => ⟨(n : K), 0⟩⟩
  ofNat := fun n => ⟨⟨OfNat.ofNat n, 0⟩⟩
  nsmul := ⟨fun n x => Quad.mul ⟨(n : K), 0⟩ x⟩
  npow := ⟨Quad.npow⟩
  intCast := ⟨fun i => ⟨(i : K), 0⟩⟩
  zsmul := ⟨fun i x => Quad.mul ⟨(i : K), 0⟩ x⟩
  add_zero x := ext' (by show x.re + 0 = x.re; grind) (by show x.im + 0 = x.im; grind)
  add_comm x y := ext' (by show x.re + y.re = y.re + x.re; grind) (by show x.im + y.im = y.im + x.im; grind)
  add_assoc x y z := ext' (by show x.re + y.re + z.re = x.re + (y.re + z.re); grind)
    (by show x.im + y.im + z.im = x.im + (y.im + z.im); grind)
  mul_assoc x y z := ext' (by show (Quad.mul (Quad.mul x y) z).re = (Quad.mul x (Quad.mul y z)).re
                              simp only [Quad.mul]; grind)
    (by show (Quad.mul (Quad.mul x y) z).im = (Quad.mul x (Quad.mul y z)).im
        simp only [Quad.mul]; grind)
  mul_comm x y := ext' (by show (Quad.mul x y).re = (Quad.mul y x).re; simp only [Quad.mul]; grind)
    (by show (Quad.mul x y).im = (Quad.mul y x).im; simp only [Quad.mul]; grind)
  mul_one x := ext' (by show x.re * 1 + a * (x.im * 0) = x.re; grind) (by show x.re * 0 + x.im * 1 = x.im; grind)
  one_mul x := ext' (by show 1 * x.re + a * (0 * x.im) = x.re; grind) (by show 1 * x.im + 0 * x.re = x.im; grind)
  mul_zero x := ext' (by show x.re * 0 + a * (x.im * 0) = 0; grind) (by show x.re * 0 + x.im * 0 = 0; grind)
  right_distrib x y z := ext'
    (by show (Quad.mul (Quad.add x y) z).re = (Quad.add (Quad.mul x z) (Quad.mul y z)).re
        simp only [Quad.mul, Quad.add]; grind)
    (by show (Quad.mul (Quad.add x y) z).im = (Quad.add (Quad.mul x z) (Quad.mul y z)).im
        simp only [Quad.mul, Quad.add]; grind)
  left_distrib x y z := ext'
    (by show (Quad.mul x (Quad.add y z)).re = (Quad.add (Quad.mul x y) (Quad.mul x z)).re
        simp only [Quad.mul, Quad.add]; grind)
    (by show (Quad.mul x (Quad.add y z)).im = (Quad.add (Quad.mul x y) (Quad.mul x z)).im
        simp only [Quad.mul, Quad.add]; grind)
  zero_mul x := ext' (by show 0 * x.re + a * (0 * x.im) = 0; grind) (by show 0 * x.im + 0 * x.re = 0; grind)
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := ext' (Semiring.ofNat_succ n) (by show (0 : K) = 0 + 0; grind)
  ofNat_eq_natCast n := ext' (Semiring.ofNat_eq_natCast n) rfl
  nsmul_eq_natCast_mul _ _ := rfl
  neg_add_cancel x := ext' (by show -x.re + x.re = 0; grind) (by show -x.im + x.im = 0; grind)
  sub_eq_add_neg x y := ext' (by show x.re - y.re = x.re + -y.re; grind) (by show x.im - y.im = x.im + -y.im; grind)
  neg_zsmul i x := ext'
    (by show ((-i : Int) : K) * x.re + a * (0 * x.im) = -(((i : Int) : K) * x.re + a * (0 * x.im))
        rw [Ring.intCast_neg]; grind)
    (by show ((-i : Int) : K) * x.im + 0 * x.re = -(((i : Int) : K) * x.im + 0 * x.re)
        rw [Ring.intCast_neg]; grind)
  zsmul_natCast_eq_nsmul n x := by
    show Quad.mul ⟨((n : Int) : K), 0⟩ x = Quad.mul ⟨(n : K), 0⟩ x
    rw [Ring.intCast_natCast]
  intCast_ofNat n := ext' (Ring.intCast_ofNat n) rfl
  intCast_neg i := ext' (Ring.intCast_neg i) (by show (0 : K) = -0; grind)

theorem add_re (x y : Quad K a) : (x + y).re = x.re + y.re := rfl
theorem add_im (x y : Quad K a) : (x + y).im = x.im + y.im := rfl
theorem mul_re (x y : Quad K a) : (x * y).re = x.re * y.re + a * (x.im * y.im) := rfl
theorem mul_im (x y : Quad K a) : (x * y).im = x.re * y.im + x.im * y.re := rfl
theorem one_re : (1 : Quad K a).re = 1 := rfl
theorem one_im : (1 : Quad K a).im = 0 := rfl

/-- The embedding of K, and the adjoined root. -/
def emb (a : K) (c : K) : Quad K a := ⟨c, 0⟩
def root (a : K) : Quad K a := ⟨0, 1⟩

theorem emb_add (b c : K) : emb a (b + c) = emb a b + emb a c :=
  ext' rfl (by show (0 : K) = 0 + 0; grind)
theorem emb_mul (b c : K) : emb a (b * c) = emb a b * emb a c :=
  ext' (by show b * c = b * c + a * (0 * 0); grind) (by show (0 : K) = b * 0 + 0 * c; grind)
theorem emb_one : emb a 1 = 1 := rfl
theorem root_mul_root : root a * root a = emb a a :=
  ext' (by show 0 * 0 + a * (1 * 1) = a; grind) (by show (0 : K) * 1 + 1 * 0 = 0; grind)
end Ring

section Field
variable [Field K]

theorem norm_ne_zero (ha : ∀ x : K, x * x ≠ a) (x : Quad K a) (hx : x ≠ 0) :
    x.re * x.re - a * (x.im * x.im) ≠ 0 := by
  intro h
  by_cases him : x.im = 0
  · have : x.re * x.re = 0 := by grind
    have hre : x.re = 0 := by rcases Field.of_mul_eq_zero this with h | h <;> exact h
    exact hx (ext' hre him)
  · apply ha (x.re * x.im⁻¹)
    have := Field.mul_inv_cancel him
    grind

protected def inv (x : Quad K a) : Quad K a :=
  ⟨x.re * (x.re * x.re - a * (x.im * x.im))⁻¹, -x.im * (x.re * x.re - a * (x.im * x.im))⁻¹⟩

/-- K a field and a not a square in K: K[√a] is a field. -/
@[reducible] def field (ha : ∀ x : K, x * x ≠ a) : Field (Quad K a) :=
  fieldOfInv Quad.inv
    (fun h => Field.zero_ne_one (α := K) (congrArg Quad.re h))
    (ext' (by show (0 : K) * _ = 0; grind) (by show -(0 : K) * _ = 0; grind))
    (fun x hx => by
      have h := Field.mul_inv_cancel (norm_ne_zero ha x hx)
      refine ext' ?_ ?_
      · rw [mul_re, one_re]; simp only [Quad.inv]; grind
      · rw [mul_im, one_im]; simp only [Quad.inv]; grind)

theorem root_not_square (ha : ∀ x : K, x * x ≠ a) {i : K} (hi : i * i = -1) :
    ∀ x : Quad K a, x * x ≠ root a := by
  intro x h
  have h1 : x.re * x.re + a * (x.im * x.im) = 0 := congrArg Quad.re h
  have h2 : x.re * x.im + x.im * x.re = 1 := congrArg Quad.im h
  have him : x.im ≠ 0 := by
    intro h0
    apply Field.zero_ne_one (α := K)
    rw [← h2, h0]; grind
  apply ha (i * x.re * x.im⁻¹)
  have := Field.mul_inv_cancel him
  grind

end Field
end Quad

end Fields
