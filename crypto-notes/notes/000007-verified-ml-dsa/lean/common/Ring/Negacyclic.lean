import Ring.Base
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.unusedSectionVars false
namespace Sig
open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

/-- Elements of R[X]/(X^256 + 1). -/
structure NP (R : Type) [CommRing R] where
  f : Int → R
  anti : ∀ i, f (i + 256) = - f i

namespace NP
variable {R : Type} [CommRing R]

theorem ext' {a b : NP R} (h : ∀ i, a.f i = b.f i) : a = b := by
  cases a; cases b; congr; funext i; exact h i

theorem anti' (a : NP R) (i : Int) : a.f (i - 256) = - a.f i := by
  have := a.anti (i - 256)
  rw [show i - 256 + 256 = i by omega] at this
  rw [this]; grind

theorem per (a : NP R) (i : Int) : a.f (i + 512) = a.f i := by
  rw [show i + 512 = i + 256 + 256 by omega, a.anti, a.anti]; grind

theorem per_mul (a : NP R) (i : Int) (k : Int) : a.f (i + 512 * k) = a.f i := by
  have pos : ∀ (m : Nat) (i : Int), a.f (i + 512 * (m : Int)) = a.f i := by
    intro m
    induction m with
    | zero => intro i; congr 1; omega
    | succ m ih => intro i; rw [← ih i, ← a.per (i + 512 * (m : Int))]; congr 1; omega
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · exact pos m i
  · rw [← pos m (i + 512 * -(m : Int))]; congr 1; omega

/-- Coefficient i, for i < 256. -/
def coeff (a : NP R) (i : Nat) : R := a.f i

/-- The polynomial with coefficients c 0, …, c 255. -/
def ofCoeffs (c : Nat → R) : NP R where
  f k := if k % 512 < 256 then c (k % 256).toNat else - c (k % 256).toNat
  anti i := by
    rw [show (i + 256) % 256 = i % 256 by omega]
    by_cases h : i % 512 < 256
    · rw [if_pos h, if_neg (by omega)]
    · rw [if_neg h, if_pos (by omega)]; grind

theorem coeff_ofCoeffs (c : Nat → R) {i : Nat} (h : i < 256) : (ofCoeffs c).coeff i = c i := by
  simp only [coeff, ofCoeffs]
  rw [if_pos (by omega), show ((i : Int) % 256).toNat = i by omega]

theorem ext_coeff {a b : NP R} (h : ∀ i, i < 256 → a.coeff i = b.coeff i) : a = b := by
  apply ext'
  intro k
  have key : ∀ c : NP R, c.f k = if k % 512 < 256 then c.coeff (k % 256).toNat else - c.coeff (k % 256).toNat := by
    intro c
    unfold coeff
    split
    · rw [← c.per_mul ((k % 256).toNat) (k / 512)]; congr 1; omega
    · rw [← c.anti, ← c.per_mul (((k % 256).toNat : Int) + 256) (k / 512)]; congr 1; omega
  rw [key a, key b, h _ (by omega)]

theorem ofCoeffs_coeff (a : NP R) : ofCoeffs a.coeff = a :=
  ext_coeff (fun _ hi => coeff_ofCoeffs _ hi)

/-- The sequence of the polynomial 1. -/
def delta (k : Int) : R := if k % 512 = 0 then 1 else if k % 512 = 256 then -1 else 0

theorem delta_anti (i : Int) : (delta (i + 256) : R) = - delta i := by
  unfold delta
  by_cases h : i % 512 = 0
  · rw [if_neg (by omega), if_pos (by omega), if_pos h]
  · by_cases h' : i % 512 = 256
    · rw [if_pos (by omega), if_neg h, if_pos h']; grind
    · rw [if_neg (by omega), if_neg (by omega), if_neg h, if_neg h']; grind

/-- The constant polynomial r. -/
def C (r : R) : NP R := ⟨fun k => r * delta k, fun i => by rw [delta_anti]; grind⟩

instance : Add (NP R) := ⟨fun a b => ⟨fun k => a.f k + b.f k, fun i => by rw [a.anti, b.anti]; grind⟩⟩
instance : Neg (NP R) := ⟨fun a => ⟨fun k => - a.f k, fun i => by rw [a.anti]⟩⟩
instance : Sub (NP R) := ⟨fun a b => ⟨fun k => a.f k - b.f k, fun i => by rw [a.anti, b.anti]; grind⟩⟩
instance : Mul (NP R) := ⟨fun a b => ⟨fun k => sumTo 256 (fun i => a.f i * b.f (k - i)), fun k => by
  rw [← sumTo_neg]
  exact sumTo_congr (fun i _ => by rw [show k + 256 - i = k - i + 256 by omega, b.anti]; grind)⟩⟩

theorem add_f (a b : NP R) (k : Int) : (a + b).f k = a.f k + b.f k := rfl
theorem neg_f (a : NP R) (k : Int) : (-a).f k = - a.f k := rfl
theorem sub_f (a b : NP R) (k : Int) : (a - b).f k = a.f k - b.f k := rfl
theorem mul_f (a b : NP R) (k : Int) : (a * b).f k = sumTo 256 (fun i => a.f i * b.f (k - i)) := rfl
theorem C_f (r : R) (k : Int) : (C r).f k = r * delta k := rfl

theorem prod_per (a b : NP R) (k i : Int) :
    a.f (i + (256 : Nat)) * b.f (k - (i + (256 : Nat))) = a.f i * b.f (k - i) := by
  rw [show k - (i + (256 : Nat)) = k - i - 256 by omega, b.anti', show i + (256 : Nat) = i + 256 by omega,
    a.anti]; grind

protected theorem mul_comm (a b : NP R) : a * b = b * a := by
  apply ext'; intro k
  rw [mul_f, mul_f, ← sumTo_reflect 256 (fun i => a.f i * b.f (k - i)) (prod_per a b k) k]
  exact sumTo_congr (fun i _ => by rw [show k - (k - (i : Int)) = i by omega]; grind)

protected theorem mul_assoc (a b c : NP R) : a * b * c = a * (b * c) := by
  apply ext'; intro k
  simp only [mul_f]
  have h1 : sumTo 256 (fun j => sumTo 256 (fun i => a.f i * b.f (j - i)) * c.f (k - j))
      = sumTo 256 (fun j => sumTo 256 (fun i => a.f i * (b.f (j - i) * c.f (k - j)))) :=
    sumTo_congr (fun j _ => by rw [← sumTo_mul_right]; exact sumTo_congr (fun i _ => by grind))
  rw [h1, sumTo_comm]
  apply sumTo_congr; intro i _
  rw [sumTo_mul_left]
  congr 1
  rw [← sumTo_shift 256 (fun j => b.f j * c.f (k - i - j)) (prod_per b c (k - i)) (-i)]
  exact sumTo_congr (fun j _ => by
    rw [show (j : Int) + -(i : Int) = j - i by omega, show k - i - (j - i) = k - j by omega])

theorem C_mul_f (r : R) (a : NP R) (k : Int) : (C r * a).f k = r * a.f k := by
  rw [mul_f, sumTo_single 256 0 _ (by omega)]
  · rw [C_f, show (delta ((0 : Nat) : Int) : R) = 1 from if_pos (by omega), show k - ((0 : Nat) : Int) = k by omega]; grind
  · intro i hi h0
    rw [C_f, show (delta (i : Int) : R) = 0 by unfold delta; rw [if_neg (by omega), if_neg (by omega)]]; grind

protected theorem left_distrib (a b c : NP R) : a * (b + c) = a * b + a * c := by
  apply ext'; intro k
  rw [add_f, mul_f, mul_f, mul_f, ← sumTo_add]
  exact sumTo_congr (fun i _ => by rw [add_f]; grind)

theorem C_add (r s : R) : C (r + s) = C r + C s := ext' (fun k => by rw [add_f, C_f, C_f, C_f]; grind)
theorem C_neg (r : R) : C (-r) = - C r := ext' (fun k => by rw [neg_f, C_f, C_f]; grind)
def npow (a : NP R) : Nat → NP R
  | 0 => C 1
  | n + 1 => npow a n * a

instance : CommRing (NP R) where
  natCast := ⟨fun n => C (n : R)⟩
  ofNat n := ⟨C (OfNat.ofNat n)⟩
  nsmul := ⟨fun n a => C (n : R) * a⟩
  npow := ⟨npow⟩
  intCast := ⟨fun n => C (n : R)⟩
  zsmul := ⟨fun n a => C (n : R) * a⟩
  add_zero a := ext' (fun k => by show a.f k + 0 * delta k = a.f k; grind)
  add_comm a b := ext' (fun k => by rw [add_f, add_f]; grind)
  add_assoc a b c := ext' (fun k => by simp only [add_f]; grind)
  mul_assoc := NP.mul_assoc
  mul_comm := NP.mul_comm
  mul_one a := ext' (fun k => by
    show (a * C 1).f k = a.f k
    rw [NP.mul_comm, C_mul_f]; grind)
  one_mul a := ext' (fun k => by
    show (C 1 * a).f k = a.f k
    rw [C_mul_f]; grind)
  left_distrib := NP.left_distrib
  right_distrib a b c := by rw [NP.mul_comm, NP.left_distrib, NP.mul_comm c, NP.mul_comm c]
  mul_zero a := ext' (fun k => by
    show (a * C 0).f k = 0 * delta k
    rw [NP.mul_comm, C_mul_f]; grind)
  zero_mul a := ext' (fun k => by
    show (C 0 * a).f k = 0 * delta k
    rw [C_mul_f]; grind)
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    show C (OfNat.ofNat (n + 1)) = C (OfNat.ofNat n) + C 1
    rw [Semiring.ofNat_succ, C_add]
  ofNat_eq_natCast n := by
    show C (OfNat.ofNat n) = C (n : R)
    rw [Semiring.ofNat_eq_natCast]
  nsmul_eq_natCast_mul _ _ := rfl
  neg_add_cancel a := ext' (fun k => by show - a.f k + a.f k = 0 * delta k; grind)
  sub_eq_add_neg a b := ext' (fun k => by rw [sub_f, add_f, neg_f]; grind)
  neg_zsmul i a := ext' (fun k => by
    show (C ((-i : Int) : R) * a).f k = - (C (i : R) * a).f k
    rw [C_mul_f, C_mul_f, Ring.intCast_neg]; grind)
  zsmul_natCast_eq_nsmul n a := by
    show C (((n : Int)) : R) * a = C (n : R) * a
    rw [Ring.intCast_natCast]
  intCast_ofNat n := by
    show C (((OfNat.ofNat n : Int)) : R) = C (OfNat.ofNat n)
    rw [Ring.intCast_ofNat]
  intCast_neg i := by
    show C ((-i : Int) : R) = - C (i : R)
    rw [Ring.intCast_neg, C_neg]

theorem zero_f (k : Int) : (0 : NP R).f k = 0 := by show 0 * delta k = 0; grind
theorem one_eq : (1 : NP R) = C 1 := rfl
theorem ofNat_eq (n : Nat) : (OfNat.ofNat n : NP R) = C (OfNat.ofNat n) := rfl

theorem sumTo_f (n : Nat) (a : Nat → NP R) (k : Int) :
    (sumTo n a).f k = sumTo n (fun i => (a i).f k) := by
  induction n with
  | zero => rw [sumTo_zero, sumTo_zero]; exact zero_f k
  | succ n ih => rw [sumTo_succ, sumTo_succ, add_f, ih]

/-- The conjugate a* = a(X^{-1}). -/
def conj (a : NP R) : NP R :=
  ⟨fun k => a.f (-k), fun i => by rw [show -(i + 256) = -i - 256 by omega, a.anti']⟩

theorem conj_f (a : NP R) (k : Int) : a.conj.f k = a.f (-k) := rfl

/-- The inner product of the coefficient vectors. -/
def ip (a b : NP R) : R := sumTo 256 (fun i => a.coeff i * b.coeff i)

theorem ip_eq (a b : NP R) : ip a b = (a * b.conj).coeff 0 := by
  unfold ip coeff
  rw [mul_f]
  exact sumTo_congr (fun i _ => by rw [conj_f]; congr 2; omega)

/-- A ring homomorphism. -/
structure IsHom {S : Type} [CommRing S] (φ : R → S) : Prop where
  map_one : φ 1 = 1
  map_add : ∀ a b, φ (a + b) = φ a + φ b
  map_mul : ∀ a b, φ (a * b) = φ a * φ b

section hom
variable {S : Type} [CommRing S] {φ : R → S}

theorem IsHom.map_zero (h : IsHom φ) : φ 0 = 0 := by
  have := h.map_add 0 0
  rw [show (0 : R) + 0 = 0 by grind] at this; grind

theorem IsHom.map_neg (h : IsHom φ) (a : R) : φ (-a) = - φ a := by
  have := h.map_add a (-a)
  rw [show a + -a = 0 by grind, h.map_zero] at this; grind

theorem IsHom.map_sub (h : IsHom φ) (a b : R) : φ (a - b) = φ a - φ b := by
  rw [show a - b = a + -b by grind, h.map_add, h.map_neg]; grind

theorem IsHom.map_sumTo (h : IsHom φ) (n : Nat) (f : Nat → R) :
    φ (sumTo n f) = sumTo n (fun i => φ (f i)) := by
  induction n with
  | zero => rw [sumTo_zero, sumTo_zero, h.map_zero]
  | succ n ih => rw [sumTo_succ, sumTo_succ, h.map_add, ih]

theorem isHom_intCast : IsHom (fun a : Int => (a : S)) :=
  ⟨Ring.intCast_one, Ring.intCast_add, Ring.intCast_mul⟩

/-- Apply a homomorphism to each coefficient. -/
def map (h : IsHom φ) (a : NP R) : NP S := ⟨fun k => φ (a.f k), fun i => by rw [a.anti, h.map_neg]⟩

theorem map_f (h : IsHom φ) (a : NP R) (k : Int) : (map h a).f k = φ (a.f k) := rfl
theorem map_coeff (h : IsHom φ) (a : NP R) (k : Nat) : (map h a).coeff k = φ (a.coeff k) := rfl
theorem map_delta (h : IsHom φ) (k : Int) : φ (delta k) = delta k := by
  unfold delta
  split
  · exact h.map_one
  · split
    · rw [h.map_neg, h.map_one]
    · exact h.map_zero

theorem map_C (h : IsHom φ) (r : R) : map h (C r) = C (φ r) :=
  ext' (fun k => by rw [map_f, C_f, C_f, h.map_mul, map_delta h])

theorem isHom_map (h : IsHom φ) : IsHom (map h) where
  map_one := by rw [one_eq, map_C, h.map_one]; rfl
  map_add a b := ext' (fun k => by rw [map_f, add_f, add_f, h.map_add]; rfl)
  map_mul a b := ext' (fun k => by
    rw [map_f, mul_f, mul_f, h.map_sumTo]
    exact sumTo_congr (fun i _ => h.map_mul _ _))

end hom

end NP
end Sig
