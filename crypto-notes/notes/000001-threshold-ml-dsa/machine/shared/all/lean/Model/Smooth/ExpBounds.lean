set_option linter.unusedSectionVars false
namespace Sm
open Lean.Grind Std
attribute [local instance] Semiring.natCast Ring.intCast

structure IsExp {K : Type} [Field K] [LE K] (E : K → K) : Prop where
  add : ∀ x y, E (x + y) = E x * E y
  low : ∀ x, 1 + x ≤ E x

section
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem cast_le {a b : Nat} (h : a ≤ b) : (a : K) ≤ (b : K) := OrderedRing.natCast_le_natCast_of_le a b h
theorem cast_lt {a b : Nat} (h : a < b) : (a : K) < (b : K) := OrderedRing.natCast_lt_natCast_of_lt a b h
theorem cast_pos {a : Nat} (h : 0 < a) : (0 : K) < (a : K) := OrderedRing.pos_natCast_of_pos a h
theorem cast_nonneg (a : Nat) : (0 : K) ≤ (a : K) := OrderedRing.natCast_nonneg
theorem cast_mul (a b : Nat) : ((a * b : Nat) : K) = (a : K) * (b : K) := Semiring.natCast_mul a b
theorem cast_add (a b : Nat) : ((a + b : Nat) : K) = (a : K) + (b : K) := Semiring.natCast_add a b
theorem cast_one : ((1 : Nat) : K) = 1 := Semiring.natCast_one
theorem cast_zero : ((0 : Nat) : K) = 0 := Semiring.natCast_zero
theorem cast_ofNat (n : Nat) : ((n : Nat) : K) = OfNat.ofNat n := (Semiring.ofNat_eq_natCast n).symm
theorem cast_sub {a b : Nat} (h : b ≤ a) : ((a - b : Nat) : K) = (a : K) - (b : K) := by
  have : a = (a - b) + b := by omega
  have h2 : (a : K) = ((a - b : Nat) : K) + (b : K) := by rw [← cast_add, ← this]
  grind

theorem mul_le_mul4 {a b c d : K} (h1 : a ≤ b) (h2 : c ≤ d) (ha : 0 ≤ a) (hc : 0 ≤ c) : a * c ≤ b * d := by
  have t1 : a * c ≤ b * c := OrderedRing.mul_le_mul_of_nonneg_right h1 hc
  have t2 : b * c ≤ b * d := OrderedRing.mul_le_mul_of_nonneg_left h2 (by grind)
  grind

theorem le_of_mul_le_mul_pos {a b c : K} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b :=
  (Field.IsOrdered.mul_le_mul_iff_of_pos_right hc).mp h
theorem lt_of_mul_lt_mul_pos {a b c : K} (h : a * c < b * c) (hc : 0 < c) : a < b :=
  (Field.IsOrdered.mul_lt_mul_iff_of_pos_right hc).mp h

namespace IsExp
variable {E : K → K} (hE : IsExp E)
include hE

theorem zero : E 0 = 1 := by
  have h1 := hE.add 0 0
  have h2 := hE.low 0
  have h3 : E 0 ≠ 0 := by grind
  have h4 : (0 : K) + 0 = 0 := by grind
  rw [h4] at h1
  grind

theorem mul_neg (x : K) : E x * E (-x) = 1 := by
  rw [← hE.add]
  have : x + -x = 0 := by grind
  rw [this, hE.zero]

theorem pos (x : K) : 0 < E x := by
  have h2 : (2 : K) ≠ 0 := by grind
  have hx : x = x / 2 + x / 2 := by grind
  have h1 : E x = E (x / 2) ^ 2 := by
    have := hE.add (x / 2) (x / 2)
    rw [← hx] at this
    grind
  have h3 : E (x / 2) ≠ 0 := by
    intro h
    have := hE.mul_neg (x / 2)
    rw [h] at this
    grind
  rw [h1]
  exact OrderedRing.sq_pos h3

theorem mono {x y : K} (h : x ≤ y) : E x ≤ E y := by
  have h1 : E y = E x * E (y - x) := by
    rw [← hE.add]; congr 1; grind
  have h2 := hE.low (y - x)
  have h3 : (1 : K) ≤ E (y - x) := by grind
  have h4 := OrderedRing.mul_le_mul_of_nonneg_left h3 (c := E x) (by have := hE.pos x; grind)
  grind

theorem up (x : K) : E x * (1 - x) ≤ 1 := by
  have h1 := hE.low (-x)
  have h2 := hE.mul_neg x
  have h3 : 1 - x ≤ E (-x) := by grind
  have h4 := OrderedRing.mul_le_mul_of_nonneg_left h3 (c := E x) (by have := hE.pos x; grind)
  grind
end IsExp

def Enc (S : Nat) (x : K) (lo hi : Nat) : Prop := (lo : K) ≤ (S : K) * x ∧ (S : K) * x ≤ (hi : K)

def sqLo (S l : Nat) : Nat := l * l / S
def sqHi (S h : Nat) : Nat := h * h / S + 1
def itLo (S : Nat) : Nat → Nat → Nat
  | 0, l => l
  | k + 1, l => sqLo S (itLo S k l)
def itHi (S : Nat) : Nat → Nat → Nat
  | 0, h => h
  | k + 1, h => sqHi S (itHi S k h)

theorem div_floor_le (n S : Nat) : ((n / S : Nat) : K) * (S : K) ≤ (n : K) := by
  rw [← cast_mul]; exact cast_le (Nat.div_mul_le_self n S)
theorem le_div_succ (n S : Nat) (hS : 0 < S) : (n : K) ≤ ((n / S + 1 : Nat) : K) * (S : K) := by
  rw [← cast_mul]; apply cast_le
  have := Nat.lt_div_mul_add (a := n) hS
  rw [Nat.add_mul]; omega

theorem Enc.mul {S : Nat} (hS : 0 < S) {x y : K} {a b c d : Nat} (h1 : Enc S x a b) (h2 : Enc S y c d) :
    Enc S (x * y) (a * c / S) (b * d / S + 1) := by
  have hS' : (0 : K) < (S : K) := cast_pos hS
  have ha := cast_nonneg (K := K) a
  have hc := cast_nonneg (K := K) c
  constructor
  · have t := mul_le_mul4 h1.1 h2.1 ha hc
    have u := div_floor_le (K := K) (a * c) S
    rw [cast_mul] at u
    apply le_of_mul_le_mul_pos _ hS'
    grind
  · have t := mul_le_mul4 h1.2 h2.2 (by have := h1.1; grind) (by have := h2.1; grind)
    have u := le_div_succ (K := K) (b * d) S hS
    rw [cast_mul] at u
    apply le_of_mul_le_mul_pos _ hS'
    grind

theorem enc_iter {E : K → K} (hE : IsExp E) {S : Nat} (hS : 0 < S) {y : K} {l h : Nat} (h0 : Enc S (E y) l h) :
    ∀ k : Nat, Enc S (E (((2 ^ k : Nat) : K) * y)) (itLo S k l) (itHi S k h)
  | 0 => by
    have : ((2 ^ 0 : Nat) : K) * y = y := by rw [Nat.pow_zero, cast_one]; grind
    rw [this]; exact h0
  | k + 1 => by
    have ih := enc_iter hE hS h0 k
    have e : ((2 ^ (k + 1) : Nat) : K) * y = ((2 ^ k : Nat) : K) * y + ((2 ^ k : Nat) : K) * y := by
      rw [Nat.pow_succ, cast_mul, cast_ofNat 2]; grind
    rw [e, hE.add]
    exact Enc.mul hS ih ih

def negLo (S k a b : Nat) : Nat := itLo S k (S * (b * 2 ^ k - a) / (b * 2 ^ k))
def negHi (S k a b : Nat) : Nat := itHi S k (S * (b * 2 ^ k) / (b * 2 ^ k + a) + 1)
def posLo (S k a b : Nat) : Nat := itLo S k (S * (b * 2 ^ k + a) / (b * 2 ^ k))
def posHi (S k a b : Nat) : Nat := itHi S k (S * (b * 2 ^ k) / (b * 2 ^ k - a) + 1)

theorem start_lo {S D a y e n : K} (hD : 0 < D) (hS : 0 < S) (hy : y * D = a) (u : n * D ≤ S * (D + a))
    (l : 1 + y ≤ e) : n ≤ S * e := by
  have l2 := OrderedRing.mul_le_mul_of_nonneg_left l (c := S * D) (OrderedRing.mul_nonneg (by grind) (by grind))
  have e1 : S * D * (1 + y) = S * (D + a) := by grind
  have e2 : S * D * e = S * e * D := by grind
  rw [e1, e2] at l2
  exact le_of_mul_le_mul_pos (Std.le_trans u l2) hD

theorem start_hi {S D a y e n : K} (hD : 0 < D) (hS : 0 < S) (hy : y * D = a) (ha : 0 < D - a)
    (u : S * D ≤ n * (D - a)) (l : e * (1 - y) ≤ 1) : S * e ≤ n := by
  have l2 := OrderedRing.mul_le_mul_of_nonneg_left l (c := S * D) (OrderedRing.mul_nonneg (by grind) (by grind))
  have e1 : S * D * (e * (1 - y)) = S * e * (D - a) := by grind
  have e2 : S * D * 1 = S * D := by grind
  rw [e1, e2] at l2
  exact le_of_mul_le_mul_pos (Std.le_trans l2 u) ha

theorem split_div {a b t : K} (hb : 0 < b) (ht : 0 < t) : a / b = t * (a / (b * t)) ∧ a / (b * t) * (b * t) = a := by
  have h1 : b ≠ 0 := by grind
  have h2 : t ≠ 0 := by grind
  constructor <;> grind

theorem enc_neg {E : K → K} (hE : IsExp E) {S k a b : Nat} (hS : 0 < S) (hb : 0 < b) (ha : a ≤ b * 2 ^ k) :
    Enc S (E (-((a : K) / (b : K)))) (negLo S k a b) (negHi S k a b) := by
  have hD : 0 < b * 2 ^ k := Nat.mul_pos hb (Nat.two_pow_pos k)
  have hD' : (0 : K) < ((b * 2 ^ k : Nat) : K) := cast_pos hD
  have hS' : (0 : K) < (S : K) := cast_pos hS
  have ha' := cast_nonneg (K := K) a
  have sd := split_div (a := (a : K)) (cast_pos hb) (cast_pos (Nat.two_pow_pos k))
  rw [← cast_mul] at sd
  have e : -((a : K) / (b : K)) = ((2 ^ k : Nat) : K) * (-((a : K) / ((b * 2 ^ k : Nat) : K))) := by
    rw [sd.1, Ring.mul_neg]
  rw [e]
  apply enc_iter hE hS
  have u1 := div_floor_le (K := K) (S * (b * 2 ^ k - a)) (b * 2 ^ k)
  rw [cast_mul S, cast_sub ha] at u1
  have u2 := le_div_succ (K := K) (S * (b * 2 ^ k)) (b * 2 ^ k + a) (by omega)
  rw [cast_mul S, cast_add (b * 2 ^ k) a] at u2
  have hy : (-((a : K) / ((b * 2 ^ k : Nat) : K))) * ((b * 2 ^ k : Nat) : K) = -(a : K) := by
    rw [Ring.neg_mul, sd.2]
  generalize ((b * 2 ^ k : Nat) : K) = D at *
  constructor
  · exact start_lo hD' hS' hy (by rw [← Ring.sub_eq_add_neg]; exact u1) (hE.low _)
  · have e3 : D - -(a : K) = D + a := by grind
    exact start_hi hD' hS' hy (by rw [e3]; grind) (by rw [e3]; exact u2) (hE.up _)

theorem enc_pos {E : K → K} (hE : IsExp E) {S k a b : Nat} (hS : 0 < S) (hb : 0 < b) (ha : a < b * 2 ^ k) :
    Enc S (E ((a : K) / (b : K))) (posLo S k a b) (posHi S k a b) := by
  have hD : 0 < b * 2 ^ k := Nat.mul_pos hb (Nat.two_pow_pos k)
  have hD' : (0 : K) < ((b * 2 ^ k : Nat) : K) := cast_pos hD
  have hS' : (0 : K) < (S : K) := cast_pos hS
  have halt : (a : K) < ((b * 2 ^ k : Nat) : K) := cast_lt ha
  have sd := split_div (a := (a : K)) (cast_pos hb) (cast_pos (Nat.two_pow_pos k))
  rw [← cast_mul] at sd
  rw [sd.1]
  apply enc_iter hE hS
  have u1 := div_floor_le (K := K) (S * (b * 2 ^ k + a)) (b * 2 ^ k)
  rw [cast_mul S, cast_add (b * 2 ^ k) a] at u1
  have u2 := le_div_succ (K := K) (S * (b * 2 ^ k)) (b * 2 ^ k - a) (by omega)
  rw [cast_mul S, cast_sub (Nat.le_of_lt ha)] at u2
  have hy := sd.2
  generalize ((b * 2 ^ k : Nat) : K) = D at *
  constructor
  · exact start_lo hD' hS' hy u1 (hE.low _)
  · exact start_hi hD' hS' hy (OrderedAdd.sub_pos_iff.mpr halt) u2 (hE.up _)
end

end Sm
