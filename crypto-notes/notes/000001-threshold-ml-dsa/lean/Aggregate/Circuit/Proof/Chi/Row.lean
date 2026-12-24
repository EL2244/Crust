import Mathlib
/-! # The Keccak chi row as a form of rank 4

This module writes the Boolean check of one row of Keccak's chi and iota as two products plus a linear part, over a
commutative ring of characteristic 2. It proves that this row value equals the sum over x of gamma_x times the error
bit of chi at x whenever delta_(x+1) delta_(x+2) = gamma_x for each x. It also proves that a sum of weights times bits vanishes exactly when every bit is zero,
provided the weights are independent over GF(2). It then
fixes the byte constants of the code, embeds them through a root of the AES polynomial, and shows that the code's chi
row and its generic AND row take the same form. These rows are the ones that the zerocheck of the Boolean half of the inner proof (section 8 of specs/aggregate-inner-proof.md) checks. -/

namespace Aggregate.Circuit.Chi
open Finset

section Abstract
variable {F : Type*} [CommRing F]

/-- `bit b` reads the Boolean `b` as an element of the ring `F`. It is 1 for `true` and 0 for `false`. -/
def bit (b : Bool) : F := if b then 1 else 0

@[simp] theorem bit_true : (bit true : F) = 1 := rfl
@[simp] theorem bit_false : (bit false : F) = 0 := rfl
theorem bit_and (a b : Bool) : (bit (a && b) : F) = bit a * bit b := by cases a <;> cases b <;> simp
theorem bit_sq (a : Bool) : (bit a : F) ^ 2 = bit a := by cases a <;> simp

variable [CharP F 2]

theorem two_eq : (2 : F) = 0 := CharTwo.two_eq_zero
theorem bit_xor (a b : Bool) : (bit (a ^^ b) : F) = bit a + bit b := by
  cases a <;> cases b <;> simp [CharTwo.add_self_eq_zero]
theorem bit_not (a : Bool) : (bit (!a) : F) = 1 + bit a := by
  cases a <;> simp [CharTwo.add_self_eq_zero]

theorem rank4 (D : Fin 5 → F) :
    (D 2 + D 4) * (D 0 + D 3) + (D 1 + D 2) * (D 0 + D 1) + D 1 ^ 2 = ∑ x : Fin 5, D (x + 1) * D (x + 2) := by
  have h2 : (2 : F) = 0 := two_eq
  simp only [Fin.sum_univ_five]
  show _ = D 1 * D 2 + D 2 * D 3 + D 3 * D 4 + D 4 * D 0 + D 0 * D 1
  linear_combination (D 0 * D 2 + D 1 ^ 2) * h2

end Abstract

def chi (B rc : Fin 5 → Bool) (x : Fin 5) : Bool := (B x ^^ (!B (x + 1) && B (x + 2))) ^^ rc x

def err (B O rc : Fin 5 → Bool) (x : Fin 5) : Bool := O x ^^ chi B rc x

theorem err_eq_false_iff (B O rc : Fin 5 → Bool) (x : Fin 5) : err B O rc x = false ↔ O x = chi B rc x := by
  unfold err; cases O x <;> cases chi B rc x <;> simp

section Note
variable {F : Type*} [CommRing F] [CharP F 2]

def rowNote (γ δ : Fin 5 → F) (B O rc : Fin 5 → Bool) : F :=
  let D : Fin 5 → F := fun x => δ x * bit (B x)
  (D 2 + D 4) * (D 0 + D 3) + (D 1 + D 2) * (D 0 + D 1) +
    (∑ x, γ x * (bit (B x) + bit (B (x + 2)) + bit (O x) + bit (rc x)) + δ 1 ^ 2 * bit (B 1))

theorem rowNote_eq (γ δ : Fin 5 → F) (hδ : ∀ x, δ (x + 1) * δ (x + 2) = γ x) (B O rc : Fin 5 → Bool) :
    rowNote γ δ B O rc = ∑ x, γ x * bit (err B O rc x) := by
  have h2 : (2 : F) = 0 := two_eq
  have hr := rank4 (fun x => δ x * (bit (B x) : F))
  have hs : (bit (B 1) : F) ^ 2 = bit (B 1) := bit_sq _
  have he : ∀ x, γ x * (bit (err B O rc x) : F) =
      δ (x + 1) * bit (B (x + 1)) * (δ (x + 2) * bit (B (x + 2))) +
        γ x * (bit (B x) + bit (B (x + 2)) + bit (O x) + bit (rc x)) := by
    intro x
    simp only [err, chi, bit_xor, bit_and, bit_not]
    rw [← hδ x]; ring
  simp only [he, Finset.sum_add_distrib, rowNote]
  rw [← hr]
  linear_combination (-(δ 1 ^ 2)) * hs

end Note

section Independent
variable {F : Type*} [CommRing F] [Algebra (ZMod 2) F]

theorem bit_eq_smul (b : Bool) (w : F) : w * bit b = (if b then (1 : ZMod 2) else 0) • w := by
  cases b <;> simp

theorem sum_bit_eq_zero_iff {ι : Type*} [Fintype ι] {w : ι → F} (hw : LinearIndependent (ZMod 2) w)
    (e : ι → Bool) : ∑ i, w i * bit (e i) = 0 ↔ ∀ i, e i = false := by
  constructor
  · intro h i
    simp only [bit_eq_smul] at h
    have := Fintype.linearIndependent_iff.mp hw _ h i
    cases hi : e i
    · rfl
    · simp [hi] at this
  · intro h; simp [h]

end Independent

def f8mulLoop : ℕ → UInt8 → UInt8 → UInt8 → UInt8
  | 0, _, _, r => r
  | n + 1, a, b, r =>
    if b != 0 then
      f8mulLoop n ((a <<< 1) ^^^ (if a &&& 0x80 != 0 then 0x1b else 0)) (b >>> 1) (if b &&& 1 != 0 then r ^^^ a else r)
    else r
def f8mul (a b : UInt8) : UInt8 := f8mulLoop 8 a b 0

def f8powLoop : ℕ → ℕ → UInt8 → UInt8 → UInt8
  | 0, _, r, _ => r
  | n + 1, e, r, x => if e != 0 then f8powLoop n (e / 2) (if e % 2 != 0 then f8mul r x else r) (f8mul x x) else r
def f8pow (a : UInt8) (e : ℕ) : UInt8 := f8powLoop 32 e 1 a
def f8inv (a : UInt8) : UInt8 := f8pow a 254
def f8sqrt (a : UInt8) : UInt8 := f8pow a 128

def GAMMA : Fin 5 → UInt8 := ![1, 2, 4, 8, 16]
def DELTA (k : Fin 5) : UInt8 := f8mul (f8sqrt (f8pow 2 10)) (f8inv (f8mul (GAMMA k) (GAMMA (k + 2))))
def ALPHA : UInt8 := 2
def LIN_B (x : Fin 5) : UInt8 :=
  let t := GAMMA x ^^^ GAMMA (x + 3)
  if x = 1 then t ^^^ f8mul (DELTA 1) (DELTA 1) else t
def PAIRS : Fin 4 → Fin 5 × Fin 5 := ![(2, 4), (0, 3), (1, 2), (0, 1)]

theorem DELTA_eq : ∀ k, DELTA k = (![8, 2, 0x8d, 4, 1] : Fin 5 → UInt8) k := by decide +kernel
theorem LIN_B_eq : ∀ k, LIN_B k = (![9, 22, 5, 10, 20] : Fin 5 → UInt8) k := by decide +kernel

section Code
variable {F : Type*} [CommRing F]

def emb (A : F) (b : UInt8) : F := ∑ i : Fin 8, A ^ (i : ℕ) * bit (b.toNat.testBit i)

def IsAesRoot (A : F) : Prop := A ^ 8 + A ^ 4 + A ^ 3 + A + 1 = 0

theorem emb_lit (A : F) (b : UInt8) : emb A b =
    bit (b.toNat.testBit 0) + A * bit (b.toNat.testBit 1) + A ^ 2 * bit (b.toNat.testBit 2) +
    A ^ 3 * bit (b.toNat.testBit 3) + A ^ 4 * bit (b.toNat.testBit 4) + A ^ 5 * bit (b.toNat.testBit 5) +
    A ^ 6 * bit (b.toNat.testBit 6) + A ^ 7 * bit (b.toNat.testBit 7) := by
  simp [emb, Fin.sum_univ_eight]

theorem emb_gamma (A : F) (x : Fin 5) : emb A (GAMMA x) = A ^ (x : ℕ) := by
  fin_cases x <;> simp (config := { decide := true }) [emb_lit, GAMMA, bit]

theorem emb_alpha (A : F) : emb A ALPHA = A := by
  simp (config := { decide := true }) [emb_lit, ALPHA, bit]

theorem emb_delta (A : F) (x : Fin 5) :
    emb A (DELTA x) = (![A ^ 3, A, 1 + A ^ 2 + A ^ 3 + A ^ 7, A ^ 2, 1] : Fin 5 → F) x := by
  rw [DELTA_eq]
  fin_cases x <;> simp (config := { decide := true }) [emb_lit, bit]

theorem emb_linb (A : F) (x : Fin 5) :
    emb A (LIN_B x) = (![1 + A ^ 3, A + A ^ 2 + A ^ 4, 1 + A ^ 2, A + A ^ 3, A ^ 2 + A ^ 4] : Fin 5 → F) x := by
  rw [LIN_B_eq]
  fin_cases x <;> simp (config := { decide := true }) [emb_lit, bit]

def rowCode (A : F) (B O rc : Fin 5 → Bool) : F :=
  let d : Fin 5 → F := fun x => bit (B x) * emb A (DELTA x)
  let f : Fin 4 → F := fun i => d (PAIRS i).1 + d (PAIRS i).2
  let lin : F := ∑ x, ((bit (O x) + bit (rc x)) * emb A (GAMMA x) + bit (B x) * emb A (LIN_B x))
  f 0 * f 1 + f 2 * f 3 + lin

variable [CharP F 2]

theorem delta_mul {A : F} (hA : IsAesRoot A) (x : Fin 5) :
    emb A (DELTA (x + 1)) * emb A (DELTA (x + 2)) = A ^ (x : ℕ) := by
  have h2 : (2 : F) = 0 := two_eq
  unfold IsAesRoot at hA
  simp only [emb_delta]
  fin_cases x
  · show A * (1 + A ^ 2 + A ^ 3 + A ^ 7) = A ^ 0
    linear_combination hA - h2
  · show (1 + A ^ 2 + A ^ 3 + A ^ 7) * A ^ 2 = A ^ 1
    linear_combination A * hA - A * h2
  · show A ^ 2 * 1 = A ^ 2
    ring
  · show 1 * A ^ 3 = A ^ 3
    ring
  · show A ^ 3 * A = A ^ 4
    ring

omit [CharP F 2] in
theorem rowCode_eq_rowNote (A : F) (B O rc : Fin 5 → Bool) :
    rowCode A B O rc = rowNote (fun x => A ^ (x : ℕ)) (fun x => emb A (DELTA x)) B O rc := by
  simp only [rowCode, rowNote, emb_gamma, emb_linb, emb_delta, PAIRS, Fin.sum_univ_five]
  simp
  ring

theorem rowCode_eq {A : F} (hA : IsAesRoot A) (B O rc : Fin 5 → Bool) :
    rowCode A B O rc = ∑ x : Fin 5, A ^ (x : ℕ) * bit (err B O rc x) := by
  rw [rowCode_eq_rowNote]
  exact rowNote_eq (fun x => A ^ (x : ℕ)) (fun x => emb A (DELTA x)) (fun x => delta_mul hA x) B O rc

def genCode (A : F) (a1 b1 c1 a2 b2 c2 : Bool) : F :=
  bit a1 * bit b1 + bit a2 * emb A ALPHA * bit b2 + (bit c1 + bit c2 * emb A ALPHA)

def genErr (a1 b1 c1 a2 b2 c2 : Bool) : Fin 2 → Bool := ![c1 ^^ (a1 && b1), c2 ^^ (a2 && b2)]

theorem genCode_eq (A : F) (a1 b1 c1 a2 b2 c2 : Bool) :
    genCode A a1 b1 c1 a2 b2 c2 = ∑ j : Fin 2, A ^ (j : ℕ) * bit (genErr a1 b1 c1 a2 b2 c2 j) := by
  simp [genCode, genErr, emb_alpha, Fin.sum_univ_two, bit_xor, bit_and]
  ring

end Code

end Aggregate.Circuit.Chi
