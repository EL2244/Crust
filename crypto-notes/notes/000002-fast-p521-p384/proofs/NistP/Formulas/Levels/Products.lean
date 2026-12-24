import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.List.Forall2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Products of all but one

For `n ≥ 2` numbers, the `n` products of all but one of them and the product of all take `3 n - 5`
multiplications: prefix products on the way down, suffix products on the way back. Without any
inversion they put the sums of a level over one denominator. With one inversion of the product of all
and `n` further multiplications they give the `n` inverses: a variant of Montgomery's simultaneous inversion
("Speeding the Pollard and elliptic curve methods of factorization", Math. Comp. 48, 1987) with
`4 n - 5` multiplications for his `3 n - 3`, but only one multiplication a number after the inversion.

The count `3 n - 5` is proved in `NistP.Formulas.Levels.Count` and `3 n - 3` in `NistP.Field.Batch`; the other numbers
of multiplications in the comments of this directory are counted by reading.
-/
namespace NistP

section
variable {R : Type*} [Mul R]

/-- `p` is the product of the numbers before `h :: t`. Returns, for each number of `h :: t`, `p` times the
product of the others, then the product of `h :: t`, then `p` times that. One multiplication for the
last number, three for each other one. -/
def othersFrom (p h : R) : List R → List R × R × R
  | [] => ([p], h, p * h)
  | h' :: t =>
    let r := othersFrom (p * h) h' t
    (p * r.2.1 :: r.1, h * r.2.1, r.2.2)

/-- The products of all but one, and the product of all: `3 n - 5` multiplications for `n ≥ 2`. -/
def others [One R] : List R → List R × R
  | [] => ([], 1)
  | [h] => ([1], h)
  | h :: h' :: t =>
    let r := othersFrom h h' t
    (r.2.1 :: r.1, r.2.2)

end

variable {R : Type*} [CommRing R]

theorem othersFrom_spec (p h : R) (t : List R) :
    (othersFrom p h t).1 = (List.range (t.length + 1)).map (fun i => p * ((h :: t).eraseIdx i).prod) ∧
      (othersFrom p h t).2.1 = (h :: t).prod ∧ (othersFrom p h t).2.2 = p * (h :: t).prod := by
  induction t generalizing p h with
  | nil => simp [othersFrom]
  | cons h' t ih =>
    obtain ⟨e1, e2, e3⟩ := ih (p * h) h'
    refine ⟨?_, ?_, ?_⟩
    · simp only [othersFrom, e1, e2, List.length_cons]
      rw [List.range_succ_eq_map (n := t.length + 1)]
      simp [mul_assoc]
    · simp only [othersFrom, e2, List.prod_cons]
    · simp only [othersFrom, e3, List.prod_cons, mul_assoc]

/-- STATUS: For any list of numbers, `others` returns at place `i` the product of all numbers but the
`i`-th, and the product of all. -/
theorem others_spec (hs : List R) :
    (others hs).1 = (List.range hs.length).map (fun i => (hs.eraseIdx i).prod) ∧
      (others hs).2 = hs.prod := by
  match hs with
  | [] => simp [others]
  | [h] => simp [others]
  | h :: h' :: t =>
    obtain ⟨e1, e2, e3⟩ := othersFrom_spec h h' t
    refine ⟨?_, ?_⟩
    · simp only [others, e1, e2, List.length_cons]
      rw [List.range_succ_eq_map (n := t.length + 1)]
      simp
    · simp only [others, e3, List.prod_cons]

theorem othersFrom_mul (p h : R) (t : List R) :
    List.Forall₂ (fun l h' => l * h' = p * (h :: t).prod) (othersFrom p h t).1 (h :: t) := by
  induction t generalizing p h with
  | nil => simp [othersFrom]
  | cons h' t ih =>
    simp only [othersFrom, (othersFrom_spec (p * h) h' t).2.1]
    refine .cons (by simp only [List.prod_cons]; ring) ((ih (p * h) h').imp fun l x e => ?_)
    rw [e]; simp only [List.prod_cons]; ring

/-- The form in which levels use it: each cofactor times its own number is the product of all. -/
theorem others_mul (hs : List R) :
    List.Forall₂ (fun l h => l * h = (others hs).2) (others hs).1 hs := by
  rw [(others_spec hs).2]
  match hs with
  | [] => simp [others]
  | [h] => simp [others]
  | h :: h' :: t =>
    simp only [others, (othersFrom_spec h h' t).2.1]
    exact .cons (by simp only [List.prod_cons]; ring) (othersFrom_mul h h' t)

/-- STATUS: A variant of simultaneous inversion: if `i` is the inverse of the product of all numbers, then `i` times
the products of all but one are the inverses of the numbers. -/
theorem others_inv (hs : List R) (i : R) (hi : i * (others hs).2 = 1) :
    List.Forall₂ (fun v h => v * h = 1) ((others hs).1.map (i * ·)) hs := by
  rw [List.forall₂_map_left_iff]
  exact (others_mul hs).imp fun l h e => by rw [mul_assoc, e, hi]

example : others [(2 : ℤ), 3, 5, 7] = ([105, 70, 42, 30], 210) := by decide

end NistP
