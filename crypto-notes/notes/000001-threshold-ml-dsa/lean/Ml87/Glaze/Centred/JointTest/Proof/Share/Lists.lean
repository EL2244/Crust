import Ml87.Glaze.Centred.JointTest.Proof.Share.Plan
-- A copy of `Glaze.Centred.JointTest.Proof.Share.Lists` at the constants of ML-DSA-87.
/-! # Polynomials as lists of integers -/
namespace JointTest.Share
open Polynomial

def padd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: padd p q
def pscale (c : ℤ) (p : List ℤ) : List ℤ := p.map (c * ·)
def pmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => padd (pscale a q) (0 :: pmul p q)
/-- `Λ (X^v p)`. -/
def lamFrom : ℕ → List ℤ → ℚ
  | _, [] => 0
  | v, a :: p => a * ((Nat.descFactorial 60 v : ℚ) / Nat.descFactorial 256 v) + lamFrom (v + 1) p
def lam (p : List ℤ) : ℚ := lamFrom 0 p
/-- All entries are zero. -/
def pzero (p : List ℤ) : Bool := p.all (· == 0)

@[simp] theorem poly_nil : poly [] = 0 := rfl
theorem poly_cons (a : ℤ) (p) : poly (a :: p) = C (a : ℝ) + X * poly p := rfl
theorem poly_one : poly [1] = 1 := by simp [poly_cons]
theorem poly_padd : ∀ p q, poly (padd p q) = poly p + poly q
  | [], q => (zero_add _).symm
  | _ :: _, [] => (add_zero _).symm
  | a :: p, b :: q => by rw [padd, poly_cons, poly_cons, poly_cons, poly_padd p q, Int.cast_add, C_add]; ring
theorem poly_pscale (c : ℤ) : ∀ p, poly (pscale c p) = C (c : ℝ) * poly p
  | [] => (mul_zero _).symm
  | a :: p => by
    have := poly_pscale c p
    rw [pscale] at this
    rw [pscale, List.map_cons, poly_cons, poly_cons, this, Int.cast_mul, C_mul]; ring
theorem poly_pscale' (c : ℤ) (p) : poly (pscale c p) = (c : ℝ) • poly p := by rw [poly_pscale, smul_eq_C_mul]
theorem poly_pmul : ∀ p q, poly (pmul p q) = poly p * poly q
  | [], _ => (zero_mul _).symm
  | a :: p, q => by rw [pmul, poly_padd, poly_pscale, poly_cons, poly_cons, poly_pmul p q, Int.cast_zero, C_0]; ring
theorem poly_of_pzero : ∀ {p}, pzero p = true → poly p = 0
  | [], _ => rfl
  | a :: p, h => by
    simp only [pzero, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [poly_cons, h.1, poly_of_pzero (p := p) h.2]; simp
/-- Two lists give the same polynomial if their difference is zero. -/
theorem poly_eq {p q} (h : pzero (padd p (pscale (-1) q)) = true) : poly p = poly q := by
  have := poly_of_pzero h
  rw [poly_padd, poly_pscale] at this
  simpa [add_neg_eq_zero] using this
theorem poly_foldr {α : Type} (f : α → List ℤ) (l : List α) :
    poly (l.foldr (fun x s => padd (f x) s) []) = (l.map fun x => poly (f x)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.foldr_cons, poly_padd, ih, List.map_cons, List.sum_cons]

theorem Λ_monomial (v : ℕ) (a : ℝ) : Λ (monomial v a) = a * hit v := by
  rw [Λ, lsum_apply, sum_monomial_index] <;> simp [mul_comm]
theorem Λ_from : ∀ (p : List ℤ) (v : ℕ), Λ (X ^ v * poly p) = lamFrom v p
  | [], _ => by simp [lamFrom]
  | a :: p, v => by
    rw [poly_cons, mul_add, ← mul_assoc, ← pow_succ, map_add, Λ_from p, mul_comm, C_mul_X_pow_eq_monomial, Λ_monomial, lamFrom, hit]
    push_cast; rfl
theorem Λ_poly (p : List ℤ) : Λ (poly p) = lam p := by simpa [lam] using Λ_from p 0

end JointTest.Share
