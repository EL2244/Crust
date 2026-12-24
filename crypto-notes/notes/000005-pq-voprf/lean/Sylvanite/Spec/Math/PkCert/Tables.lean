import Sylvanite.Spec.Lemmas.Math.PkCert.CosMore
import Sylvanite.Spec.Lemmas.Eqns.Math.PkCert.Embed
import Sylvanite.Spec.Lemmas.Eqns.Math.PkCert.Cos
/-!
# Checkers for the cosine table and for upper bounds on `|t(w)|²`
-/

namespace Sylvanite.Math.PkCert
open Sylvanite.Neg Finset
open scoped Real

/-- `T(u)` of SPEC.md 4.5, from the quarter-period table `cosT`. -/
def specT (cosT : List ℤ) (N u : ℕ) : ℤ :=
  let v := 512 / N * u % 1024
  let v := if 512 < v then 1024 - v else v
  if v ≤ 256 then cosT.getD v 0 else -cosT.getD (512 - v) 0

def cosOk (N κ : ℕ) (T : ℕ → ℤ) : Bool :=
  (List.range (2 * N)).all fun u =>
    2 * (|sc * T u - 2 ^ κ * cosFix (512 / N * u)| + 2 ^ κ * 7 ^ 10) ≤ sc

theorem c2_mul {N : ℕ} (hN : N ∣ 512) (u : ℕ) : c2 (512 / N * u) = 2 * Real.cos (π * u / N) := by
  have h0 : (N : ℝ) ≠ 0 := by rintro h; have : N = 0 := by exact_mod_cast h
                              simp [this] at hN
  rw [c2, Nat.cast_mul, Nat.cast_div hN h0]; congr 2; push_cast; field_simp

/-- `∑ l_i f (j + i)`, skipping zero coefficients. -/
def dot (f : ℕ → ℤ) : ℕ → List ℤ → ℤ
  | _, [] => 0
  | j, c :: l => (if c = 0 then 0 else c * f j) + dot f (j + 1) l

def l1 : List ℤ → ℤ
  | [] => 0
  | c :: l => |c| + l1 l

/-- `tt k` bounds `2^20 |t(w_k)|²` for the ring element with coefficient list `tl`. -/
def ttOk (tl : List ℤ) (tt : ℕ → ℤ) : Bool :=
  let d := tl.length
  let err := l1 tl * 7 ^ 10
  (List.range d).all fun k =>
    2 ^ 20 * ((|dot (fun j => cosFix (512 / d * (j * (2 * k + 1)))) 0 tl| + err) ^ 2 +
      (|dot (fun j => cosFix (512 / d * (j * (2 * k + 1)) + 768)) 0 tl| + err) ^ 2)
      ≤ 4 * sc ^ 2 * tt k

theorem c2_sin (u : ℕ) : c2 (u + 768) = 2 * Real.sin (π * u / 512) := by
  rw [c2, show π * ((u + 768 : ℕ) : ℝ) / 512 = (π * u / 512 - π / 2) + 2 * π by push_cast; ring,
    Real.cos_add_two_pi, Real.cos_sub_pi_div_two]

theorem root_mod {d : ℕ} [NeZero d] (k : ℕ) : root d (k % d) = root d k := by
  have h0 : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have e : (k : ℂ) = (k % d : ℕ) + d * (k / d : ℕ) := by exact_mod_cast (Nat.mod_add_div k d).symm
  rw [root, root, ← mul_one (Complex.exp _), ← Complex.exp_nat_mul_two_pi_mul_I (k / d),
    ← Complex.exp_add]
  congr 1
  generalize k % d = r at e
  generalize k / d = u at e
  push_cast; rw [e]; field_simp; ring

theorem root_pow_s {N s d : ℕ} [NeZero N] (h : N = s * d) (k : ℕ) : root N k ^ s = root d k := by
  have := NeZero.ne N
  have hs : (s : ℝ) ≠ 0 := by rintro e; apply this; rw [h, (by exact_mod_cast e : s = 0), zero_mul]
  rw [root_pow_eq, root, h]; congr 3; push_cast; rw [mul_left_comm, mul_div_mul_left _ _ hs]

end Sylvanite.Math.PkCert
