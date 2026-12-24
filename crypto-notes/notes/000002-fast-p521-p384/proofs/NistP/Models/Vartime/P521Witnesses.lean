import NistP.Models.Vartime.P521AdxTables
import NistP.Models.Vartime.P521Ifma128
import NistP.Models.Vartime.P521Avx512fHalfNet

/-!
# P-521, variable time: the models do not always give up

The theorems about these models allow `Z = 0`.  Here the models for 64-bit words, two IFMA lanes and eight lanes of doubles are run on one input each, by native
evaluation: they give `Z ≠ 0` and the point that affine arithmetic gives.  The lists of steps are short, and the table for the last is
computed here.  The other examples are in `P521Ifma256Net`, `P521Ifma512Net`, `P521Ifma512HalfNet` and `P521Avx2/VtRuns`.
-/
namespace NistP.Models.Vartime.Witnesses
open NistP.Vartime

/-- The affine coordinates of `k G`. -/
def multiple (k : ℤ) : P521.F × P521.F :=
  let e := (params521.mul (k % params521.n).toNat params521.g).getD (0, 0)
  (e.1, e.2)

/-- `Z ≠ 0`, and `X, Y, Z` are Jacobian coordinates of `multiple k`. -/
def gives (k : ℤ) (X Y Z : P521.F) : Bool :=
  Z != 0 && X == (multiple k).1 * Z ^ 2 && Y == (multiple k).2 * Z ^ 3

def a : ℤ := 3 ^ 300
def b : ℤ := 5 ^ 200

/-- `5 A - 2 ^ 9 G + 3 · 2 ^ 9 A + 7 · 2 ^ 40 · 2 ^ 260 G` with `A = a G`, and the same with a second point for the third term. -/
def steps (t : ℕ) : List PosStep := [⟨0, 0, 2, false⟩, ⟨9, 2, 0, true⟩, ⟨9, t, 1, false⟩, ⟨40, 3, 3, false⟩]

def sum (c : ℤ) : ℤ := 5 * a - 2 ^ 9 + 3 * 2 ^ 9 * c + 7 * 2 ^ 300

theorem adx_one : (let r := P521Adx.sumOne (multiple a) (steps 0); gives (sum a) r.1 r.2.1 r.2.2) = true := by
  native_decide

theorem adx_two : ([false, true].all fun paired =>
    let r := P521Adx.sumTwo paired (multiple a) (multiple b) (steps 1); gives (sum b) r.1 r.2.1 r.2.2) = true := by
  native_decide

open NistP.Models.Vartime.P521Ifma128 in
theorem ifma128 : (let r := coreSum (·⁻¹) (multiple a) (multiple b) (pair 0) (pair 1) 18⁻¹ true (steps 1)
    gives (sum b) r.1 r.2.1 r.2.2) = true := by
  native_decide

open NistP.Models.Vartime.P521Avx512f in
theorem avx512f_half : (let n : ℕ → ℕ := fun i => 7 ^ (90 + i)
    let r := Model.coreHalf multiple [n 0, n 1, n 2, n 3, (multiple a).1, (multiple a).2, (multiple b).1, (multiple b).2]
    gives (signed (n 0) * a + signed (n 1) * b + signed (n 2) + 2 ^ 265 * signed (n 3)) (r.getD 0 0) (r.getD 1 0)
      (r.getD 2 0)) = true := by
  native_decide

end NistP.Models.Vartime.Witnesses
