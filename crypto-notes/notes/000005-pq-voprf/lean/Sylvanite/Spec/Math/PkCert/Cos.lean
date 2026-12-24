import Sylvanite.Spec.Lemmas.Math.PkCert.Cos
/-!
# Kernel-computable enclosures of `2 cos (π u / 512)`
-/

namespace Sylvanite.Math.PkCert
open Real

/-- Fixed-point scale. -/
def sc : ℤ := 2 ^ 96

/-- `2 cos (π / 512)` at scale `sc`. -/
def c1 : ℤ := 158453342132989951649067180271

/-- Approximations of `2 cos (π u / 512)` and `2 cos (π (u+1) / 512)` for `u < 2^k`. -/
def cosPair : ℕ → ℕ → ℤ × ℤ
  | 0, _ => (2 * sc, c1)
  | k + 1, u =>
    match cosPair k (u / 2) with
    | (a, b) => if u % 2 = 0 then (a * a / sc - 2 * sc, a * b / sc - c1)
      else (a * b / sc - c1, b * b / sc - 2 * sc)

/-- Approximation of `2 cos (π u / 512)` at scale `sc`, within `7^10`. -/
def cosFix (u : ℕ) : ℤ := (cosPair 10 (u % 1024)).1

end Sylvanite.Math.PkCert
