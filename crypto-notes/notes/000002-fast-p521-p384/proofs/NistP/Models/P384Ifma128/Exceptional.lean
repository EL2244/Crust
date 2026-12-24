import NistP.Models.P384Ifma128.Digits
import NistP.Spec.ExecThm
import NistP.Spec.P384

/-!
# P-384, IFMA on 128-bit registers: the stored points of the exceptional scalars
-/
namespace NistP.Models.P384Ifma128

def exceptionalPoints : List (ℕ × ℕ) :=
  [(0x93b93f834892c38b1ded09d59f286658f41bc1e88b47a0cda0751deb6b4bf3668771e5e38f389765c25b4eb75a083837,
    0x6daa4f34fe6ebd77c37afc22b3f5edd5a0054da686e832724c44dbb4d2780f4d04806eceb3de17068f7de073061354fb),
   (0x93b93f834892c38b1ded09d59f286658f41bc1e88b47a0cda0751deb6b4bf3668771e5e38f389765c25b4eb75a083837,
    0x9255b0cb019142883c8503dd4c0a122a5ffab2597917cd8db3bb244b2d87f0b1fb7f91304c21e8f970821f8df9ecab04)]

/-- STATUS: P-384, IFMA on 128-bit registers: `exceptionalPoints` are the multiples of `G` by the scalars of `exceptional`. -/
theorem exceptional_points : ∀ i < 2, IsAff (exceptional.getD i 0 • P384.G)
    ((exceptionalPoints.getD i (0, 0)).1 : P384.F) ((exceptionalPoints.getD i (0, 0)).2 : P384.F) := fun i hi =>
  Curve.isMul_sound (A := (P384.gx, P384.gy)) P384.G_isAff
    ((by decide +kernel : ∀ i < 2, P384.isMul (exceptional.getD i 0) (P384.gx, P384.gy)
      (exceptionalPoints.getD i (0, 0)) = true) i hi)

def exceptionalLargePoints : List (ℕ × ℕ) :=
  [(0xbae25dfd07dceb0d5822205d8be7bc30b1c1209f3377e63bd1bd96d64cf6688a8faf624834af16e437dba021bf62ee80,
    0xc0fc15220d6564b4cb89632fd66e4b855c33b5b39c0140e964e6af4f9b01b958dc3c9ccb05ced69918d5e1b78a75e7bb),
   (0xbae25dfd07dceb0d5822205d8be7bc30b1c1209f3377e63bd1bd96d64cf6688a8faf624834af16e437dba021bf62ee80,
    0x3f03eaddf29a9b4b34769cd02991b47aa3cc4a4c63febf169b1950b064fe46a623c36333fa312966e72a1e49758a1844)]

/-- STATUS: P-384, IFMA on 128-bit registers: `exceptionalLargePoints` are the multiples of `G` by the scalars of
`exceptionalLarge`. -/
theorem exceptionalLarge_points : ∀ i < 2, IsAff (exceptionalLarge.getD i 0 • P384.G)
    ((exceptionalLargePoints.getD i (0, 0)).1 : P384.F) ((exceptionalLargePoints.getD i (0, 0)).2 : P384.F) := fun i hi =>
  Curve.isMul_sound (A := (P384.gx, P384.gy)) P384.G_isAff
    ((by decide +kernel : ∀ i < 2, P384.isMul (exceptionalLarge.getD i 0) (P384.gx, P384.gy)
      (exceptionalLargePoints.getD i (0, 0)) = true) i hi)

end NistP.Models.P384Ifma128
