import Gyre.Async.Statement.Sumcheck.Boxes

set_option linter.unusedSectionVars false

namespace Gyre.Async.Whole

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A]

theorem two_half (c : Ctx K A P) (hI : 2 ≤ c.I.N) : 2 * half c = 1 := by
  have h := congrArg (algebraMap K A) (c.I.inv_spec 2 (by omega) hI)
  rwa [map_mul, map_natCast, map_one, Nat.cast_ofNat] at h

end Gyre.Async.Whole
