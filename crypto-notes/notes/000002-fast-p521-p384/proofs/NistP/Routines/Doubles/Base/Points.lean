import NistP.Spec.CombCheck
import NistP.Scalar.CombData.P384Avx2Base
/-! # `[k]G` in doubles: the points of the table -/
namespace NistP.Routines.Doubles.Base
open NistP.Sched

/-- `-G / 2`. -/
def minusHalf : Nat × Nat := (params384.mulInt ((params384.n - 1) / 2 : Nat) (params384.gx, params384.gy)).getD (0, 0)

/-- The multiples of `-G / 2` that the eight tables name. -/
def points : List (List (Nat × Nat)) :=
  p384_avx2_base.tables.map fun t => (List.range (2 ^ t.low.length)).map fun i => (params384.mulInt (t.entry i) minusHalf).getD (0, 0)

end NistP.Routines.Doubles.Base
