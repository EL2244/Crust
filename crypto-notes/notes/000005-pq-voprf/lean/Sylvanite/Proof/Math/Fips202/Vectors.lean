import Sylvanite.Spec.Fips202.Lanes
/-! # A helper for checks of SHAKE256 by the kernel -/
namespace Sylvanite.Fips202

def hex (count n : Nat) : List (BitVec 8) :=
  (List.range count).map fun i => BitVec.ofNat 8 (n >>> (8 * (count - 1 - i)))

end Sylvanite.Fips202
