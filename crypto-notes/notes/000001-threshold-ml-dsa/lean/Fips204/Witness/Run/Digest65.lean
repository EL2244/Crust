import Fips204.Witness.Check
/-! # A run of the twins in the kernel -/
namespace Fips204.Witness
open Twin
set_option maxRecDepth 100000

/-- A string of Algorithm 4 that the key of sign65 signs at the first attempt, with rnd = 0. -/
def digested : Bytes := integerToBytes 1 1 ++ integerToBytes 0 1 ++ [] ++ hashOid 1 ++ 10 :: .replicate 31 0
theorem digest65_check : (now zetasN fun Z => keyT ml65 Z sign65.seed fun A _ sk => Nat.beq (len sk) ml65.skLen &&
    hash (part sk 64 64 ++ digested) 64 fun mu => signT ml65 Z A sk mu (.replicate 32 0) fun _ => true) = true := by decide +kernel

end Fips204.Witness
