import Fips.Keccak
import Keccak.Lanes
/-! The oracle, computed on lanes. -/
open MlDsa
def Keccak.stream : Dom → Bytes → Nat → Nat
  | .shake128, M => sponge 168 0x1F M
  | .shake256, M => sponge 136 0x1F M
theorem MlDsa.keccakOracle_eq : keccakOracle = fun (d, M, j) i => Fin.ofNat 256 (Keccak.stream d M (64 * j + i)) := by
  funext ⟨d, M, j⟩ i
  refine Fin.ext ((Nat.mod_eq_of_lt (Fin.isLt _)).symm.trans (congrArg (· % 256) ?_))
  cases d
  · exact Keccak.shake256_eq ..
  · exact Keccak.shake128_eq ..
