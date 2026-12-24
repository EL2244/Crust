import Standards.Fips203
import Standards.Fips204
/-! The parameter sets of this program, and the customization string S of cSHAKE256. -/
namespace Threshold
abbrev dsa := Standards.Fips204.ML_DSA_65
instance : Standards.Fips204.ParameterSet := dsa
abbrev kem := Standards.Fips203.ML_KEM_768
def Keccak.custom : List Nat := "pair ML-DSA-65 v1".toList.map Char.toNat
end Threshold
