import Faest.Proof.Tables.OK128_11_7
import Faest.Proof.Tables.OK128_17_8
import Faest.Proof.Tables.OK192_16_12
import Faest.Proof.Tables.OK192_24_8
import Faest.Proof.Tables.OK256_22_6
import Faest.Proof.Tables.OK256_33_8
import Faest.Proof.Tables.OK192_16_8
import Faest.Proof.Tables.OK192_25_8
import Faest.Spec.Tables.All
namespace Faest
open TC

private theorem paramsOK' (s : ParamSet) : Ctx.ParamsOK s.params := by
  cases s <;> constructor <;> decide +kernel

/-- The tables regenerated from App. B satisfy the specification's requirements. -/
theorem regenTables_ok (s : ParamSet) (b : Bool) : (faest s s.regenTables b).TablesOK := by
  cases s
  · exact tablesOK_of_core (C := faest .f128s _ b) (paramsOK' _) t128_11_7 rfl P128_11_7 rfl _ small128_11_7 crt128_11_7 dseq128_11_7 mult128_11_7
  · exact tablesOK_of_core (C := faest .f128f _ b) (paramsOK' _) t128_17_8 rfl P128_17_8 rfl _ small128_17_8 crt128_17_8 dseq128_17_8 mult128_17_8
  · exact tablesOK_of_core (C := faest .f192s _ b) (paramsOK' _) t192_16_12 rfl P192_16_12 rfl _ small192_16_12 crt192_16_12 dseq192_16_12 mult192_16_12
  · exact tablesOK_of_core (C := faest .f192f _ b) (paramsOK' _) t192_24_8 rfl P192_24_8 rfl _ small192_24_8 crt192_24_8 dseq192_24_8 mult192_24_8
  · exact tablesOK_of_core (C := faest .f256s _ b) (paramsOK' _) t256_22_6 rfl P256_22_6 rfl _ small256_22_6 crt256_22_6 dseq256_22_6 mult256_22_6
  · exact tablesOK_of_core (C := faest .f256f _ b) (paramsOK' _) t256_33_8 rfl P256_33_8 rfl _ small256_33_8 crt256_33_8 dseq256_33_8 mult256_33_8
  · exact tablesOK_of_core (C := faest .em128s _ b) (paramsOK' _) t128_11_7 rfl P128_11_7 rfl _ small128_11_7 crt128_11_7 dseq128_11_7 mult128_11_7
  · exact tablesOK_of_core (C := faest .em128f _ b) (paramsOK' _) t128_17_8 rfl P128_17_8 rfl _ small128_17_8 crt128_17_8 dseq128_17_8 mult128_17_8
  · exact tablesOK_of_core (C := faest .em192s _ b) (paramsOK' _) t192_16_8 rfl P192_16_8 rfl _ small192_16_8 crt192_16_8 dseq192_16_8 mult192_16_8
  · exact tablesOK_of_core (C := faest .em192f _ b) (paramsOK' _) t192_25_8 rfl P192_25_8 rfl _ small192_25_8 crt192_25_8 dseq192_25_8 mult192_25_8
  · exact tablesOK_of_core (C := faest .em256s _ b) (paramsOK' _) t256_22_6 rfl P256_22_6 rfl _ small256_22_6 crt256_22_6 dseq256_22_6 mult256_22_6
  · exact tablesOK_of_core (C := faest .em256f _ b) (paramsOK' _) t256_33_8 rfl P256_33_8 rfl _ small256_33_8 crt256_33_8 dseq256_33_8 mult256_33_8

end Faest
