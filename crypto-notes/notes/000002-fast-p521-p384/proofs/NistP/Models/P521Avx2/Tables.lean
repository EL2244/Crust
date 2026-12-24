import NistP.Models.P521Avx2.BaseStages
import NistP.Cert.Tables.P521Avx2BaseLarge
import NistP.Cert.Tables.P521Avx2Base
/-! # P-521 on four AVX2 lanes: the stored tables of `[k]G` -/
namespace NistP.Models.P521Avx2

/-- The entries of the table as pairs of natural numbers. -/
def Small.tables : List (List (Nat × Nat)) :=
  Tables.p521_avx2_base.points.map (·.map fun e => (e.1.toNat, e.2.toNat))

/-- `G / 2`. -/
def halfG : Nat × Nat := (params521.mulInt ((params521.n + 1) / 2) (params521.gx, params521.gy)).getD (0, 0)

set_option maxRecDepth 100000 in
/-- STATUS: The 248 stored pairs are the multiples of `G / 2` that the comb names. -/
theorem tables_ok : params521.isTables small.tables small.D halfG Small.tables = true := by decide +kernel

/-- The entries of the large table as pairs of natural numbers. -/
def Large.tables : List (List (Nat × Nat)) :=
  Tables.p521_avx2_base_large.points.map (·.map fun e => (e.1.toNat, e.2.toNat))

/-- `G / 86`. -/
def baseLarge : Nat × Nat :=
  (params521.mulInt (invMod 86 params521.n) (params521.gx, params521.gy)).getD (0, 0)

set_option maxRecDepth 100000 in
/-- STATUS: The 1,280 pairs of the large table are the multiples of `G / 86` that the large comb names. -/
theorem tables_large_ok : params521.isTables large.tables large.D baseLarge Large.tables = true := by decide +kernel

end NistP.Models.P521Avx2
