import Graupel.Masked.Judge.Proof.Share
/-! # What a judge of noise can see: the theorems -/
namespace Graupel.Masked.Judge

/-- The inverse of the tail. -/
theorem inverse : ClaimInverse := inverse_holds

/-- Theorem 1 of proofs/graupel-masked.md, first claim. -/
theorem looks : ClaimLooks := looks_holds

/-- The first claim with a quarter of the term for the nonce. -/
theorem sharp : ClaimSharp := sharp_holds

/-- Theorem 1, last claim. -/
theorem draw : ClaimDraw := draw_holds

/-- The case of a judge that never strikes an honest signer. -/
theorem never : ClaimNever := never_holds

/-- The table, rows 1 to 5. -/
theorem table : ClaimTable := table_holds

/-- Rows 1 to 3 of the table, on judges. -/
theorem least : ClaimLeast := rows.2

/-- The step on values, for the bound on misses. -/
theorem step : ClaimStep := step_holds

/-- The bound on misses. -/
theorem misses : ClaimShare := share_holds

/-- The bound on misses at six sizes. -/
theorem figures : ClaimRow := row_holds

end Graupel.Masked.Judge
