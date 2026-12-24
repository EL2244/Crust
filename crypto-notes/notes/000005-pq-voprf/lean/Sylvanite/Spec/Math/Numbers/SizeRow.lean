import Sylvanite.Spec.Lemmas.Math.Nizk.WireLink
/-! A column of SPEC 2.2's table of sizes, in bytes. -/
open Finset
namespace Sylvanite.Consts
open Nizk Merkle Params

/-- A column of the table, in bytes. -/
structure SizeRow where
  (body piMean piMax ct proofMean proofMax requestMean requestMax response pkMax : ℕ)

end Sylvanite.Consts
