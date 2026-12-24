import Aggregate.Alone.Proof.Bounds
/-! The theorems on the inner proof used alone. Each claim stands in `Aggregate.Alone.Statement`. -/
namespace Aggregate.Alone
open Aggregate.Iop.Oracle (Cell)
open Aggregate.Iop.Fidelity.Shown (System sorts)
theorem compile : Compile := Proof.compile
theorem decoded : Decoded := Proof.decoded
variable {β : Type} (ys : List (System β)) [Fintype (Cell sorts)] [Fintype sorts.Val] (b : Fips204.Bound) (U : ℕ)
theorem extracts : Extracts ys := Proof.extracts ys
theorem byExtraction : ByExtraction ys b U := Proof.byExtraction ys b U
theorem byDigest : ByDigest ys b U := Proof.byDigest ys b U
theorem onDemand : OnDemand ys b U := Proof.onDemand ys b U
variable [AddCommGroup sorts.Val] (W : Type) [Fintype W] (N : ℕ)
theorem byExtractionQuantum : ByExtractionQuantum ys b U W N := Proof.byExtractionQuantum ys b U W N
theorem byDigestQuantum : ByDigestQuantum ys b U W N := Proof.byDigestQuantum ys b U W N
end Aggregate.Alone
