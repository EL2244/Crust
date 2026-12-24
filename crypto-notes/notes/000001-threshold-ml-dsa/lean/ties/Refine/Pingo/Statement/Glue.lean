import Refine.Pingo.Statement.Store
import Refine.Pingo.Statement.Steering
/-! # A group that is read can steer and combine -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
/-- The group of a record meets the premises of Steers, OwnRest and Combines, at the matrix of its seed and its t. ExpandA of
FIPS 204 gives this matrix, as the clause of Combines on Verify asks, just where it ends on the seed within 336 candidates for each entry. -/
def Glues : Prop := ∀ g ρ x, IsRecord g ρ x → Verifies g (matrix x.rho) (flat g.fraction.val) ∧
  steer.Table.new g.public g.d.row.dev2 = .ok g.steering ∧
  (∀ r, IsPublicKey g.public ((r, Fips204.toMat (matrix x.rho)), fun i => ((x.t[i.val]! : ℕ) : Fq))) ∧
  let expand := Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used
  (matrix x.rho ∈ expand (Fips204.pkDecode Fips204.ml65 (bytes g.public.pk.val)).1 ↔ (expand x.rho).isSome)

end Refine.Pingo
