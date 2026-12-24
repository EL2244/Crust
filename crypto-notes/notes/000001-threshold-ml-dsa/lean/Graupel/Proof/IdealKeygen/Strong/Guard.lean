import Graupel.Proof.IdealKeygen.Solvers
import Graupel.Proof.IdealKeygen.Strong.Plan
import Graupel.Proof.Tamper.Strong.Guard
open Common.Hop Graupel.Proof
/-! # Graupel after the ideal key generation: the calls of the layers that list released attempts -/
noncomputable section
namespace Graupel.IdealKeygen.Strong
open Common Common.Threshold
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Up (Counts)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
theorem counts_listing : Counts (listing F T N C) (onBelow (onBelow Wide.Call.isOra)) (onBelow (onBelow Wide.Op.isOra)) id 32 128 :=
  counts_relayed (Tamper.Strong.counts_listing F T N C) (by decide)
theorem counts_shares : Counts (shares F T N C) (onBelow (onBelow Wide.Op.isOra)) Commit.Call.isOra id 6 1 := by
  unfold shares
  refine counts_twice ?_
  exact Graupel.Release.Marks.counts_shares ..
end Graupel.IdealKeygen.Strong
