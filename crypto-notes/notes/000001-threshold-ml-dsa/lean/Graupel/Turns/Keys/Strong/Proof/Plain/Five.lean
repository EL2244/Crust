import Graupel.Proof.IdealKeygen.Ranged
import Graupel.Proof.IdealKeygen.Waits
import Graupel.Turns.Keys.Strong.Proof.Plain.Plan
open Graupel.Proof
/-! # After key generation, the strong forms of Graupel: the bounds on phases, and the noisy sums as requests -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Plain
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Tamper (Change)
theorem ranged : Ranged := fun E T N o C ε pos right => by
  cases o
  swap; · exact IdealKeygen.ranged E T N C ε pos right
  refine le_trans (MeasureTheory.OuterMeasure.mono _ ?_) (Tamper.ranged E T N C ε pos right)
  rintro κ ⟨c, κ', m, h⟩
  obtain ⟨k, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  cases (PMF.mem_support_pure_iff ..).1 m'
  exact h
theorem hop5 : Hop5 := fun E _ T N o C fits _ pos rare B => IdealKeygen.five_le (C := caps) (rosters E T N C) 0 Change.passes
  Change.low (WithTokens.low o) Release.Marks.given fits le_rfl pos rare B
end Graupel.Turns.Keys.Strong.Plain
