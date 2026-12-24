import Refine.SeedEngine.Proof.Dots.Uses
import Refine.SeedEngine.Proof.CheckBits.Turn
/-! # Sides of bits as the code reads them -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof.Dots
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Finset hiding fold

/-- Plane c of lane n mod outer of the entry (i, n / outer) of a side. Lanes that fill the last word count as entries. -/
def sideBit (l : List U64) (s : check.dots.Side) (i n c : ℕ) : Bool :=
  (entryOf s.view (64 * (l.length / s.m.val) / s.outer.val) i (n / s.outer.val)).elim false fun e =>
    bit l (64 * (c * (l.length / s.m.val)) + (e * s.outer.val + n % s.outer.val))
/-- The point there. -/
def sidePt (l : List U64) (s : check.dots.Side) (i n : ℕ) : K := ∑ c ∈ range s.m.val, bitK (sideBit l s i n c) * zeta s.m.val ^ c
/-- A side that the code can read on count places. -/
structure Reads (l : List U64) (s : check.dots.Side) (count : ℕ) : Prop where
  degree : Degree s.m.val
  planes : s.m.val ∣ l.length ∧ l.length < 2 ^ 48
  view : ViewOk s.view
  outer : Size s.outer
  count : count ≤ 2 ^ 20 * s.outer.val

end Refine.SeedEngine.Batch.Check.Proof.Dots
