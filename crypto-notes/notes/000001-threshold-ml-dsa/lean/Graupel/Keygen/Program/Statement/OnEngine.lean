import Graupel.Keygen.Program.Statement.Program
import MoulinUnaided.Statement.Engine
/-! # Graupel's key generation as a layout of the engine

The program and its places in the form that the engine's theorem reads. Rounds 4 to 17 open the lines of each round and test
the values that come back. A task of the engine's model may also deal Shamir shares of 5,901 cells and announce sums of them.
Graupel's key generation deals nothing at this stage. For a task that deals, the layout names cells that nothing else reads. -/
noncomputable section
namespace Graupel.Keygen.Program
open Classical Finset Layout
open Moulin (Fp)
open Moulin.Engine (Setup Task Form Rounds Results)
variable {G : Setup}

/-- A value of the program as a formula of the engine. -/
def form (f : Val) : Form :=
  (fun | .inl x => if x.1.val < 95 then f (Pi.single (16384 * x.1.val + x.2.val) 1) else 0
       | .inr x => if x.1.val < 108 then f (Pi.single (16384 * (95 + x.1.val) + x.2.val) 1) else 0,
   f (Pi.single one 1))
/-- The outputs in a list, and back. -/
def listed {S : Type} (f : Out → S) : List S := List.ofFn (f ∘ (Fintype.equivFin Out).symm)
def unlisted (l : List Fp) (o : Out) : Fp := l.getD (Fintype.equivFin Out o) 0
/-- The rounds from n on, where y lists the values that have come. -/
def steps : (f n : ℕ) → (say : Bool) → List Fp → Rounds G (Option Results)
  | 0, _, _, y => .done (some ⟨[], listed (form ∘ kept (y.getD · 0))⟩)
  | f + 1, n, say, y => let v := forms (y.getD · 0) (rounds n)
    .step false say (v.map form) fun h => let z := y ++ h.v.take v.length
      if Passes (z.getD · 0) n then steps f (n + 1) false z else .done none
/-- The cell at a place below 16,384 times 176. -/
def spot (a : ℕ) : Moulin.Engine.Spot := (.ofNat 176 (a / 16384), .ofNat 16384 a)
def layout (t : Task G) : Moulin.Engine.Layout G where
  cts := 95
  pairs := pairs.map fun p => (.ofNat 176 p.1, .ofNat 176 p.2)
  base p := spot (free (347409 + p.elim (·.val) (5895 + ·.val)))
  shown p c := 16384 * (95 + p.val) + c.val ∈ shown
  run cells _ := let y := shown.map fun a => cells (.ofNat 192 (a / 16384 - 95)) (.ofNat 16384 a)
    if Squares (y.getD · 0) then steps 14 4 t.to.isSome y else .done none

/-- **The layout meets all that the engine's theorem asks of a layout**, on each task. -/
def Fits : Prop := ∀ (G : Setup) (t : Task G), (layout t).Fits t
end Graupel.Keygen.Program
