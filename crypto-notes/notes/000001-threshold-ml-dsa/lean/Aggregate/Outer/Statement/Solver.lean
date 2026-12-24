import Aggregate.Outer.Statement.Interpolation
import Aggregate.Outer.Statement.Scheme
open Aggregate.Iop.Decoder

/-! # The interpolation routine of the extractor -/

namespace Aggregate.Outer
open Aggregate.Iop Aggregate.Iop.Mod.Scheme

/-- Koetter's algorithm, at the multiplicity and degrees listed for the agreement of the first level. -/
noncomputable def koetter : KeyLists.Solver := fun _ mu l =>
  (choices.find? (·.1 = l.A)).elim 0 fun c =>
    Koetter.koetter (fun x : Fin (rowsOf mu l) => Fields.cm x) (degOf mu l) c.2.1 c.2.2.1 c.2.2.2.1

/-- **This routine serves** at each of the twelve systems, so the bounds hold with it as the solver. -/
def KoetterServes : Prop := SolverOk koetter

end Aggregate.Outer
