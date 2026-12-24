import Quantum.Extract.Proof.InductionBinding
import Quantum.Extract.Proof.InductionGentle
import Quantum.Extract.Proof.InductionRounds
import Quantum.Extract.Proof.CellsEnter
import Quantum.Extract.Proof.CellsPass
import Quantum.Extract.Proof.CellsSlot
import Quantum.Extract.Proof.Exact
import Quantum.Extract.Proof.ExactServe
import Quantum.Extract.Proof.ExactFront
import Quantum.Extract.Proof.ExactMixed
import Quantum.Extract.Witness.Top
import Quantum.Extract.Witness.Front
import Quantum.Extract.Proof.Deep
import Quantum.Extract.Proof.FrontMore
import Quantum.Extract.Proof.DeferTop
import Quantum.Extract.Proof.Unread
import Quantum.Extract.Witness.Moves
import Quantum.Extract.Witness.Points
/-! # Online extraction: the claims hold -/
namespace Quantum.Extract
theorem main : Claim :=
  ⟨Induct.gentleStep pass stays exact, Induct.bindingStep enter stays sparse, stays, commutes, sparse⟩
theorem earlyExtraction : Early := Induct.early_of main.1 main.2.1
theorem packing : Fronts := fronts
theorem mixed : Mixed ∧ Transfers := ⟨mixed_of main.1 main.2.1, transfers⟩
theorem usual : Single ∧ FrontUsual := ⟨single, frontUsual⟩
theorem moves : Whole ∧ GentleAfter ∧ Defers ∧ Unread := ⟨whole, Defer.gentleAfter, Defer.defers, unread⟩
theorem points : Marked ∧ Avoids ∧ BindingAfter ∧ BindingDeep ∧ Joint := ⟨marked, avoids, bindingAfter, bindingDeep, joined_of main.1 main.2.1⟩
theorem simulator : Listed ∧ Local := ⟨listed_holds, «local»⟩
theorem more_witnesses : Wit.Climbs ∧ Wit.Slips := ⟨Wit.climbs, Wit.slips⟩
theorem witnesses : Wit.Lives ∧ Wit.NeedsBlind ∧ Wit.NeedsRare ∧ Wit.Serves := ⟨Wit.lives, Wit.needsBlind, Wit.needsRare, Wit.serves⟩
end Quantum.Extract
