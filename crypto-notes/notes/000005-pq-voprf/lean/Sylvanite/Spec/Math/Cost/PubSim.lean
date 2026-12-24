import Sylvanite.Spec.Math.Cost.PubTape
import Sylvanite.Spec.Lemmas.Math.Oracle.Bridge
/-! `asm`: the proof and the log entries that `assemble` gives on a tape for the view `vw`. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite
open Privacy Sylvanite.Comp Suite

namespace Nizk.Iop
variable {St Wit Coins Msg Part Leaf X D : Type} [DecidableEq (Q St Msg Leaf D)]
  [Fintype X] [Nonempty X] [Fintype D] [Nonempty D] [Inhabited D] [Inhabited X] [Inhabited Msg]
  [Inhabited Leaf] (P : Iop St Wit Coins Msg Part Leaf X)
  (vw : List X → List ℕ → List Msg × List Leaf) (st : St)

/-- The proof and the entries for the view `vw`. -/
noncomputable def asm (h₀ : D) (t : P.Tape D) : Option (Proof Msg Part D) × TLog St Msg Leaf D X :=
  P.assemble st h₀ t (vw (P.tapeXs t) (P.tapePos t))

end Nizk.Iop
end Sylvanite
