import MoulinMajority.Sealed.Identify.Checked
import MoulinMajority.Sealed.Identify.Witness.RunStatement
/-! # The conclusion of Identify/Checked can be met, and can fail

In the run of `Witness/SeatStatement` the batch of the logged phase stands and is checked, within the budget. A control on bare values shows that a false stored output is not checked. It tests the clause on outputs
alone, and not the degree test or the relations.

Limits. They are those of that file: three honest parties, a plain batch with no helper, constant hashes, and caps that do not meet the premise on room. No packed batch has a run,
and no run shows a false value. -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Common Common.Threshold Shared.Games Moulin Moulin.Proof
open MoulinMajority.Sessions (types startsBatch)

/-- Within the budget, the log holds a load and a phase whose batch stands and is checked, with an attempt that is not void. -/
def ChecksOut : Prop := ∃ (G : Setup) (D : Form G Unit) (dec : Reader G) (a : Answer G) (r : Request (types G Unit)) (o : (z : Oracle G) → Oracle.Ans G z),
  G.Ok ∧ G.n = 3 ∧ G.corrupt = ∅ ∧ Law.Calls startsBatch D.driver 0 ∧ Reads D dec ∧ Reported D ∧
  ∃ y ∈ (fixed o ((model D).play G.corrupt ((calm D a r).kept dec 2))).support, Budget y.2.log ∧ let q (i : Party G) := (y.2.state i).2
    ∃ t c p part m got, let e := Outcome.phase t c p part [0] m got
      y.1.1.2 = [.load t c p.key (some p), e] ∧ e.Checked q y.2.log.pub.1 ∧ toldAt q t c 0 ≠ none
/-- Checked values are no longer checked when 1 is added to a product, in a plain or packed batch. -/
def FalseOutput : Prop := ∀ (G : Setup) (d : Transcript G) h x τ, CheckedOn d h x → ¬ CheckedOn d h (Function.update x (.cross τ) (x (.cross τ) + 1))
end MoulinMajority.Sealed.Identify
