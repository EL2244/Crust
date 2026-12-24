import Graupel.Trace.Statement.Last
/-! # The last stage of a block as lists: controls

A list with one changed key no longer gives the strands or the heads. -/
namespace Graupel.Trace.Last
open Graupel.Proof.Noise.Name

/-- Line 49 of the list of strands switches by rs 3. With rs 4 in its place the claim fails. -/
def OtherSplit : Prop := splitLines = splitLines.set 49 (.turn 34 (rs 3)) ∧ ¬ Splits (splitLines.set 49 (.turn 34 (rs 4)))
/-- Line 68 of the list of heads switches by rs 3. With rs 4 in its place the claim fails. -/
def OtherHeads : Prop := headLines = headLines.set 68 (.turn 67 (rs 3)) ∧ ¬ Joins (headLines.set 68 (.turn 67 (rs 4)))

def Witnesses : Prop := OtherSplit ∧ OtherHeads
end Graupel.Trace.Last
