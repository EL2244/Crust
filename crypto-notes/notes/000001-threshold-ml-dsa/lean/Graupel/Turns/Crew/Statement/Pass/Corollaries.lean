import Graupel.Statement.Release.Corollaries
import Graupel.Turns.Crew.Statement.Costs
import Graupel.Turns.Crew.Statement.Pass.Dealers
/-! # Graupel by turns, the count at a pass: the work that no claim counts

This file holds no definition and no claim. It gathers the imports that Graupel/Turns/Keys/Statement/FormZero reads. No claim puts standard problems in the
place of terms in the bound of Pass/Claim. FormZero has a bound for this form with standard problems, over other reductions, after a tampered dealer or an ideal
key
generation.

No claim counts the calls of the two reductions to the PRF in Pass/Claim, or any time or memory. The work that no claim counts is listed in Crew/Statement/Costs, with
one change. For each attempt of a last round, each of the three reductions to the PRF reads two ciphertexts under up to 128
shares and forms the products and hashes of the pads again. It keeps up to 2 ^ 67 entries at the caps, about 2 ^ 75 bytes
(computed), and a scan over them gives its verdict. Graupel's own reductions run around the wrapper, and
Graupel/Statement/Release/Costs counts their calls. On request the bound is read at the relay, which keeps the counts of
the adversary (Transfers in Crew/Statement/OnRequest). -/
noncomputable section
namespace Graupel.Turns.Crew.Pass
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party)

end Graupel.Turns.Crew.Pass
