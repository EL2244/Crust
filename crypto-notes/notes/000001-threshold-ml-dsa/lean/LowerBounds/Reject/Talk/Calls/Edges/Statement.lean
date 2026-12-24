import LowerBounds.Reject.Talk.Calls.Statement
import Mathlib.Combinatorics.SimpleGraph.Finite
/-! # The pairs that a budget of attempts needs

The bounds with calls limit the sets of parties in which no call has two, and Turán's theorem turns this into a number
of pairs that calls must join. Two parties *meet* if one call has both among its parties in one passing run. Each such
pair is an edge of the graph of `Calls.NoEdge`, so the counts hold for that graph too. They count the pairs that meet in
some run, and neither the calls in an attempt nor their bits. Each pair may have a run of its own, and the one value of
the data may be rare, so a call among all parties on a rare public coin meets the counts. If the transcript picks the
pairs, all pairs may meet, and only the counts of `Attempts17` for one run remain.

The budget is a mean of 133.3 independent attempts, rounded up to 134, from 100 kB for each signer at 750
bytes an attempt. No byte enters the claim: that step is in `proofs/lower-bounds/reject-talk.md`, and the 750 is itself a sketched floor (section 7 of
`proofs/lower-bounds/reject.md`). The counts
are necessary, and no protocol is known that meets the budget with so few pairs.

The model and its limits are those of `LowerBounds.Reject.Talk.Calls`, and the counts rest on them. A call owns no key part
and no piece. Let eight calls of two parties each own one piece and the pair's only key part. The 17 parties then act as
nine (step 4 in section 1 of `proofs/lower-bounds/reject-talk-steps.md`), whose local cuts take about 92 attempts on random challenges (computed), within the budget. The
commitment is opened, and a hidden one shortens the shift so far that the bounds may force no pair. Each nonce meets
one challenge. The widths are the reference widths or narrower, and the margins are thin. At the best widths the counts
13, 7 and 8 fall to 10, 6 and 7. The bounds give less than 8 at an error of `2^-63`, and less than 13 at `2^-60` (all
computed). -/
noncomputable section
namespace LowerBounds.Reject.Talk
open scoped ENNReal

namespace Calls
variable {T R n J : ℕ} {D Ω Msg C Γ : Type} [MeasurableSpace D] [MeasurableSpace Ω] [MeasurableSpace Γ]
  (P : Calls T R n J D Ω Msg C Γ)

/-- The pairs that meet under the data `d`: one call has both among its parties in one passing run. -/
def meetAt (d : D) : SimpleGraph (Fin T) :=
  SimpleGraph.fromRel fun i j => ∃ x γ l k c, P.Passes d x γ l k ∧ P.Takes d l c i ∧ P.Takes d l c j

/-- The pairs that meet under some value of the data. -/
def meet : SimpleGraph (Fin T) := ⨆ d, P.meetAt d

end Calls

/-- **The pairs that a budget needs.** At 17 parties, in ML-DSA-65's setting with an opened commitment, at the reference
widths and an error of `2^-64` for each accepted response, let one attempt on fresh states, with one challenge, pass with
chance at least 1/134. On equal pieces, at least 13 pairs then meet under one value of the data. On any split, at least 7 pairs meet
under one value of the data, and at least 8 under all values together. -/
def Edges17 : Prop :=
  ∀ (D Ω Msg C Γ : Type) [MeasurableSpace D] [MeasurableSpace Ω] [MeasurableSpace Γ] [Countable Msg] [Countable C]
    (P : Calls 17 11 256 1 D Ω Msg C Γ), P.Ok → Mldsa65 P.toSetting → P.KeyFree (1 / 2 ^ 64) → 1 / 134 ≤ P.pass →
    ((∀ j r, P.share j r ≤ 1 / 17) → ∃ d, 13 ≤ (P.meetAt d).edgeSet.ncard) ∧
    (∃ d, 7 ≤ (P.meetAt d).edgeSet.ncard) ∧ 8 ≤ P.meet.edgeSet.ncard

end LowerBounds.Reject.Talk
