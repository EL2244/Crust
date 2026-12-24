import MoulinHelped.Fallback.Firm.Coordinator
import MoulinHelped.Fallback.SixRounds
import MoulinHelped.Fallback.Verdicts
import MoulinHelped.Fallback.Witness.Statement
/-! # The fallback under a firm limit: the claims

The coordinator of Firm/Coordinator runs beside the cheaters in the game over ideal channels, with random oracles and static corruption.
Whatever the cheaters do, the four-round attempts of its log stay within the limit from one signature to the next. From the limit on each
phase has six rounds, and it ends with a finding or has true verdicts. Findings are sound and the failed sets are bounded as in
Fallback/Statement, where a helper that does not answer in six rounds counts as late from then on. These four claims with an error term are
those of the rule by reach beside cheaters that declare no helper out of reach at a request. Under the rule by reach a run passes the limit 0.

Limits. No claim says that a phase signs, and no witness runs this coordinator. The bound on attempts reads the log alone: it repeats the
coordinator's own program, and phases that the cheaters open themselves are not in it. The bound on empty findings and the claims of
Fallback/Ledger, Spent, Apart and Calm and Counted of Fallback/Verdicts are not carried over. A signature on any message starts the count in
all anew, also one that an earlier phase gave, and the count on a message goes by its bytes, so a message whose bytes change at each retry can
be spoiled without end while such signatures come. The bound on failed sets covers no cheater and no absent helper where
N = max(T, 2f + 1). The other limits of Fallback/Statement stay, but for the one on reach. -/
open Common
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fallback.Firm
open Classical Finset Shared.Games Moulin.Proof Correct
variable {G : Setup}

/-- Below the limit a phase has four rounds and both counts stay within the limit. From the limit on it has six rounds. -/
def Within (limit : ℕ) (log : Log) : Prop := ∀ x l, x :: l <:+ log → let n := count (·.four) l x.msg
  (n < limit → x.four ∧ n + x.attempts ≤ limit) ∧ (limit ≤ n → ¬ x.four)
/-- This holds for the coordinator's log in each run. -/
def AttemptsBounded : Prop := ∀ (G : Setup) (B : Cheaters G) n L, (game fun y _ => pure (decide ¬ Within L y.2.log)).chance (beside B n L) = 0
/-- The chance that bad holds for a key that an honest party has reported. -/
def odds (B : Cheaters G) (n L : ℕ) (bad : RunSummary G → Prop) : ℝ :=
  (game fun y s => pure (decide (bad y.1 ∧ ∃ j, (j, y.1.1) ∈ s.reports))).chance (beside B n L)
/-- No honest party is blamed, no two honest parties form a pair, and each finding is sound. -/
def NoHonestBlamed : Prop := ∀ (G : Setup) (B : Cheaters G) n L, G.Ok → odds B n L (fun (key, p, l, missed) => (∃ i ∈ p.blamed, i ∉ G.corrupt) ∨
  (∃ e ∈ p.disputes, Disjoint e G.corrupt) ∨ ∃ y ∈ l, ¬ y.2.Sound key.committee G.corrupt (G.corrupt ∪ missed) y.1) ≤ Tight.blameError G
/-- With at most N - max(T, 2 f + 1) parties that are corrupt or ever miss a deadline or refuse, at most maxFailures sets fail with a
finding, and the rule still gives a set. -/
def FailedSetsBounded : Prop := ∀ (G : Setup) (B : Cheaters G) n L, G.Ok → odds B n L (fun (key, p, l, missed) =>
  let K := (G.corrupt ∪ missed) ∩ G.members key.committee; let e := #(G.members key.committee) - G.minBatch key.committee
  K.card ≤ e ∧ (maxFailures (G.f key.committee) e K.card < l.countP (·.2.Nonempty) ∨ ∃ z, (p.pick key.committee z).2 = none)) ≤ Tight.blameError G
/-- Under a reported key, each six-round phase that ended with no finding has true picks and true verdicts. -/
def VerdictsTrue : Prop := ∀ (G : Setup) (B : Cheaters G) n L, G.Ok → (watched fun y z => do
  let l ← y.2.ended.mapM fun v => each 32 fun τ => misjudged z (v.1 τ)
  pure (decide ((∃ f ∈ l, ∃ τ, f τ = true) ∧ ∃ j, (j, y.1.1) ∈ z.2.reports))).chance (beside B n L) ≤ G.maxRuns / 2 ^ 329
/-- Each attempt that such a phase accepted has the true response. -/
def SixRoundsTrue : Prop := ∀ (G : Setup) (B : Cheaters G) n L, G.Ok → (watched fun y z => do
  let l ← y.2.ended.mapM fun v => each 32 fun τ => untrue z (v.1 τ)
  pure (decide ((∃ f ∈ l, ∃ τ, f τ = true) ∧ ∃ j, (j, y.1.1) ∈ z.2.reports))).chance (beside B n L) ≤ Tight.blameError G
/-- The coordinator of Fallback/Coordinator has a run with no corrupt party that passes the limit 0, since a helper is out of reach. -/
def ReachPasses : Prop := ∃ (G : Setup) (B : Cheaters G) (n : ℕ) (g : Tables) (y : RunSummary G × Memory G) (z : GameState G),
  G.Ok ∧ G.corrupt = ∅ ∧ Witness.Walks B n 0 g y z ∧ ¬ Within 0 y.2.log ∧ ∃ x ∈ y.2.log, x.four ∧ ¬ x.linked ∧ x.helpers = 1
end MoulinHelped.Fallback.Firm
