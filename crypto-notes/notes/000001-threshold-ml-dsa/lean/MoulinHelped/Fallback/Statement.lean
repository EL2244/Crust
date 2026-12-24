import MoulinHelped.Fallback.Coordinator
import MoulinHelped.Model.Tight
/-! # The fallback from four rounds to six: the claims

The coordinator of Fallback/Coordinator runs beside the cheaters in the game over ideal channels, with random oracles and static
corruption, and picks the kind of each online phase by the rule of section 5 of specs/moulin-helped.md (Fallback/Rule). A false value in four rounds gives no
finding, so no claim on blame counts such phases. The rule bounds the attempts of those that start with all helpers reachable. The
three claims on blame are those of Model/Tight, which hold for any choice of kinds and each limit. After the commit point no
finding is empty by the coordinator's own steps. What six rounds add stands in Fallback/SixRounds and Fallback/Verdicts.
Fallback/Ledger ties the log to findings and to the verifier, Fallback/Spent to the game's count of attempts, Fallback/Apart keeps its records apart, Fallback/Calm reads
short phases among honest holders, Fallback/Firm has the coordinator with a firm limit, and Fallback/Witness holds runs.

Limits. The cheaters say at no cost that a helper is out of reach, phase by phase, and four rounds then go on past the limit with
no finding, so that the claims on six rounds have no phase to speak of. A signature on any message starts the count in all anew, so a message whose bytes change at each retry can be spoiled
without end while other messages sign. A signature counts if the stock verifier accepts it, also if an earlier phase gave it. A
cheater that spoils four-round attempts and follows six rounds is never found. No claim says that a phase signs. The bound on
failed sets covers no cheater where N = max(T, 2f + 1), and the bound on empty findings is void from 7.72 million batches. A
restart clears the log. No theorem ties the rule to the code, all limits of Model/Coordinator hold here, and nothing is claimed on
bytes. -/
open Common
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fallback
open Classical Finset Shared.Games Moulin.Proof Correct
variable {G : Setup}

/-- The rule holds in each run, whatever the cheaters do, and the memory keeps each six-round phase of the log that ended with no
finding. No premise on the setup is needed. -/
def AttemptsBounded : Prop := ∀ (G : Setup) (B : Cheaters G) n L, (game fun y _ => pure (decide ¬ (Bounded L y.2.log ∧ LinkedBounded L y.2.log ∧
  y.2.ended.map (·.2) = (sixEnded y.2.log).map (·.signatures)))).chance (beside B n L) = 0
/-- The chance that bad holds for a key that an honest party has reported. -/
def odds (B : Cheaters G) (n L : ℕ) (bad : RunSummary G → Prop) : ℝ :=
  (game fun y s => pure (decide (bad y.1 ∧ ∃ j, (j, y.1.1) ∈ s.reports))).chance (beside B n L)
/-- The three claims of Model/Tight hold for this coordinator. -/
def NoHonestBlamed : Prop := ∀ (G : Setup) (B : Cheaters G) n L, G.Ok → odds B n L (fun (key, p, l, missed) => (∃ i ∈ p.blamed, i ∉ G.corrupt) ∨
  (∃ e ∈ p.disputes, Disjoint e G.corrupt) ∨ ∃ y ∈ l, ¬ y.2.Sound key.committee G.corrupt (G.corrupt ∪ missed) y.1) ≤ Tight.blameError G
def FailureGivesFinding : Prop := ∀ (G : Setup) (B : Cheaters G) n L, G.Ok → odds B n L (fun y => ∃ x ∈ y.2.2.1, ¬ x.2.Nonempty) ≤ n / 2 ^ (22.88 : ℝ)
def FailedSetsBounded : Prop := ∀ (G : Setup) (B : Cheaters G) n L, G.Ok → odds B n L (fun (key, p, l, missed) =>
  let K := (G.corrupt ∪ missed) ∩ G.members key.committee; let e := #(G.members key.committee) - G.minBatch key.committee
  K.card ≤ e ∧ (maxFailures (G.f key.committee) e K.card < l.countP (·.2.Nonempty) ∨ ∃ z, (p.pick key.committee z).2 = none)) ≤ Tight.blameError G
end MoulinHelped.Fallback
