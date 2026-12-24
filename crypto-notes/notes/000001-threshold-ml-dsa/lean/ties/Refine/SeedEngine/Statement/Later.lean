import Refine.SeedEngine.Statement.CheckLater
import Refine.SeedEngine.Statement.CheckShort
import Refine.SeedEngine.Statement.Closes
import Refine.SeedEngine.Statement.DotTerms
import Refine.SeedEngine.Statement.Grown
import Refine.SeedEngine.Statement.HonestShort
import Refine.SeedEngine.Statement.RunCalls
import Refine.SeedEngine.Statement.SafeRun
import Refine.SeedEngine.Statement.Senders
import Refine.SeedEngine.Statement.ShortParts
/-! # Sections 10 and 11: single calls, the builder, and runs after the message

Terms and Checks speak of single calls on the words of the store, with lanes and lists under 2^32 (one to eight maps in dot::bits). Batches with residues modulo p, dots,
picks and parts are plain, so Statement/Batch.lean covers the calls of targets and of the coordinator on them. Not claimed: that a whole
honest batch on these or a whole honest run passes, that the plans of this builder draw each block once and their masks over all sets,
that each place of a run lies under a check, and programs that mix these calls with values modulo 2^n, P or the large prime. -/
namespace Refine.SeedEngine.Later
open Batch

/-- What a party computes by itself: dots, picks, terms modulo p and further parts, with pads, byte forms and blinded sums. -/
def Terms : Prop := Entries ∧ LaysOut ∧ DotsShort ∧ DotsBits ∧ PicksLanes ∧ WeighsShort ∧ Furthers ∧ TermsBits ∧ TermsShort ∧ TermsWhole ∧
  WeightShort ∧ ShiftsShort ∧ JoinsParts ∧ PutsShort ∧ BlindsShort
/-- Dots and residues modulo p in the check. -/
def Checks : Prop := Check.Joins ∧ Check.JoinsShorts ∧ Check.JoinsBits ∧ Check.WholeP ∧ Check.BigP
/-- The builder of batches and runs that are not firm, on six rings, and the rules of its plans. Its programs make neither the call on a covering nor the call in
parts, and they fold on one slot only. -/
def Builds : Prop := Full.FirstCalls ∧ Full.LaterCalls ∧ Full.RunCalls ∧ Full.Finishes ∧ Full.Least ∧ Full.Closes ∧ Full.Grown ∧
  Full.Ranged ∧ Full.Seats
/-- Plans that grow, the coordinator, and a party in a run. -/
def Runs : Prop := Extending ∧ Verdicts ∧ RelayGrows ∧ StartsRuns ∧ StaysSettled ∧ RunsRounds ∧ ServesCaller ∧ GivesShort ∧ SafeRuns ∧
  TakesInRange
/-- Single honest steps, on the specification. -/
def Passing : Prop := HonestShort ∧ Check.ChecksLater ∧ JudgingMet
/-- Some premises can be met: finish accepts a batch on two slots with a tie modulo p, a dot, parts and a pick, and grow a run with a
check and an early place and one with a check and a dot. A party reaches a state in a run with a check and a dot. There are also a run
that grows twice, for each ring a state of a party with one wire to give, and dots and groups on a store. The cases are small. None has
keep_in, and none plays a round. -/
def CanHold : Prop := (∃ c n, Full.Built c n ∧ (Full.finish c).isSome ∧ c.plan.terms.slots.val = 2 ∧ (∃ i, Full.Tests c.plan .P26 i) ∧
    (∃ s ∈ c.plan.steps.val, s.dot.isSome) ∧ (∃ s ∈ c.plan.steps.val, s.parts.val ≠ []) ∧ ∃ x ∈ c.plan.nodes.val, ∃ l p, x.op = .Pick l p) ∧
  (∃ c, Full.May c .grow ∧ (Full.grow c).1.isSome ∧ c.plan.checks.val ≠ [] ∧ ∃ s ∈ c.plan.steps.val, s.inner.isSome) ∧
  (∃ c, Full.May c .grow ∧ (Full.grow c).1.isSome ∧ c.plan.checks.val ≠ [] ∧ ∃ s ∈ c.plan.steps.val, s.dot.isSome) ∧
  (∀ aes, ∃ x, Online.Reached aes x ∧ x.stage = .Ready ∧ x.plan.checks.val ≠ [] ∧ ∃ s ∈ x.plan.steps.val, s.dot.isSome) ∧
  (∃ P c n, Full.Since P c n ∧ n + 1 < 2 ^ 31 ∧ (Full.grow c).1.isSome) ∧
  (∀ ring, ∃ r x, Drives r x ∧ x.MayGive 0 ring 1) ∧
  (∃ s L d x u, Check.Dotted 26 (HasShort s) L d x ∧ Check.Linear (HasShort s) (Check.ShowsShort s) L x u) ∧
  (∃ s L d x u, Check.Dotted 256 (HasBits 2 s) L d x ∧ Check.Linear (HasBits 2 s) (Check.ShowsBits 2 s) L x u) ∧
  ∃ s g x, Check.GroupsP s g x
/-- All six. -/
def Claim : Prop := Terms ∧ Checks ∧ Builds ∧ Runs ∧ Passing ∧ CanHold

end Refine.SeedEngine.Later
