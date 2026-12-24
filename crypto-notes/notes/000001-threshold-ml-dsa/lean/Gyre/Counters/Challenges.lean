import Gyre.Party.Bridge.Proof.Delivers
import Gyre.Party.Many.Proof.All
/-! # The count of challenges in the translators

A translator enters the nodes of a member's program under a count of 64, one unit per challenge in a row. The member on bytes
enters the same nodes by recursing on its program, with no count. The three kinds of message that lead to such an entry get the
member's reply from the translator, in each state in which the translator stands for the member. -/
namespace Gyre.Counters
open Gyre.Party

/-- With one record, the translator answers a test, the answers to objections and each message to a running member as the member does. -/
theorem bridge_follows [Bridge.Width] : Bridge.Tests ∧ Bridge.Answered ∧ Bridge.Runs :=
  open Bridge in ⟨Test.tests_of (enters facts), Test.answered_of (enters facts), runs facts (enters facts)⟩

/-- With many records, the translator answers the same messages as the member does. -/
theorem many_follows [Bridge.Width] : Many.Tests ∧ Many.Answered ∧ Many.Runs :=
  ⟨Many.Test.tests_of (Many.enters Many.facts), Many.Test.answered_of (Many.enters Many.facts),
    Many.runs Many.facts (Many.enters Many.facts)⟩
end Gyre.Counters
