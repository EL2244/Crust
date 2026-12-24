import Refine.RimeEarned.Statement.Calls
import Refine.RimeEarned.Statement.Shown
/-! # Open tests the sum shown

The claim holds on any values in memory, with no relation to a load. Neither Commit nor a step after Open runs this test. -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Result Rust rime_earned
/-- Take a key whose own test passes, in a group whose test fails. On a state that the crate's test (C0) passes, Open returns for the account of the state, ends it with a fault and leaves the process as it was. -/
def ShownAtOpen : Prop := ∀ [rime_earned.Ext] (y : process.Process) x (u : session.Committed) f set b, x.sound = ok true → x.g.sound = ok false →
  u.name.fits y wire.OPEN b = ok (.Ok x) → u.open y u.name.account f set b = ok (.Err (.Ended .Fault), y)
/-- What the test reads, and that Open runs it. -/
def Shown : Prop := ShownReads ∧ ShownAtOpen
end Refine.RimeEarned
