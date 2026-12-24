import Caller.End
import Caller.BindsProof
import Caller.Controls
/-! The theorems on the tests of the calling program, with their axioms. -/
theorem Threshold.Caller.reached : Threshold.Caller.Reached Threshold.CCode.entry [.begin, .step] :=
  Threshold.Caller.Witness.reached Threshold.CCode.decides
theorem Threshold.Caller.lists : Threshold.Caller.Lists Threshold.CCode.entry := Threshold.Caller.lists_of Threshold.CCode.decides

/-- info: 'Threshold.CCode.decides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.CCode.decides
/-- info: 'Threshold.Caller.Naming.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Caller.Naming.unique
/-- info: 'Threshold.Caller.On.decides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Caller.On.decides
/-- info: 'Threshold.Caller.fronts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Caller.fronts
/-- info: 'Threshold.Caller.binds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Caller.binds
/-- info: 'Threshold.Caller.reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Caller.reached
/-- info: 'Threshold.Caller.lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Caller.lists
/-- info: 'Threshold.Caller.Control.refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Caller.Control.refused
/-- info: 'Threshold.Caller.Control.unapproved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Caller.Control.unapproved
