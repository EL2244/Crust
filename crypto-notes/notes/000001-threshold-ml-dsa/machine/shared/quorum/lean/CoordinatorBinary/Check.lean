import MoulinBinary.OutEnd
import MoulinBinary.BatchCoordEnd
import MoulinBinary.OutSettle
/-! The end theorems, with their statements and axioms as they are printed. -/
set_option pp.deepTerms true
set_option pp.maxSteps 100000

/--
info: Threshold.Moulin.On.viaCoordinator :
  Threshold.Moulin.Out.CoordinatorOn (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry (Threshold.Processor.phaseCoord Threshold.JCode.phaseEntry)
    Threshold.JCode.phaseEntry Threshold.JCode.coordinator Threshold.JCode.claims Threshold.JCode.disputeCoord Threshold.Moulin.On.reductionF
    Threshold.Moulin.On.reductionD Threshold.Moulin.On.reductionJ
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.On.viaCoordinator
/-- info: 'Threshold.Moulin.On.viaCoordinator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.On.viaCoordinator

/--
info: Threshold.Moulin.On.settles :
  Threshold.Moulin.Out.SettlesOn (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry (Threshold.Processor.phaseCoord Threshold.JCode.phaseEntry)
    Threshold.JCode.phaseEntry Threshold.JCode.coordinator Threshold.JCode.disputeCoord Threshold.JCode.claims Threshold.Moulin.On.reductionE
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.On.settles
/-- info: 'Threshold.Moulin.On.settles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.On.settles

/--
info: Threshold.Moulin.On.viaBatchCoord :
  Threshold.Moulin.Out.BatchCoordOn (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry (Threshold.Processor.batchCoords Threshold.JCode.batchEntry)
    Threshold.JCode.batchEntry Threshold.JCode.batchCoord Threshold.Moulin.On.reductionT
    (Threshold.Moulin.On.reductionB (Threshold.Moulin.Out.noRaw, Threshold.Moulin.Out.noDocket)) (Threshold.Moulin.On.reductionB [])
    (Threshold.Moulin.On.reductionB { d := 0, raw := Threshold.Moulin.Out.noRaw, hs := [] })
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.On.viaBatchCoord
/-- info: 'Threshold.Moulin.On.viaBatchCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.On.viaBatchCoord

/--
info: Threshold.Moulin.On.carried (i : Bool) :
  Threshold.Processor.HoldsAll (Threshold.Processor.moulin Threshold.JCode.entry i) Threshold.JCode.entry (fun x => x = Threshold.Moulin.Entry.make)
    (Threshold.Moulin.On.shows Threshold.JCode.entry i)
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.On.carried
/-- info: 'Threshold.Moulin.On.carried' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.On.carried

/--
info: Threshold.Moulin.On.asm_carried (i : Bool) :
  Threshold.Processor.HoldsAll (Threshold.Processor.moulin (fun x => Threshold.JCode.j_asm) i) (fun x => Threshold.JCode.j_asm) (fun x => True)
    (Threshold.Moulin.On.shows (fun x => Threshold.JCode.j_asm) i)
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.On.asm_carried
/-- info: 'Threshold.Moulin.On.asm_carried' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.On.asm_carried

/-- info: Threshold.Moulin.On.coordinator_carried (i : Bool) : Threshold.Processor.Carries (Threshold.Processor.phaseCoord Threshold.JCode.phaseEntry i) Threshold.JCode.phaseEntry -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.On.coordinator_carried
/-- info: 'Threshold.Moulin.On.coordinator_carried' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.On.coordinator_carried

/-- info: Threshold.Moulin.On.batchCoord_carried (i : Bool) : Threshold.Processor.Carries (Threshold.Processor.batchCoords Threshold.JCode.batchEntry i) Threshold.JCode.batchEntry -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.On.batchCoord_carried
/-- info: 'Threshold.Moulin.On.batchCoord_carried' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.On.batchCoord_carried
