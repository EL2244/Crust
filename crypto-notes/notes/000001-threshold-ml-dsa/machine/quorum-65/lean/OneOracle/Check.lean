import MoulinBinary.End
import OneOracle.End
import OneOracleAdaptive.End
import OneOracleAdaptive.EndM
import OneOracle.Law
import OneOracle.Same
import OneOracleAdaptive.Same
import OneOracle.Join
import OneOracleAdaptive.EndG
import OneOracleAdaptive.Priced
/-! The end theorems, with their statements and axioms as they are printed. -/
set_option pp.deepTerms true
set_option pp.maxSteps 100000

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

/-- info: Threshold.Moulin.OneOracle.secure (c : Bool) : Threshold.Moulin.OneOracle.Secure (Threshold.Moulin.OneOracle.way c) Threshold.JCode.entry Threshold.Moulin.reduction -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.secure
/-- info: 'Threshold.Moulin.OneOracle.secure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.secure

/-- info: Threshold.Moulin.OneOracle.secureT (c : Bool) : Threshold.Moulin.OneOracle.SecureT (Threshold.Moulin.OneOracle.way c) Threshold.JCode.entry Threshold.Moulin.reductionT -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.secureT
/-- info: 'Threshold.Moulin.OneOracle.secureT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.secureT

/-- info: Threshold.Moulin.OneOracle.hidden (c : Bool) : Threshold.Moulin.OneOracle.Hidden (Threshold.Moulin.OneOracle.way c) Threshold.JCode.entry Threshold.Moulin.reductionH -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.hidden
/-- info: 'Threshold.Moulin.OneOracle.hidden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.hidden

/-- info: Threshold.Moulin.OneOracle.secureQ : Threshold.Moulin.OneOracle.SecureQ Threshold.Moulin.OneOracle.wayQ Threshold.JCode.entry Threshold.Moulin.reductionQ -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.secureQ
/-- info: 'Threshold.Moulin.OneOracle.secureQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.secureQ

/-- info: Threshold.Moulin.OneOracle.secureTQ : Threshold.Moulin.OneOracle.SecureTQ Threshold.Moulin.OneOracle.wayQ Threshold.JCode.entry Threshold.Moulin.reductionTQ -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.secureTQ
/-- info: 'Threshold.Moulin.OneOracle.secureTQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.secureTQ

/--
info: Threshold.Moulin.OneOracle.secureOn (c : Bool) :
  Threshold.Moulin.OneOracle.SecureOn (Threshold.Moulin.OneOracle.way c) (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry
    (Threshold.Moulin.On.reduce (Threshold.Moulin.On.shows Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.fits)
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.secureOn
/-- info: 'Threshold.Moulin.OneOracle.secureOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.secureOn

/--
info: Threshold.Moulin.OneOracle.secureOnT (c : Bool) :
  Threshold.Moulin.OneOracle.SecureOnT (Threshold.Moulin.OneOracle.way c) (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry
    (Threshold.Moulin.On.reduceT (Threshold.Moulin.On.shows Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.fits)
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.secureOnT
/-- info: 'Threshold.Moulin.OneOracle.secureOnT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.secureOnT

/--
info: Threshold.Moulin.OneOracle.hiddenOn (c : Bool) :
  Threshold.Moulin.OneOracle.HiddenOn (Threshold.Moulin.OneOracle.way c) (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry
    (Threshold.Moulin.On.reduceH (Threshold.Moulin.On.shows Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.fits)
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.hiddenOn
/-- info: 'Threshold.Moulin.OneOracle.hiddenOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.hiddenOn

/--
info: Threshold.Moulin.OneOracle.secureOnQ :
  Threshold.Moulin.OneOracle.SecureOnQ Threshold.Moulin.OneOracle.wayQ (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry
    (Threshold.Moulin.On.reduceQ (Threshold.Moulin.On.shows Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.fits)
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.secureOnQ
/-- info: 'Threshold.Moulin.OneOracle.secureOnQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.secureOnQ

/--
info: Threshold.Moulin.OneOracle.secureOnTQ :
  Threshold.Moulin.OneOracle.SecureOnTQ Threshold.Moulin.OneOracle.wayQ (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry
    (Threshold.Moulin.On.reduceTQ (Threshold.Moulin.On.shows Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.fits)
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.secureOnTQ
/-- info: 'Threshold.Moulin.OneOracle.secureOnTQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.secureOnTQ

/--
info: Threshold.Moulin.OneOracle.secureA (c : Bool) :
  Threshold.Moulin.OneOracle.SecureA (Threshold.Moulin.OneOracle.way c) Threshold.JCode.entry Threshold.Moulin.Adaptive.reduction
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.secureA
/-- info: 'Threshold.Moulin.OneOracle.secureA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.secureA

/--
info: Threshold.Moulin.OneOracle.secureTA (c : Bool) :
  Threshold.Moulin.OneOracle.SecureTA (Threshold.Moulin.OneOracle.way c) Threshold.JCode.entry Threshold.Moulin.Adaptive.reductionT
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.secureTA
/-- info: 'Threshold.Moulin.OneOracle.secureTA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.secureTA

/--
info: Threshold.Moulin.OneOracle.secureS (c : Bool) :
  Threshold.Moulin.OneOracle.SecureS (Threshold.Moulin.OneOracle.way c) Threshold.JCode.entry Threshold.Moulin.Adaptive.reductionD
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.secureS
/-- info: 'Threshold.Moulin.OneOracle.secureS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.secureS

/--
info: Threshold.Moulin.OneOracle.secureTS (c : Bool) :
  Threshold.Moulin.OneOracle.SecureTS (Threshold.Moulin.OneOracle.way c) Threshold.JCode.entry Threshold.Moulin.Adaptive.reductionTD
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.secureTS
/-- info: 'Threshold.Moulin.OneOracle.secureTS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.secureTS

/--
info: Threshold.Moulin.OneOracle.hiddenA (c : Bool) :
  Threshold.Moulin.OneOracle.HiddenA (Threshold.Moulin.OneOracle.way c) Threshold.JCode.entry Threshold.Moulin.Adaptive.reductionH
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.hiddenA
/-- info: 'Threshold.Moulin.OneOracle.hiddenA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.hiddenA

/--
info: Threshold.Moulin.OneOracle.boundA (c : Bool) :
  Threshold.Moulin.OneOracle.BoundA (Threshold.Moulin.OneOracle.way c) Threshold.JCode.entry Threshold.Moulin.Adaptive.reductionB
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.boundA
/-- info: 'Threshold.Moulin.OneOracle.boundA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.boundA

/--
info: Threshold.Moulin.OneOracle.strongA (c : Bool) :
  Threshold.Moulin.OneOracle.StrongA (Threshold.Moulin.OneOracle.way c) Threshold.JCode.entry Threshold.Moulin.OneOracle.reductionM
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.strongA
/-- info: 'Threshold.Moulin.OneOracle.strongA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.strongA

/--
info: Threshold.Moulin.OneOracle.strongTA (c : Bool) :
  Threshold.Moulin.OneOracle.StrongTA (Threshold.Moulin.OneOracle.way c) Threshold.JCode.entry Threshold.Moulin.OneOracle.reductionMT
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.strongTA
/-- info: 'Threshold.Moulin.OneOracle.strongTA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.strongTA

/--
info: Threshold.Moulin.OneOracle.picked (c : Bool) :
  Threshold.Moulin.OneOracle.Picked (Threshold.Moulin.OneOracle.way c) Threshold.JCode.entry Threshold.Moulin.Guess.reduction
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.picked
/-- info: 'Threshold.Moulin.OneOracle.picked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.picked

/--
info: Threshold.Moulin.OneOracle.pickedT (c : Bool) :
  Threshold.Moulin.OneOracle.PickedT (Threshold.Moulin.OneOracle.way c) Threshold.JCode.entry Threshold.Moulin.Guess.reductionT
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.pickedT
/-- info: 'Threshold.Moulin.OneOracle.pickedT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.pickedT

/-- info: Threshold.Moulin.OneOracle.pickedQ : Threshold.Moulin.OneOracle.PickedQ Threshold.Moulin.OneOracle.wayQ Threshold.JCode.entry Threshold.Moulin.Guess.reductionQ -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.pickedQ
/-- info: 'Threshold.Moulin.OneOracle.pickedQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.pickedQ

/-- info: Threshold.Moulin.OneOracle.pickedTQ : Threshold.Moulin.OneOracle.PickedTQ Threshold.Moulin.OneOracle.wayQ Threshold.JCode.entry Threshold.Moulin.Guess.reductionTQ -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.pickedTQ
/-- info: 'Threshold.Moulin.OneOracle.pickedTQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.pickedTQ

/--
info: Threshold.Moulin.OneOracle.secureOnA (c : Bool) :
  Threshold.Moulin.OneOracle.SecureOnA (Threshold.Moulin.OneOracle.way c) (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry
    Threshold.Moulin.Adaptive.reductionOn
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.secureOnA
/-- info: 'Threshold.Moulin.OneOracle.secureOnA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.secureOnA

/--
info: Threshold.Moulin.OneOracle.secureOnTA (c : Bool) :
  Threshold.Moulin.OneOracle.SecureOnTA (Threshold.Moulin.OneOracle.way c) (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry
    Threshold.Moulin.Adaptive.reductionOnT
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.secureOnTA
/-- info: 'Threshold.Moulin.OneOracle.secureOnTA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.secureOnTA

/--
info: Threshold.Moulin.OneOracle.secureOnS (c : Bool) :
  Threshold.Moulin.OneOracle.SecureOnS (Threshold.Moulin.OneOracle.way c) (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry
    Threshold.Moulin.Adaptive.reductionOnD
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.secureOnS
/-- info: 'Threshold.Moulin.OneOracle.secureOnS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.secureOnS

/--
info: Threshold.Moulin.OneOracle.secureOnTS (c : Bool) :
  Threshold.Moulin.OneOracle.SecureOnTS (Threshold.Moulin.OneOracle.way c) (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry
    Threshold.Moulin.Adaptive.reductionOnTD
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.secureOnTS
/-- info: 'Threshold.Moulin.OneOracle.secureOnTS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.secureOnTS

/--
info: Threshold.Moulin.OneOracle.hiddenOnA (c : Bool) :
  Threshold.Moulin.OneOracle.HiddenOnA (Threshold.Moulin.OneOracle.way c) (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry
    Threshold.Moulin.Adaptive.reductionOnH
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.hiddenOnA
/-- info: 'Threshold.Moulin.OneOracle.hiddenOnA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.hiddenOnA

/--
info: Threshold.Moulin.OneOracle.boundOnA (c : Bool) :
  Threshold.Moulin.OneOracle.BoundOnA (Threshold.Moulin.OneOracle.way c) (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry
    Threshold.Moulin.Adaptive.reductionOnB
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.boundOnA
/-- info: 'Threshold.Moulin.OneOracle.boundOnA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.boundOnA

/--
info: Threshold.Moulin.OneOracle.strongOnA (c : Bool) :
  Threshold.Moulin.OneOracle.StrongOnA (Threshold.Moulin.OneOracle.way c) (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry
    Threshold.Moulin.OneOracle.reductionOnM
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.strongOnA
/-- info: 'Threshold.Moulin.OneOracle.strongOnA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.strongOnA

/--
info: Threshold.Moulin.OneOracle.strongOnTA (c : Bool) :
  Threshold.Moulin.OneOracle.StrongOnTA (Threshold.Moulin.OneOracle.way c) (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry
    Threshold.Moulin.OneOracle.reductionOnMT
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.strongOnTA
/-- info: 'Threshold.Moulin.OneOracle.strongOnTA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.strongOnTA

/--
info: Threshold.Moulin.OneOracle.pickedOn (c : Bool) :
  Threshold.Moulin.OneOracle.PickedOn (Threshold.Moulin.OneOracle.way c) (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry
    (Threshold.Moulin.Guess.reduceOn (Threshold.Moulin.On.shows Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.fits)
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.pickedOn
/-- info: 'Threshold.Moulin.OneOracle.pickedOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.pickedOn

/--
info: Threshold.Moulin.OneOracle.pickedOnT (c : Bool) :
  Threshold.Moulin.OneOracle.PickedOnT (Threshold.Moulin.OneOracle.way c) (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry
    (Threshold.Moulin.Guess.reduceOnT (Threshold.Moulin.On.shows Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.fits)
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.pickedOnT
/-- info: 'Threshold.Moulin.OneOracle.pickedOnT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.pickedOnT

/--
info: Threshold.Moulin.OneOracle.pickedOnQ :
  Threshold.Moulin.OneOracle.PickedOnQ Threshold.Moulin.OneOracle.wayQ (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry
    (Threshold.Moulin.Guess.reduceOnQ (Threshold.Moulin.On.shows Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.fits)
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.pickedOnQ
/-- info: 'Threshold.Moulin.OneOracle.pickedOnQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.pickedOnQ

/--
info: Threshold.Moulin.OneOracle.pickedOnTQ :
  Threshold.Moulin.OneOracle.PickedOnTQ Threshold.Moulin.OneOracle.wayQ (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry
    (Threshold.Moulin.Guess.reduceOnTQ (Threshold.Moulin.On.shows Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.fits)
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.pickedOnTQ
/-- info: 'Threshold.Moulin.OneOracle.pickedOnTQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.pickedOnTQ

/--
info: Threshold.Moulin.OneOracle.secureP (c : Bool) :
  Threshold.Moulin.OneOracle.SecureP (Threshold.Moulin.OneOracle.way c) Threshold.JCode.entry Threshold.Moulin.ByRun.reduction
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.secureP
/-- info: 'Threshold.Moulin.OneOracle.secureP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.secureP

/-- info: Threshold.Moulin.OneOracle.securePQ : Threshold.Moulin.OneOracle.SecurePQ Threshold.Moulin.OneOracle.wayQ Threshold.JCode.entry Threshold.Moulin.ByRun.reductionQ -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.securePQ
/-- info: 'Threshold.Moulin.OneOracle.securePQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.securePQ

/--
info: Threshold.Moulin.OneOracle.secureG (c : Bool) :
  Threshold.Moulin.OneOracle.SecureG (Threshold.Moulin.OneOracle.way c) Threshold.JCode.entry Threshold.Moulin.Few.reduction
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.secureG
/-- info: 'Threshold.Moulin.OneOracle.secureG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.secureG

/--
info: Threshold.Moulin.OneOracle.secureTG (c : Bool) :
  Threshold.Moulin.OneOracle.SecureTG (Threshold.Moulin.OneOracle.way c) Threshold.JCode.entry Threshold.Moulin.Few.reductionT
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.secureTG
/-- info: 'Threshold.Moulin.OneOracle.secureTG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.secureTG

/--
info: Threshold.Moulin.OneOracle.securePOn (c : Bool) :
  Threshold.Moulin.OneOracle.SecurePOn (Threshold.Moulin.OneOracle.way c) (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry
    Threshold.Moulin.ByRun.reductionOn
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.securePOn
/-- info: 'Threshold.Moulin.OneOracle.securePOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.securePOn

/--
info: Threshold.Moulin.OneOracle.securePOnQ :
  Threshold.Moulin.OneOracle.SecurePOnQ Threshold.Moulin.OneOracle.wayQ (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry
    Threshold.Moulin.ByRun.reductionOnQ
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.securePOnQ
/-- info: 'Threshold.Moulin.OneOracle.securePOnQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.securePOnQ

/--
info: Threshold.Moulin.OneOracle.secureOnG (c : Bool) :
  Threshold.Moulin.OneOracle.SecureOnG (Threshold.Moulin.OneOracle.way c) (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry
    Threshold.Moulin.Few.reductionOn
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.secureOnG
/-- info: 'Threshold.Moulin.OneOracle.secureOnG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.secureOnG

/--
info: Threshold.Moulin.OneOracle.secureOnTG (c : Bool) :
  Threshold.Moulin.OneOracle.SecureOnTG (Threshold.Moulin.OneOracle.way c) (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry
    Threshold.Moulin.Few.reductionOnT
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.secureOnTG
/-- info: 'Threshold.Moulin.OneOracle.secureOnTG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.secureOnTG

/--
info: Threshold.Moulin.OneOracle.sameM :
  Threshold.Moulin.OneOracle.Secure Threshold.Moulin.OneOracle.dual = Threshold.Moulin.Secure ∧
    Threshold.Moulin.OneOracle.SecureT Threshold.Moulin.OneOracle.dual = Threshold.Moulin.SecureT ∧
      Threshold.Moulin.OneOracle.Hidden Threshold.Moulin.OneOracle.dual = Threshold.Moulin.Hidden ∧
        Threshold.Moulin.OneOracle.SecureQ Threshold.Moulin.OneOracle.dualQ = Threshold.Moulin.SecureQ ∧
          Threshold.Moulin.OneOracle.SecureTQ Threshold.Moulin.OneOracle.dualQ = Threshold.Moulin.SecureTQ ∧
            @Threshold.Moulin.OneOracle.SecureOn Threshold.Moulin.OneOracle.dual = @Threshold.Moulin.SecureOn ∧
              @Threshold.Moulin.OneOracle.SecureOnT Threshold.Moulin.OneOracle.dual = @Threshold.Moulin.SecureOnT ∧
                @Threshold.Moulin.OneOracle.HiddenOn Threshold.Moulin.OneOracle.dual = @Threshold.Moulin.HiddenOn ∧
                  @Threshold.Moulin.OneOracle.SecureOnQ Threshold.Moulin.OneOracle.dualQ = @Threshold.Moulin.SecureOnQ ∧
                    @Threshold.Moulin.OneOracle.SecureOnTQ Threshold.Moulin.OneOracle.dualQ = @Threshold.Moulin.SecureOnTQ
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.sameM
/-- info: 'Threshold.Moulin.OneOracle.sameM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.sameM

/--
info: Threshold.Moulin.OneOracle.sameA :
  Threshold.Moulin.OneOracle.SecureA Threshold.Moulin.OneOracle.dual = Threshold.Moulin.SecureA ∧
    Threshold.Moulin.OneOracle.SecureTA Threshold.Moulin.OneOracle.dual = Threshold.Moulin.SecureTA ∧
      Threshold.Moulin.OneOracle.SecureS Threshold.Moulin.OneOracle.dual = Threshold.Moulin.SecureS ∧
        Threshold.Moulin.OneOracle.SecureTS Threshold.Moulin.OneOracle.dual = Threshold.Moulin.SecureTS ∧
          Threshold.Moulin.OneOracle.HiddenA Threshold.Moulin.OneOracle.dual = Threshold.Moulin.HiddenA ∧
            Threshold.Moulin.OneOracle.StrongA Threshold.Moulin.OneOracle.dual = Threshold.Moulin.StrongA ∧
              Threshold.Moulin.OneOracle.BoundA Threshold.Moulin.OneOracle.dual = Threshold.Moulin.BoundA ∧
                Threshold.Moulin.OneOracle.StrongTA Threshold.Moulin.OneOracle.dual = Threshold.Moulin.StrongTA ∧
                  @Threshold.Moulin.OneOracle.SecureOnA Threshold.Moulin.OneOracle.dual = @Threshold.Moulin.SecureOnA ∧
                    @Threshold.Moulin.OneOracle.SecureOnTA Threshold.Moulin.OneOracle.dual = @Threshold.Moulin.SecureOnTA ∧
                      @Threshold.Moulin.OneOracle.SecureOnS Threshold.Moulin.OneOracle.dual = @Threshold.Moulin.SecureOnS ∧
                        @Threshold.Moulin.OneOracle.SecureOnTS Threshold.Moulin.OneOracle.dual = @Threshold.Moulin.SecureOnTS ∧
                          @Threshold.Moulin.OneOracle.HiddenOnA Threshold.Moulin.OneOracle.dual = @Threshold.Moulin.HiddenOnA ∧
                            @Threshold.Moulin.OneOracle.StrongOnA Threshold.Moulin.OneOracle.dual = @Threshold.Moulin.StrongOnA ∧
                              @Threshold.Moulin.OneOracle.BoundOnA Threshold.Moulin.OneOracle.dual = @Threshold.Moulin.BoundOnA ∧
                                @Threshold.Moulin.OneOracle.StrongOnTA Threshold.Moulin.OneOracle.dual = @Threshold.Moulin.StrongOnTA
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.sameA
/-- info: 'Threshold.Moulin.OneOracle.sameA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.sameA

/--
info: Threshold.Moulin.OneOracle.sameG :
  Threshold.Moulin.OneOracle.Picked Threshold.Moulin.OneOracle.dual = Threshold.Moulin.Guess.Secure ∧
    Threshold.Moulin.OneOracle.PickedT Threshold.Moulin.OneOracle.dual = Threshold.Moulin.Guess.SecureT ∧
      Threshold.Moulin.OneOracle.PickedQ Threshold.Moulin.OneOracle.dualQ = Threshold.Moulin.Guess.SecureQ ∧
        Threshold.Moulin.OneOracle.PickedTQ Threshold.Moulin.OneOracle.dualQ = Threshold.Moulin.Guess.SecureTQ ∧
          @Threshold.Moulin.OneOracle.PickedOn Threshold.Moulin.OneOracle.dual = @Threshold.Moulin.Guess.SecureOn ∧
            @Threshold.Moulin.OneOracle.PickedOnT Threshold.Moulin.OneOracle.dual = @Threshold.Moulin.Guess.SecureOnT ∧
              @Threshold.Moulin.OneOracle.PickedOnQ Threshold.Moulin.OneOracle.dualQ = @Threshold.Moulin.Guess.SecureOnQ ∧
                @Threshold.Moulin.OneOracle.PickedOnTQ Threshold.Moulin.OneOracle.dualQ = @Threshold.Moulin.Guess.SecureOnTQ
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.sameG
/-- info: 'Threshold.Moulin.OneOracle.sameG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.sameG

/--
info: Threshold.Moulin.OneOracle.one_eq (B : Threshold.Moulin.QRed) (t : B.X → B.V) (t' : B.X' → B.V) :
  E2E.QM.succSTMq (B.solve t t') = E2E.succSTM (Threshold.Moulin.OneOracle.one B t t').den.solve
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.one_eq
/-- info: 'Threshold.Moulin.OneOracle.one_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.one_eq

/--
info: Threshold.Moulin.OneOracle.sameF :
  Threshold.Moulin.OneOracle.SecureP Threshold.Moulin.OneOracle.dual = Threshold.Moulin.ByRun.Secure ∧
    Threshold.Moulin.OneOracle.SecurePQ Threshold.Moulin.OneOracle.dualQ = Threshold.Moulin.ByRun.SecureQ ∧
      Threshold.Moulin.OneOracle.SecureG Threshold.Moulin.OneOracle.dual = Threshold.Moulin.SecureG ∧
        Threshold.Moulin.OneOracle.SecureTG Threshold.Moulin.OneOracle.dual = Threshold.Moulin.SecureTG ∧
          @Threshold.Moulin.OneOracle.SecurePOn Threshold.Moulin.OneOracle.dual = @Threshold.Moulin.ByRun.SecureOn ∧
            @Threshold.Moulin.OneOracle.SecurePOnQ Threshold.Moulin.OneOracle.dualQ = @Threshold.Moulin.ByRun.SecureOnQ ∧
              @Threshold.Moulin.OneOracle.SecureOnG Threshold.Moulin.OneOracle.dual = @Threshold.Moulin.SecureOnG ∧
                @Threshold.Moulin.OneOracle.SecureOnTG Threshold.Moulin.OneOracle.dual = @Threshold.Moulin.SecureOnTG
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.sameF
/-- info: 'Threshold.Moulin.OneOracle.sameF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.sameF

/--
info: Threshold.Moulin.OneOracle.priced {φ : Threshold.Moulin.OneOracle.Form} {x γ : Rat} {q n k r g all : Nat} {B : Threshold.Moulin.Red}
  (h : Threshold.Moulin.OneOracle.Bounded φ x B γ q n k r g) (e : all = q + 2 ^ 33 * (n + 1)) :
  all ≤ 2 ^ 252 →
    n ≤ 2 ^ 59 →
      k + r ≤ n →
        k * r ≤ 2 ^ 24 →
          ↑(k * r) * γ ≤ 1 / 2 ^ 232 →
            γ ≤ 1 / 2 ^ 232 →
              x ≤
                21 / 20 * (↑g * (153 / 100 * (E2E.advMLWE B.dist + φ.term all B.solve)) + Threshold.Moulin.advKem k r B.kem) +
                  (↑g / 2 ^ 194 + ↑all * (1 / 2 ^ 253 + ↑g / 2 ^ 259))
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.priced
/-- info: 'Threshold.Moulin.OneOracle.priced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.priced

/--
info: Threshold.Moulin.OneOracle.pricedQ {ψ : Threshold.Moulin.OneOracle.FormQ} {x γ : Rat} {s q n k r g all : Nat} {B : Threshold.Moulin.QRed}
  (h : Threshold.Moulin.OneOracle.BoundedQ ψ x B γ s q n k r g) (e : all = q + 2 ^ 32 * (n + 1)) :
  all ≤ 2 ^ 252 →
    n ≤ 2 ^ 59 →
      k * r ≤ 2 ^ 24 →
        γ ≤ 1 / 2 ^ 235 →
          Threshold.Moulin.Large fun l =>
            Threshold.Moulin.Large fun l' =>
              x ≤
                21 / 20 *
                    (21 / 20 * ↑g *
                        (159 / 100 *
                          (Skel.Q.tabs B.l B.v l).E fun t =>
                            (Skel.Q.tabs B.l B.v' l').E fun t' => E2E.QM.advMLWEq (B.dist t t') + ψ.term all B t t') +
                      Threshold.Moulin.advKem k r B.kem) +
                  ↑all ^ 2 * (1 / 2 ^ 246 + ↑g / 2 ^ 252)
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.pricedQ
/-- info: 'Threshold.Moulin.OneOracle.pricedQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.pricedQ

/--
info: Threshold.Moulin.OneOracle.pricedA {φ : Threshold.Moulin.OneOracle.Form} {x γ : Rat} {z : Threshold.Moulin.Size} {B : Threshold.Moulin.RedA}
  (h : Threshold.Moulin.OneOracle.Bounds φ x 0 B z (2 ^ 127) γ) :
  z.all 0 ≤ 2 ^ 252 →
    z.n ≤ 2 ^ 59 →
      z.u ≤ z.n →
        z.k + z.r ≤ z.n →
          z.k * z.r ≤ 2 ^ 24 →
            ↑(z.k * z.r) * γ ≤ 1 / 2 ^ 232 →
              γ ≤ 1 / 2 ^ 253 →
                x ≤
                  21 / 20 *
                      (↑z.g * (153 / 100 * (E2E.advMLWE B.dist + φ.term (z.all 0) B.solve)) +
                        E2E.AK.advOpen Threshold.Moulin.mlkem z.k z.r B.kem) +
                    (↑z.g / 2 ^ 194 + ↑(z.all 0) * (1 / 2 ^ 252 + ↑z.g / 2 ^ 259))
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.OneOracle.pricedA
/-- info: 'Threshold.Moulin.OneOracle.pricedA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.OneOracle.pricedA
