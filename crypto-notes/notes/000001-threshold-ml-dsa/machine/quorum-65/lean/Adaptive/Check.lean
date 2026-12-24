import MoulinBinary.End
import Adaptive.End
import Adaptive.EndA
import Adaptive.EndM
import Adaptive.EndMT
import Adaptive.EndN
import Adaptive.EndS
import Adaptive.EndSeed
import Adaptive.EndT
import Adaptive.GuessEnd
import AdaptiveBinary.End
import AdaptiveBinary.EndM
import AdaptiveBinary.EndMT
import AdaptiveBinary.EndN
import AdaptiveBinary.EndSeed
import AdaptiveBinary.EndSide
import AdaptiveBinary.EndT
import AdaptiveBinary.GuessEnd
import Adaptive.GuessAll
import Adaptive.GuessTame
import Adaptive.EndW
import AdaptiveBinary.EndW
import ByRun.End
import ByRun.EndS
import ByRun.EndW
/-! The end theorems, with their statements and axioms as they are printed. -/
set_option pp.deepTerms true
set_option pp.maxSteps 100000

/-- info: Threshold.Moulin.Adaptive.secure : Threshold.Moulin.SecureA Threshold.JCode.entry Threshold.Moulin.Adaptive.reduction -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Adaptive.secure
/-- info: 'Threshold.Moulin.Adaptive.secure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Adaptive.secure

/-- info: Threshold.Moulin.Adaptive.opened : Threshold.Moulin.Opened Threshold.Moulin.Adaptive.reductionK -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Adaptive.opened
/-- info: 'Threshold.Moulin.Adaptive.opened' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Adaptive.opened

/-- info: Threshold.Moulin.Adaptive.aligned : Threshold.Moulin.AlignedA Threshold.JCode.entry Threshold.Moulin.Adaptive.reductionA -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Adaptive.aligned
/-- info: 'Threshold.Moulin.Adaptive.aligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Adaptive.aligned

/-- info: Threshold.Moulin.Adaptive.parted : Threshold.Moulin.PartedA Threshold.JCode.entry Threshold.Moulin.Adaptive.reductionP -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Adaptive.parted
/-- info: 'Threshold.Moulin.Adaptive.parted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Adaptive.parted

/-- info: Threshold.Moulin.Adaptive.strong : Threshold.Moulin.StrongA Threshold.JCode.entry Threshold.Moulin.Adaptive.reductionM -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Adaptive.strong
/-- info: 'Threshold.Moulin.Adaptive.strong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Adaptive.strong

/-- info: Threshold.Moulin.Adaptive.bound : Threshold.Moulin.BoundA Threshold.JCode.entry Threshold.Moulin.Adaptive.reductionB -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Adaptive.bound
/-- info: 'Threshold.Moulin.Adaptive.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Adaptive.bound

/-- info: Threshold.Moulin.Adaptive.single : Threshold.Moulin.SingleA Threshold.JCode.entry Threshold.Moulin.Adaptive.reductionC -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Adaptive.single
/-- info: 'Threshold.Moulin.Adaptive.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Adaptive.single

/-- info: Threshold.Moulin.Adaptive.strongT : Threshold.Moulin.StrongTA Threshold.JCode.entry Threshold.Moulin.Adaptive.reductionMT -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Adaptive.strongT
/-- info: 'Threshold.Moulin.Adaptive.strongT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Adaptive.strongT

/-- info: Threshold.Moulin.Adaptive.heard : Threshold.Moulin.HeardA Threshold.JCode.entry Threshold.Moulin.Adaptive.reductionN -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Adaptive.heard
/-- info: 'Threshold.Moulin.Adaptive.heard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Adaptive.heard

/-- info: Threshold.Moulin.Adaptive.sure : Threshold.Moulin.SureA Threshold.JCode.entry Threshold.Moulin.Adaptive.reductionS -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Adaptive.sure
/-- info: 'Threshold.Moulin.Adaptive.sure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Adaptive.sure

/-- info: Threshold.Moulin.Adaptive.hidden : Threshold.Moulin.HiddenA Threshold.JCode.entry Threshold.Moulin.Adaptive.reductionH -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Adaptive.hidden
/-- info: 'Threshold.Moulin.Adaptive.hidden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Adaptive.hidden

/-- info: Threshold.Moulin.Adaptive.locked : Threshold.Moulin.LockedA Threshold.JCode.entry Threshold.Moulin.Adaptive.reductionL -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Adaptive.locked
/-- info: 'Threshold.Moulin.Adaptive.locked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Adaptive.locked

/-- info: Threshold.Moulin.Adaptive.secureS : Threshold.Moulin.SecureS Threshold.JCode.entry Threshold.Moulin.Adaptive.reductionD -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Adaptive.secureS
/-- info: 'Threshold.Moulin.Adaptive.secureS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Adaptive.secureS

/-- info: Threshold.Moulin.Adaptive.secureTS : Threshold.Moulin.SecureTS Threshold.JCode.entry Threshold.Moulin.Adaptive.reductionTD -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Adaptive.secureTS
/-- info: 'Threshold.Moulin.Adaptive.secureTS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Adaptive.secureTS

/-- info: Threshold.Moulin.Adaptive.openedS : Threshold.Moulin.OpenedS Threshold.Moulin.Adaptive.reductionKD -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Adaptive.openedS
/-- info: 'Threshold.Moulin.Adaptive.openedS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Adaptive.openedS

/-- info: Threshold.Moulin.Adaptive.secureT : Threshold.Moulin.SecureTA Threshold.JCode.entry Threshold.Moulin.Adaptive.reductionT -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Adaptive.secureT
/-- info: 'Threshold.Moulin.Adaptive.secureT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Adaptive.secureT

/-- info: Threshold.Moulin.Guess.secure : Threshold.Moulin.Guess.Secure Threshold.JCode.entry Threshold.Moulin.Guess.reduction -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Guess.secure
/-- info: 'Threshold.Moulin.Guess.secure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Guess.secure

/-- info: Threshold.Moulin.Guess.secureT : Threshold.Moulin.Guess.SecureT Threshold.JCode.entry Threshold.Moulin.Guess.reductionT -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Guess.secureT
/-- info: 'Threshold.Moulin.Guess.secureT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Guess.secureT

/-- info: Threshold.Moulin.Guess.secureQ : Threshold.Moulin.Guess.SecureQ Threshold.JCode.entry Threshold.Moulin.Guess.reductionQ -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Guess.secureQ
/-- info: 'Threshold.Moulin.Guess.secureQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Guess.secureQ

/-- info: Threshold.Moulin.Guess.secureTQ : Threshold.Moulin.Guess.SecureTQ Threshold.JCode.entry Threshold.Moulin.Guess.reductionTQ -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Guess.secureTQ
/-- info: 'Threshold.Moulin.Guess.secureTQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Guess.secureTQ

/--
info: Threshold.Moulin.Adaptive.secureOn :
  Threshold.Moulin.SecureOnA (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.Adaptive.reductionOn
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Adaptive.secureOn
/-- info: 'Threshold.Moulin.Adaptive.secureOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Adaptive.secureOn

/--
info: Threshold.Moulin.Adaptive.strongOn :
  Threshold.Moulin.StrongOnA (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.Adaptive.reductionOnM
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Adaptive.strongOn
/-- info: 'Threshold.Moulin.Adaptive.strongOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Adaptive.strongOn

/--
info: Threshold.Moulin.Adaptive.boundOn :
  Threshold.Moulin.BoundOnA (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.Adaptive.reductionOnB
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Adaptive.boundOn
/-- info: 'Threshold.Moulin.Adaptive.boundOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Adaptive.boundOn

/--
info: Threshold.Moulin.Adaptive.singleOn :
  Threshold.Moulin.SingleOnA (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.Adaptive.reductionOnC
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Adaptive.singleOn
/-- info: 'Threshold.Moulin.Adaptive.singleOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Adaptive.singleOn

/--
info: Threshold.Moulin.Adaptive.strongOnT :
  Threshold.Moulin.StrongOnTA (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.Adaptive.reductionOnMT
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Adaptive.strongOnT
/-- info: 'Threshold.Moulin.Adaptive.strongOnT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Adaptive.strongOnT

/--
info: Threshold.Moulin.Adaptive.heardOn :
  Threshold.Moulin.HeardOnA (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.Adaptive.reductionOnN
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Adaptive.heardOn
/-- info: 'Threshold.Moulin.Adaptive.heardOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Adaptive.heardOn

/--
info: Threshold.Moulin.Adaptive.secureOnS :
  Threshold.Moulin.SecureOnS (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.Adaptive.reductionOnD
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Adaptive.secureOnS
/-- info: 'Threshold.Moulin.Adaptive.secureOnS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Adaptive.secureOnS

/--
info: Threshold.Moulin.Adaptive.secureOnTS :
  Threshold.Moulin.SecureOnTS (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.Adaptive.reductionOnTD
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Adaptive.secureOnTS
/-- info: 'Threshold.Moulin.Adaptive.secureOnTS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Adaptive.secureOnTS

/--
info: Threshold.Moulin.Adaptive.sureOn :
  Threshold.Moulin.SureOnA (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.Adaptive.reductionOnS
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Adaptive.sureOn
/-- info: 'Threshold.Moulin.Adaptive.sureOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Adaptive.sureOn

/--
info: Threshold.Moulin.Adaptive.hiddenOn :
  Threshold.Moulin.HiddenOnA (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.Adaptive.reductionOnH
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Adaptive.hiddenOn
/-- info: 'Threshold.Moulin.Adaptive.hiddenOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Adaptive.hiddenOn

/--
info: Threshold.Moulin.Adaptive.alignedOn :
  Threshold.Moulin.AlignedOnA (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.Adaptive.reductionOnA
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Adaptive.alignedOn
/-- info: 'Threshold.Moulin.Adaptive.alignedOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Adaptive.alignedOn

/--
info: Threshold.Moulin.Adaptive.lockedOn :
  Threshold.Moulin.LockedOnA (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.Adaptive.reductionOnL
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Adaptive.lockedOn
/-- info: 'Threshold.Moulin.Adaptive.lockedOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Adaptive.lockedOn

/--
info: Threshold.Moulin.Adaptive.partedOn :
  Threshold.Moulin.PartedOnA (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.Adaptive.reductionOnP
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Adaptive.partedOn
/-- info: 'Threshold.Moulin.Adaptive.partedOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Adaptive.partedOn

/--
info: Threshold.Moulin.Adaptive.secureOnT :
  Threshold.Moulin.SecureOnTA (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.Adaptive.reductionOnT
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Adaptive.secureOnT
/-- info: 'Threshold.Moulin.Adaptive.secureOnT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Adaptive.secureOnT

/--
info: Threshold.Moulin.Guess.secureOn :
  Threshold.Moulin.Guess.SecureOn (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry
    (Threshold.Moulin.Guess.reduceOn (Threshold.Moulin.On.shows Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.fits)
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Guess.secureOn
/-- info: 'Threshold.Moulin.Guess.secureOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Guess.secureOn

/--
info: Threshold.Moulin.Guess.secureOnT :
  Threshold.Moulin.Guess.SecureOnT (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry
    (Threshold.Moulin.Guess.reduceOnT (Threshold.Moulin.On.shows Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.fits)
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Guess.secureOnT
/-- info: 'Threshold.Moulin.Guess.secureOnT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Guess.secureOnT

/--
info: Threshold.Moulin.Guess.secureOnQ :
  Threshold.Moulin.Guess.SecureOnQ (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry
    (Threshold.Moulin.Guess.reduceOnQ (Threshold.Moulin.On.shows Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.fits)
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Guess.secureOnQ
/-- info: 'Threshold.Moulin.Guess.secureOnQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Guess.secureOnQ

/--
info: Threshold.Moulin.Guess.secureOnTQ :
  Threshold.Moulin.Guess.SecureOnTQ (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry
    (Threshold.Moulin.Guess.reduceOnTQ (Threshold.Moulin.On.shows Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.fits)
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Guess.secureOnTQ
/-- info: 'Threshold.Moulin.Guess.secureOnTQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Guess.secureOnTQ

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

/-- info: Threshold.Moulin.Adaptive.priced : Threshold.Moulin.PricedA Threshold.JCode.entry Threshold.Moulin.Adaptive.reduction -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Adaptive.priced
/-- info: 'Threshold.Moulin.Adaptive.priced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Adaptive.priced

/--
info: Threshold.Moulin.Adaptive.pricedOn :
  Threshold.Moulin.PricedOnA (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.Adaptive.reductionOn
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Adaptive.pricedOn
/-- info: 'Threshold.Moulin.Adaptive.pricedOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Adaptive.pricedOn

/-- info: Threshold.Moulin.Few.secure : Threshold.Moulin.SecureG Threshold.JCode.entry Threshold.Moulin.Few.reduction -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Few.secure
/-- info: 'Threshold.Moulin.Few.secure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Few.secure

/-- info: Threshold.Moulin.Few.secureT : Threshold.Moulin.SecureTG Threshold.JCode.entry Threshold.Moulin.Few.reductionT -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Few.secureT
/-- info: 'Threshold.Moulin.Few.secureT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Few.secureT

/--
info: Threshold.Moulin.Few.secureOn :
  Threshold.Moulin.SecureOnG (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.Few.reductionOn
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Few.secureOn
/-- info: 'Threshold.Moulin.Few.secureOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Few.secureOn

/--
info: Threshold.Moulin.Few.secureOnT :
  Threshold.Moulin.SecureOnTG (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.Few.reductionOnT
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Few.secureOnT
/-- info: 'Threshold.Moulin.Few.secureOnT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Few.secureOnT

/-- info: Threshold.Moulin.ByRun.secure : Threshold.Moulin.ByRun.Secure Threshold.JCode.entry Threshold.Moulin.ByRun.reduction -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.ByRun.secure
/-- info: 'Threshold.Moulin.ByRun.secure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.ByRun.secure

/-- info: Threshold.Moulin.ByRun.secureQ : Threshold.Moulin.ByRun.SecureQ Threshold.JCode.entry Threshold.Moulin.ByRun.reductionQ -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.ByRun.secureQ
/-- info: 'Threshold.Moulin.ByRun.secureQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.ByRun.secureQ

/--
info: Threshold.Moulin.ByRun.secureOn :
  Threshold.Moulin.ByRun.SecureOn (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.ByRun.reductionOn
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.ByRun.secureOn
/-- info: 'Threshold.Moulin.ByRun.secureOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.ByRun.secureOn

/--
info: Threshold.Moulin.ByRun.secureOnQ :
  Threshold.Moulin.ByRun.SecureOnQ (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.ByRun.reductionOnQ
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.ByRun.secureOnQ
/-- info: 'Threshold.Moulin.ByRun.secureOnQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.ByRun.secureOnQ

/-- info: Threshold.Moulin.ByRun.priced : Threshold.Moulin.ByRun.Priced Threshold.JCode.entry Threshold.Moulin.ByRun.reduction -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.ByRun.priced
/-- info: 'Threshold.Moulin.ByRun.priced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.ByRun.priced

/-- info: Threshold.Moulin.ByRun.pricedQ : Threshold.Moulin.ByRun.PricedQ Threshold.JCode.entry Threshold.Moulin.ByRun.reductionQ -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.ByRun.pricedQ
/-- info: 'Threshold.Moulin.ByRun.pricedQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.ByRun.pricedQ

/-- info: Threshold.Moulin.ByRun.pricedA : Threshold.Moulin.ByRun.PricedA Threshold.JCode.entry Threshold.Moulin.Few.reduction -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.ByRun.pricedA
/-- info: 'Threshold.Moulin.ByRun.pricedA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.ByRun.pricedA

/--
info: Threshold.Moulin.ByRun.pricedOn :
  Threshold.Moulin.ByRun.PricedOn (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.ByRun.reductionOn
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.ByRun.pricedOn
/-- info: 'Threshold.Moulin.ByRun.pricedOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.ByRun.pricedOn

/--
info: Threshold.Moulin.ByRun.pricedOnQ :
  Threshold.Moulin.ByRun.PricedOnQ (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.ByRun.reductionOnQ
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.ByRun.pricedOnQ
/-- info: 'Threshold.Moulin.ByRun.pricedOnQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.ByRun.pricedOnQ

/--
info: Threshold.Moulin.ByRun.pricedOnA :
  Threshold.Moulin.ByRun.PricedOnA (Threshold.Processor.moulin Threshold.JCode.entry) Threshold.JCode.entry Threshold.Moulin.Few.reductionOn
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.ByRun.pricedOnA
/-- info: 'Threshold.Moulin.ByRun.pricedOnA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.ByRun.pricedOnA

/--
info: Threshold.Moulin.Guess.within_ok {W : Threshold.Moulin.Num → Threshold.Moulin.Com} {β : Threshold.Moulin.Guess.Sets}
  (h : ∀ (d : Threshold.Moulin.Num), (β d).length ≤ (W d).f) : (Threshold.Moulin.Guess.within β).Ok W
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Guess.within_ok
/-- info: 'Threshold.Moulin.Guess.within_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms Threshold.Moulin.Guess.within_ok

/--
info: Threshold.Moulin.Guess.among_ok {W : Threshold.Moulin.Num → Threshold.Moulin.Com} {L : List Threshold.Moulin.Guess.Sets}
  (h : ∀ (β : Threshold.Moulin.Guess.Sets), β ∈ L → ∀ (d : Threshold.Moulin.Num), (β d).length ≤ (W d).f) :
  (Threshold.Moulin.Guess.among W L).Ok W
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Guess.among_ok
/-- info: 'Threshold.Moulin.Guess.among_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Guess.among_ok

/--
info: Threshold.Moulin.Guess.free_ok {W : Threshold.Moulin.Num → Threshold.Moulin.Com} (h : ∀ (d : Threshold.Moulin.Num), (W d).Fit)
  (D : List Threshold.Moulin.Num) : (Threshold.Moulin.Guess.free W D).Ok W
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Guess.free_ok
/-- info: 'Threshold.Moulin.Guess.free_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Guess.free_ok

/--
info: Threshold.Moulin.Guess.anywhere {C A α : Type} {R : Skel.Q.Reg Threshold.XQ E2E.Y} (T : Skel.Prog (Threshold.Moulin.Adaptive C) A α)
  (U : Skel.Q.QP R (Threshold.Moulin.Adaptive C) A α) :
  Skel.Prog.Budget (Threshold.Moulin.Guess.outside fun x => True) T 0 ∧
    Skel.Q.QP.Budget (Threshold.Moulin.Guess.outside fun x => True) 0 U 0
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Guess.anywhere
/-- info: 'Threshold.Moulin.Guess.anywhere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Guess.anywhere

/--
info: Threshold.Moulin.Guess.families_len {W : Threshold.Moulin.Num → Threshold.Moulin.Com} (D : List Threshold.Moulin.Num) :
  (Threshold.Moulin.Guess.families W D).length =
    List.foldr (fun x1 x2 => x1 * x2) 1 (List.map (fun d => Threshold.Moulin.sets (W d).N (W d).spare) D)
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Guess.families_len
/-- info: 'Threshold.Moulin.Guess.families_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Guess.families_len

/--
info: Threshold.Moulin.Guess.families_fit {W : Threshold.Moulin.Num → Threshold.Moulin.Com} (h : ∀ (d : Threshold.Moulin.Num), (W d).Fit)
  (D : List Threshold.Moulin.Num) (β : Threshold.Moulin.Guess.Sets) :
  β ∈ Threshold.Moulin.Guess.families W D → ∀ (d : Threshold.Moulin.Num), (β d).length ≤ (W d).f
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Guess.families_fit
/-- info: 'Threshold.Moulin.Guess.families_fit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Guess.families_fit

/--
info: Threshold.Moulin.Guess.sets_count (n f : Nat) :
  ∃ L, L.Nodup ∧ L.length = Threshold.Moulin.sets n f ∧ ∀ (b : List Nat), b ∈ L ↔ b.Sublist (List.range n) ∧ b.length ≤ f
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Guess.sets_count
/-- info: 'Threshold.Moulin.Guess.sets_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Guess.sets_count

/--
info: Threshold.Moulin.Guess.never_flags {code : Threshold.Moulin.Entry → Threshold.Lang.Proc} {room : E2E.Setup → E2E.Head → Nat → Nat → Prop}
  {Rep :
    (Threshold.Moulin.Num → Threshold.Moulin.Com) →
      E2E.Setup → Threshold.Moulin.Spec.Ops → Option Threshold.Moulin.Spec.SP → Threshold.Lang.Store → Prop}
  {V : Threshold.Moulin.Num → Threshold.Moulin.Com} (hR : Threshold.Moulin.Refines code room Rep) (hV : ∀ (d : Threshold.Moulin.Num), (V d).Fit)
  {F : Type} (A : Skel.Prog (Threshold.Moulin.Adaptive (Threshold.Moulin.Cmd Threshold.XQ)) (Threshold.Ans ⊕ Threshold.Moulin.Loot Threshold.Lang.Store) F) :
  Threshold.Moulin.chance (Threshold.Moulin.stepA (Threshold.Moulin.codeMachine code)) (V, Threshold.Moulin.start Threshold.Lang.Store, ())
      (fun x s => Skel.Prog.ret s.snd.fst.flag) A =
    0
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Guess.never_flags
/-- info: 'Threshold.Moulin.Guess.never_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Guess.never_flags

/-- info: Threshold.Moulin.sets_le {c : Threshold.Moulin.Com} (h : c.Fit) : Threshold.Moulin.sets c.N c.spare ≤ 2 ^ 127 -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.sets_le
/-- info: 'Threshold.Moulin.sets_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.sets_le

/--
info: Threshold.Moulin.workA {γ : Rat} {z : Threshold.Moulin.Size} {e ν c : Nat} (h1 : z.u ≤ z.n) (h2 : z.all e ≤ 2 ^ 252) (h3 : ν ≤ 2 ^ 127)
  (hn : z.n ≤ 2 ^ 59) (hd : c ≤ 2 ^ 11 * z.n) (f : ↑c * γ ≤ 1 / 2 ^ 232) (hγ : γ ≤ 1 / 2 ^ 253) :
  21 / 20 *
      (↑z.g * (1 / 2 ^ 195 + Threshold.Moulin.seeds (z.all e) z.n + Threshold.Moulin.tieLoss (z.all e)) +
            Threshold.Moulin.deltaA γ (z.all e) (z.n + e) c +
          2 * Threshold.Moulin.checks z ν +
        ↑(z.all e) ^ 2 / 2 ^ 512) ≤
    ↑z.g / 2 ^ 194 + ↑(z.all e) * (1 / 2 ^ 252 + ↑z.g / 2 ^ 259)
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.workA
/-- info: 'Threshold.Moulin.workA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.workA
