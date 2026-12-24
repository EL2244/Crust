import Gyre.Async.Statement.Model.Knowledge

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Gyre.Async

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

def Ctx.withCor (c : Ctx K A P) (k : P → Bool) : Ctx K A P := { c with cor := k }

namespace Corrupt

variable (c : Ctx K A P) (k : P → Bool)

theorem com_cor : Ctx.com (c.withCor k) = Ctx.com c := by
  rfl

theorem layout_cor : Ctx.layout (c.withCor k) = Ctx.layout c := by
  rfl

theorem maxAttemptSets_cor : Ctx.maxAttemptSets (c.withCor k) = Ctx.maxAttemptSets c := by
  rfl

theorem steps_cor : Ctx.steps (c.withCor k) = Ctx.steps c := by
  rfl

theorem mode_cor : Ctx.mode (c.withCor k) = Ctx.mode c := by
  rfl

theorem preVals_cor : Ctx.preVals (c.withCor k) = Ctx.preVals c := by
  delta Ctx.preVals
  try simp only [mode_cor]
  all_goals rfl

theorem chkPoint_cor : Ctx.chkPoint (c.withCor k) = Ctx.chkPoint c := by
  rfl

theorem mkCheck_cor : Ctx.mkCheck (c.withCor k) = Ctx.mkCheck c := by
  rfl

theorem chkEnds_cor : Ctx.chkEnds (c.withCor k) = Ctx.chkEnds c := by
  rfl

theorem mulCols_cor : Ctx.mulCols (c.withCor k) = Ctx.mulCols c := by
  rfl

theorem mulMasks_cor : Ctx.mulMasks (c.withCor k) = Ctx.mulMasks c := by
  rfl

theorem mkProof_cor : Ctx.mkProof (c.withCor k) = Ctx.mkProof c := by
  rfl

theorem endVals_cor : Ctx.endVals (c.withCor k) = Ctx.endVals c := by
  rfl

theorem Claims_cor : Ctx.Claims (c.withCor k) = Ctx.Claims c := by
  delta Ctx.Claims
  try simp only [com_cor]
  all_goals rfl

theorem coefWire_cor : Ctx.coefWire (c.withCor k) = Ctx.coefWire c := by
  rfl

theorem evalAt_cor : Ctx.evalAt (c.withCor k) = Ctx.evalAt c := by
  rfl

theorem itemVals_cor : Ctx.itemVals (c.withCor k) = Ctx.itemVals c := by
  delta Ctx.itemVals
  try simp only [layout_cor]
  all_goals rfl

theorem stream_cor : Ctx.stream (c.withCor k) = Ctx.stream c := by
  rfl

theorem strPt_cor : Ctx.strPt (c.withCor k) = Ctx.strPt c := by
  delta Ctx.strPt
  try simp only [stream_cor]
  all_goals rfl

theorem freePt_cor : Ctx.freePt (c.withCor k) = Ctx.freePt c := by
  delta Ctx.freePt
  try simp only [strPt_cor]
  all_goals rfl

theorem dealTot_cor : Ctx.dealTot (c.withCor k) = Ctx.dealTot c := by
  delta Ctx.dealTot
  try simp only [freePt_cor]
  all_goals rfl

theorem dealPt_cor : Ctx.dealPt (c.withCor k) = Ctx.dealPt c := by
  delta Ctx.dealPt
  try simp only [strPt_cor, freePt_cor, dealTot_cor]
  all_goals rfl

theorem mkItem_cor : Ctx.mkItem (c.withCor k) = Ctx.mkItem c := by
  delta Ctx.mkItem
  try simp only [itemVals_cor, stream_cor, dealPt_cor]
  all_goals rfl

theorem mkRoot_cor : Ctx.mkRoot (c.withCor k) = Ctx.mkRoot c := by
  delta Ctx.mkRoot
  try simp only [evalAt_cor]
  all_goals rfl

theorem mkHeader_cor : Ctx.mkHeader (c.withCor k) = Ctx.mkHeader c := by
  delta Ctx.mkHeader
  try simp only [dealTot_cor, dealPt_cor, mkItem_cor, mkRoot_cor]
  all_goals rfl

theorem ptFrom_cor : Ctx.ptFrom (c.withCor k) = Ctx.ptFrom c := by
  delta Ctx.ptFrom
  try simp only [itemVals_cor, stream_cor]
  all_goals rfl

theorem pass_cor : Ctx.pass (c.withCor k) = Ctx.pass c := by
  delta Ctx.pass
  try simp only [evalAt_cor, itemVals_cor, mkRoot_cor, ptFrom_cor]
  all_goals rfl

theorem passLoose_cor : Ctx.passLoose (c.withCor k) = Ctx.passLoose c := by
  delta Ctx.passLoose
  try simp only [evalAt_cor, itemVals_cor, mkRoot_cor, ptFrom_cor]
  all_goals rfl

theorem leafOk_cor : Ctx.leafOk (c.withCor k) = Ctx.leafOk c := by
  delta Ctx.leafOk
  try simp only [itemVals_cor]
  all_goals rfl

theorem leavesOk_cor : Ctx.leavesOk (c.withCor k) = Ctx.leavesOk c := by
  delta Ctx.leavesOk
  try simp only [leafOk_cor]
  all_goals rfl

theorem keyFrom_cor : Ctx.keyFrom (c.withCor k) = Ctx.keyFrom c := by
  rfl

theorem itemFrom_cor : Ctx.itemFrom (c.withCor k) = Ctx.itemFrom c := by
  delta Ctx.itemFrom
  try simp only [itemVals_cor]
  all_goals rfl

theorem rebuilds_cor : Ctx.rebuilds (c.withCor k) = Ctx.rebuilds c := by
  delta Ctx.rebuilds
  try simp only [pass_cor, keyFrom_cor, itemFrom_cor]
  all_goals rfl

theorem newVal_cor : Ctx.newVal (c.withCor k) = Ctx.newVal c := by
  rfl

theorem newChunk_cor : Ctx.newChunk (c.withCor k) = Ctx.newChunk c := by
  delta Ctx.newChunk
  try simp only [coefWire_cor, newVal_cor]
  all_goals rfl

theorem newShare_cor : Ctx.newShare (c.withCor k) = Ctx.newShare c := by
  delta Ctx.newShare
  try simp only [newChunk_cor]
  all_goals rfl

theorem shareWires_cor : Ctx.shareWires (c.withCor k) = Ctx.shareWires c := by
  delta Ctx.shareWires
  try simp only [coefWire_cor]
  all_goals rfl

theorem comsVals_cor : Ctx.comsVals (c.withCor k) = Ctx.comsVals c := by
  delta Ctx.comsVals
  try simp only [com_cor, newVal_cor, newShare_cor, shareWires_cor]
  all_goals rfl

theorem omegaOn_cor : Ctx.omegaOn (c.withCor k) = Ctx.omegaOn c := by
  rfl

theorem teeOn_cor : Ctx.teeOn (c.withCor k) = Ctx.teeOn c := by
  rfl

theorem reshareVals_cor : Ctx.reshareVals (c.withCor k) = Ctx.reshareVals c := by
  delta Ctx.reshareVals
  try simp only [comsVals_cor, omegaOn_cor, teeOn_cor]
  all_goals rfl

theorem newKey_cor : Ctx.newKey (c.withCor k) = Ctx.newKey c := by
  rfl

theorem mkOut_cor : Ctx.mkOut (c.withCor k) = Ctx.mkOut c := by
  delta Ctx.mkOut
  try simp only [newKey_cor]
  all_goals rfl

theorem encryptShare_cor : Ctx.encryptShare (c.withCor k) = Ctx.encryptShare c := by
  rfl

theorem decryptShare_cor : Ctx.decryptShare (c.withCor k) = Ctx.decryptShare c := by
  rfl

theorem readShare_cor : Ctx.readShare (c.withCor k) = Ctx.readShare c := by
  delta Ctx.readShare
  try simp only [decryptShare_cor]
  all_goals rfl

theorem sharePass_cor : Ctx.sharePass (c.withCor k) = Ctx.sharePass c := by
  delta Ctx.sharePass
  try simp only [com_cor]
  all_goals rfl

theorem shape_cor : Ctx.shape (c.withCor k) = Ctx.shape c := by
  rfl

theorem shapes_cor : Ctx.shapes (c.withCor k) = Ctx.shapes c := by
  delta Ctx.shapes
  try simp only [shape_cor]
  all_goals rfl

theorem rowVal_cor : Ctx.rowVal (c.withCor k) = Ctx.rowVal c := by
  rfl

theorem wire_cor : Ctx.wire (c.withCor k) = Ctx.wire c := by
  delta Ctx.wire
  try simp only [rowVal_cor]
  all_goals rfl

theorem valid_cor : Ctx.valid (c.withCor k) = Ctx.valid c := by
  delta Ctx.valid
  try simp only [maxAttemptSets_cor]
  all_goals rfl

theorem shapeOn_cor : Ctx.shapeOn (c.withCor k) = Ctx.shapeOn c := by
  delta Ctx.shapeOn
  try simp only [shapes_cor]
  all_goals rfl

theorem wires_cor : Ctx.wires (c.withCor k) = Ctx.wires c := by
  delta Ctx.wires
  try simp only [shapes_cor, wire_cor]
  all_goals rfl

theorem stepVals_cor : Ctx.stepVals (c.withCor k) = Ctx.stepVals c := by
  delta Ctx.stepVals
  try simp only [preVals_cor, reshareVals_cor, shapeOn_cor, wires_cor]
  all_goals rfl

theorem modeOn_cor : Ctx.modeOn (c.withCor k) = Ctx.modeOn c := by
  delta Ctx.modeOn
  try simp only [mode_cor, shapeOn_cor]
  all_goals rfl

theorem chkOn_cor : Ctx.chkOn (c.withCor k) = Ctx.chkOn c := by
  delta Ctx.chkOn
  try simp only [chkPoint_cor, shapeOn_cor, wires_cor, stepVals_cor]
  all_goals rfl

theorem checkOn_cor : Ctx.checkOn (c.withCor k) = Ctx.checkOn c := by
  delta Ctx.checkOn
  try simp only [mkCheck_cor, shapeOn_cor, wires_cor, chkOn_cor]
  all_goals rfl

theorem colsOn_cor : Ctx.colsOn (c.withCor k) = Ctx.colsOn c := by
  delta Ctx.colsOn
  try simp only [mulCols_cor, shapes_cor, wires_cor, stepVals_cor]
  all_goals rfl

theorem masksOn_cor : Ctx.masksOn (c.withCor k) = Ctx.masksOn c := by
  delta Ctx.masksOn
  try simp only [mulMasks_cor, shapes_cor, wires_cor]
  all_goals rfl

theorem endsOn_cor : Ctx.endsOn (c.withCor k) = Ctx.endsOn c := by
  delta Ctx.endsOn
  try simp only [chkEnds_cor, endVals_cor, shapes_cor, shapeOn_cor, wires_cor]
  all_goals rfl

theorem giveVals_cor : Ctx.giveVals (c.withCor k) = Ctx.giveVals c := by
  delta Ctx.giveVals
  try simp only [newShare_cor, shareWires_cor, shapeOn_cor, wires_cor]
  all_goals rfl

theorem onDeg_cor : Ctx.onDeg (c.withCor k) = Ctx.onDeg c := by
  rfl

theorem atZero_cor : Ctx.atZero (c.withCor k) = Ctx.atZero c := by
  rfl

theorem atPosition_cor : Ctx.atPosition (c.withCor k) = Ctx.atPosition c := by
  rfl

theorem current_cor : Ctx.current (c.withCor k) = Ctx.current c := by
  rfl

theorem live_cor : Ctx.live (c.withCor k) = Ctx.live c := by
  delta Ctx.live
  try simp only [current_cor]
  all_goals rfl

theorem myPt_cor : Ctx.myPt (c.withCor k) = Ctx.myPt c := by
  delta Ctx.myPt
  try simp only [layout_cor]
  all_goals rfl

theorem preSteps_cor : Ctx.preSteps (c.withCor k) = Ctx.preSteps c := by
  rfl

theorem liveAttempts_cor : Ctx.liveAttempts (c.withCor k) = Ctx.liveAttempts c := by
  delta Ctx.liveAttempts
  try simp only [live_cor, preSteps_cor]
  all_goals rfl

theorem attemptSetOf_cor : Ctx.attemptSetOf (c.withCor k) = Ctx.attemptSetOf c := by
  rfl

theorem attemptSetAttempts_cor : Ctx.attemptSetAttempts (c.withCor k) = Ctx.attemptSetAttempts c := by
  delta Ctx.attemptSetAttempts
  try simp only [attemptSetOf_cor]
  all_goals rfl

theorem voided_cor : Ctx.voided (c.withCor k) = Ctx.voided c := by
  rfl

theorem accepted_cor : Ctx.accepted (c.withCor k) = Ctx.accepted c := by
  delta Ctx.accepted
  try simp only [voided_cor]
  all_goals rfl

theorem picked_cor : Ctx.picked (c.withCor k) = Ctx.picked c := by
  delta Ctx.picked
  try simp only [attemptSetOf_cor, attemptSetAttempts_cor, accepted_cor]
  all_goals rfl

theorem attemptResult_cor : Ctx.attemptResult (c.withCor k) = Ctx.attemptResult c := by
  rfl

theorem testReads_cor : Ctx.testReads (c.withCor k) = Ctx.testReads c := by
  delta Ctx.testReads
  try simp only [voided_cor]
  all_goals rfl

theorem settleReads_cor : Ctx.settleReads (c.withCor k) = Ctx.settleReads c := by
  delta Ctx.settleReads
  try simp only [picked_cor, testReads_cor]
  all_goals rfl

theorem attemptSetSigns_cor : Ctx.attemptSetSigns (c.withCor k) = Ctx.attemptSetSigns c := by
  delta Ctx.attemptSetSigns
  try simp only [attemptSetAttempts_cor, picked_cor, attemptResult_cor]
  all_goals rfl

theorem serves_cor : Ctx.serves (c.withCor k) = Ctx.serves c := by
  delta Ctx.serves
  try simp only [attemptSetSigns_cor]
  all_goals rfl

theorem looseAttempt_cor : Ctx.looseAttempt (c.withCor k) = Ctx.looseAttempt c := by
  delta Ctx.looseAttempt
  try simp only [live_cor, preSteps_cor]
  all_goals rfl

theorem runsAttempt_cor : Ctx.runsAttempt (c.withCor k) = Ctx.runsAttempt c := by
  delta Ctx.runsAttempt
  try simp only [voided_cor, picked_cor, looseAttempt_cor]
  all_goals rfl

theorem pickReads_cor : Ctx.pickReads (c.withCor k) = Ctx.pickReads c := by
  delta Ctx.pickReads
  try simp only [attemptSetOf_cor, attemptSetAttempts_cor, testReads_cor]
  all_goals rfl

theorem earlierReads_cor : Ctx.earlierReads (c.withCor k) = Ctx.earlierReads c := by
  delta Ctx.earlierReads
  try simp only [attemptSetOf_cor, settleReads_cor]
  all_goals rfl

theorem needList_cor : Ctx.needList (c.withCor k) = Ctx.needList c := by
  delta Ctx.needList
  try simp only [preSteps_cor, liveAttempts_cor, attemptSetOf_cor, testReads_cor, pickReads_cor, earlierReads_cor]
  all_goals rfl

theorem servedBy_cor : Ctx.servedBy (c.withCor k) = Ctx.servedBy c := by
  delta Ctx.servedBy
  try simp only [maxAttemptSets_cor, liveAttempts_cor, attemptSetOf_cor, serves_cor, runsAttempt_cor]
  all_goals rfl

theorem needs_cor : Ctx.needs (c.withCor k) = Ctx.needs c := by
  delta Ctx.needs
  try simp only [needList_cor, servedBy_cor]
  all_goals rfl

theorem padAt_cor : Ctx.padAt (c.withCor k) = Ctx.padAt c := by
  rfl

theorem partVals_cor : Ctx.partVals (c.withCor k) = Ctx.partVals c := by
  delta Ctx.partVals
  try simp only [padAt_cor]
  all_goals rfl

theorem shareFor_cor : Ctx.shareFor (c.withCor k) = Ctx.shareFor c := by
  delta Ctx.shareFor
  try simp only [readShare_cor, sharePass_cor]
  all_goals rfl

theorem aboveMark_cor : Ctx.aboveMark (c.withCor k) = Ctx.aboveMark c := by
  rfl

theorem actJoin_cor : Ctx.actJoin (c.withCor k) = Ctx.actJoin c := by
  delta Ctx.actJoin
  try simp only [current_cor, shareFor_cor, aboveMark_cor]
  all_goals rfl

theorem actEcho_cor : Ctx.actEcho (c.withCor k) = Ctx.actEcho c := by
  delta Ctx.actEcho
  try simp only [live_cor]
  all_goals rfl

theorem actHold_cor : Ctx.actHold (c.withCor k) = Ctx.actHold c := by
  delta Ctx.actHold
  try simp only [live_cor]
  all_goals rfl

theorem actSend_cor : Ctx.actSend (c.withCor k) = Ctx.actSend c := by
  delta Ctx.actSend
  try simp only [live_cor]
  all_goals rfl

theorem prevFor_cor : Ctx.prevFor (c.withCor k) = Ctx.prevFor c := by
  delta Ctx.prevFor
  try simp only [shapes_cor]
  all_goals rfl

theorem dealsFor_cor : Ctx.dealsFor (c.withCor k) = Ctx.dealsFor c := by
  delta Ctx.dealsFor
  try simp only [shapes_cor]
  all_goals rfl

theorem pubFor_cor : Ctx.pubFor (c.withCor k) = Ctx.pubFor c := by
  delta Ctx.pubFor
  try simp only [shapes_cor, needs_cor, dealsFor_cor]
  all_goals rfl

theorem hasStep_cor : Ctx.hasStep (c.withCor k) = Ctx.hasStep c := by
  delta Ctx.hasStep
  try simp only [steps_cor, shapeOn_cor]
  all_goals rfl

theorem runsOn_cor : Ctx.runsOn (c.withCor k) = Ctx.runsOn c := by
  delta Ctx.runsOn
  try simp only [shapeOn_cor]
  all_goals rfl

theorem gate_cor : Ctx.gate (c.withCor k) = Ctx.gate c := by
  delta Ctx.gate
  try simp only [modeOn_cor, pubFor_cor, hasStep_cor, runsOn_cor]
  all_goals rfl

theorem stepPt_cor : Ctx.stepPt (c.withCor k) = Ctx.stepPt c := by
  delta Ctx.stepPt
  try simp only [shapes_cor, wire_cor, myPt_cor]
  all_goals rfl

theorem onHeld_cor : Ctx.onHeld (c.withCor k) = Ctx.onHeld c := by
  delta Ctx.onHeld
  try simp only [prevFor_cor]
  all_goals rfl

theorem asDealer_cor : Ctx.asDealer (c.withCor k) = fun F => (Ctx.asDealer c F).withCor k := by
  funext F
  delta Ctx.asDealer
  split_ifs <;> rfl

theorem actDeal_cor : Ctx.actDeal (c.withCor k) = Ctx.actDeal c := by
  delta Ctx.actDeal
  try simp only [layout_cor, dealPt_cor, mkItem_cor, mkHeader_cor, live_cor, prevFor_cor, asDealer_cor]
  all_goals rfl

theorem goodFacts_cor : Ctx.goodFacts (c.withCor k) = Ctx.goodFacts c := by
  delta Ctx.goodFacts
  try simp only [layout_cor, ptFrom_cor]
  all_goals rfl

theorem actGood_cor : Ctx.actGood (c.withCor k) = Ctx.actGood c := by
  delta Ctx.actGood
  try simp only [passLoose_cor, live_cor, onHeld_cor, goodFacts_cor]
  all_goals rfl

theorem actState_cor : Ctx.actState (c.withCor k) = Ctx.actState c := by
  delta Ctx.actState
  try simp only [live_cor]
  all_goals rfl

theorem actAsk_cor : Ctx.actAsk (c.withCor k) = Ctx.actAsk c := by
  delta Ctx.actAsk
  try simp only [live_cor]
  all_goals rfl

theorem actAnswer_cor : Ctx.actAnswer (c.withCor k) = Ctx.actAnswer c := by
  delta Ctx.actAnswer
  try simp only [live_cor]
  all_goals rfl

theorem actForward_cor : Ctx.actForward (c.withCor k) = Ctx.actForward c := by
  delta Ctx.actForward
  try simp only [leafOk_cor, live_cor]
  all_goals rfl

theorem testHere_cor : Ctx.testHere (c.withCor k) = Ctx.testHere c := by
  delta Ctx.testHere
  try simp only [rebuilds_cor, onHeld_cor]
  all_goals rfl

theorem actRebuild_cor : Ctx.actRebuild (c.withCor k) = Ctx.actRebuild c := by
  delta Ctx.actRebuild
  try simp only [leavesOk_cor, keyFrom_cor, itemFrom_cor, live_cor, prevFor_cor, goodFacts_cor, testHere_cor]
  all_goals rfl

theorem actConfirm_cor : Ctx.actConfirm (c.withCor k) = Ctx.actConfirm c := by
  delta Ctx.actConfirm
  try simp only [leavesOk_cor, live_cor, prevFor_cor, testHere_cor]
  all_goals rfl

theorem helpFrom_cor : Ctx.helpFrom (c.withCor k) = Ctx.helpFrom c := by
  delta Ctx.helpFrom
  try simp only [pass_cor]
  all_goals rfl

theorem actHelped_cor : Ctx.actHelped (c.withCor k) = Ctx.actHelped c := by
  delta Ctx.actHelped
  try simp only [layout_cor, ptFrom_cor, live_cor, onHeld_cor, helpFrom_cor]
  all_goals rfl

theorem actDealing_cor : Ctx.actDealing (c.withCor k) = Ctx.actDealing c := by
  delta Ctx.actDealing
  try simp only [actDeal_cor, actGood_cor, actState_cor, actAsk_cor, actAnswer_cor, actForward_cor, actRebuild_cor, actConfirm_cor, actHelped_cor]
  all_goals rfl

theorem actToKings_cor : Ctx.actToKings (c.withCor k) = Ctx.actToKings c := by
  delta Ctx.actToKings
  try simp only [stepVals_cor, modeOn_cor, live_cor, gate_cor, stepPt_cor]
  all_goals rfl

theorem planLen_cor : Ctx.planLen (c.withCor k) = Ctx.planLen c := by
  delta Ctx.planLen
  try simp only [stepVals_cor, myPt_cor]
  all_goals rfl

theorem looseLengths_cor : Ctx.looseLengths (c.withCor k) = Ctx.looseLengths c := by
  delta Ctx.looseLengths
  try simp only [planLen_cor]
  all_goals rfl

theorem decodes_cor : Ctx.decodes (c.withCor k) = Ctx.decodes c := by
  delta Ctx.decodes
  try simp only [onDeg_cor, looseLengths_cor]
  all_goals rfl

theorem actKing_cor : Ctx.actKing (c.withCor k) = Ctx.actKing c := by
  delta Ctx.actKing
  try simp only [atZero_cor, live_cor, decodes_cor]
  all_goals rfl

theorem actOpened_cor : Ctx.actOpened (c.withCor k) = Ctx.actOpened c := by
  delta Ctx.actOpened
  try simp only [live_cor]
  all_goals rfl

theorem actShowPts_cor : Ctx.actShowPts (c.withCor k) = Ctx.actShowPts c := by
  delta Ctx.actShowPts
  try simp only [stepVals_cor, modeOn_cor, live_cor, gate_cor, stepPt_cor]
  all_goals rfl

theorem actShowDec_cor : Ctx.actShowDec (c.withCor k) = Ctx.actShowDec c := by
  delta Ctx.actShowDec
  try simp only [atZero_cor, live_cor, decodes_cor]
  all_goals rfl

theorem listLen_cor : Ctx.listLen (c.withCor k) = Ctx.listLen c := by
  delta Ctx.listLen
  try simp only [stepVals_cor, myPt_cor]
  all_goals rfl

theorem actPart_cor : Ctx.actPart (c.withCor k) = Ctx.actPart c := by
  delta Ctx.actPart
  try simp only [stepVals_cor, modeOn_cor, live_cor, myPt_cor, partVals_cor, gate_cor]
  all_goals rfl

theorem mulOn_cor : Ctx.mulOn (c.withCor k) = Ctx.mulOn c := by
  delta Ctx.mulOn
  try simp only [modeOn_cor, gate_cor, listLen_cor]
  all_goals rfl

theorem actKingSum_cor : Ctx.actKingSum (c.withCor k) = Ctx.actKingSum c := by
  delta Ctx.actKingSum
  try simp only [live_cor, listLen_cor, mulOn_cor]
  all_goals rfl

theorem actDigestEcho_cor : Ctx.actDigestEcho (c.withCor k) = Ctx.actDigestEcho c := by
  delta Ctx.actDigestEcho
  try simp only [live_cor, listLen_cor, mulOn_cor]
  all_goals rfl

theorem actDigestHold_cor : Ctx.actDigestHold (c.withCor k) = Ctx.actDigestHold c := by
  delta Ctx.actDigestHold
  try simp only [live_cor]
  all_goals rfl

theorem actCheck_cor : Ctx.actCheck (c.withCor k) = Ctx.actCheck c := by
  delta Ctx.actCheck
  try simp only [mkCheck_cor, shapeOn_cor, wires_cor, stepVals_cor, chkOn_cor, checkOn_cor, live_cor, myPt_cor, mulOn_cor]
  all_goals rfl

theorem actTake_cor : Ctx.actTake (c.withCor k) = Ctx.actTake c := by
  delta Ctx.actTake
  try simp only [shapeOn_cor, onDeg_cor, atZero_cor, live_cor, mulOn_cor]
  all_goals rfl

theorem actFallback_cor : Ctx.actFallback (c.withCor k) = Ctx.actFallback c := by
  delta Ctx.actFallback
  try simp only [live_cor]
  all_goals rfl

theorem proofForm_cor : Ctx.proofForm (c.withCor k) = Ctx.proofForm c := by
  delta Ctx.proofForm
  try simp only [shapeOn_cor]
  all_goals rfl

theorem actProofEcho_cor : Ctx.actProofEcho (c.withCor k) = Ctx.actProofEcho c := by
  delta Ctx.actProofEcho
  try simp only [live_cor, mulOn_cor, proofForm_cor]
  all_goals rfl

theorem actProofHold_cor : Ctx.actProofHold (c.withCor k) = Ctx.actProofHold c := by
  delta Ctx.actProofHold
  try simp only [live_cor]
  all_goals rfl

theorem actEndsShow_cor : Ctx.actEndsShow (c.withCor k) = Ctx.actEndsShow c := by
  delta Ctx.actEndsShow
  try simp only [endsOn_cor, live_cor, myPt_cor, mulOn_cor]
  all_goals rfl

theorem actEndsDec_cor : Ctx.actEndsDec (c.withCor k) = Ctx.actEndsDec c := by
  delta Ctx.actEndsDec
  try simp only [atPosition_cor, live_cor, decodes_cor]
  all_goals rfl

theorem zerosFromNu_cor : Ctx.zerosFromNu (c.withCor k) = (Ctx.zerosFromNu c).withCor k := rfl

theorem actMulSend_cor : Ctx.actMulSend (c.withCor k) = Ctx.actMulSend c := by
  delta Ctx.actMulSend
  try simp only [mulCols_cor, mkProof_cor, shapes_cor, wires_cor, stepVals_cor, colsOn_cor, masksOn_cor, live_cor, myPt_cor, gate_cor, zerosFromNu_cor]
  all_goals rfl

theorem takeVec_cor : Ctx.takeVec (c.withCor k) = Ctx.takeVec c := by
  rfl

theorem actMulKing_cor : Ctx.actMulKing (c.withCor k) = Ctx.actMulKing c := by
  delta Ctx.actMulKing
  try simp only [live_cor, mulOn_cor, takeVec_cor]
  all_goals rfl

theorem actCalc_cor : Ctx.actCalc (c.withCor k) = Ctx.actCalc c := by
  delta Ctx.actCalc
  try simp only [actToKings_cor, actKing_cor, actOpened_cor, actShowPts_cor, actShowDec_cor, actPart_cor, actKingSum_cor, actDigestEcho_cor, actDigestHold_cor, actCheck_cor, actTake_cor, actFallback_cor, actProofEcho_cor, actProofHold_cor, actEndsShow_cor, actEndsDec_cor, actMulSend_cor, actMulKing_cor]
  all_goals rfl

theorem outcome_cor : Ctx.outcome (c.withCor k) = Ctx.outcome c := by
  delta Ctx.outcome
  try simp only [shapeOn_cor, attemptResult_cor]
  all_goals rfl

theorem actResult_cor : Ctx.actResult (c.withCor k) = Ctx.actResult c := by
  delta Ctx.actResult
  try simp only [live_cor, outcome_cor]
  all_goals rfl

theorem actAttempt_cor : Ctx.actAttempt (c.withCor k) = Ctx.actAttempt c := by
  delta Ctx.actAttempt
  try simp only [actResult_cor]
  all_goals rfl

theorem actGive_cor : Ctx.actGive (c.withCor k) = Ctx.actGive c := by
  delta Ctx.actGive
  try simp only [giveVals_cor, live_cor, gate_cor, stepPt_cor]
  all_goals rfl

theorem takeGive_cor : Ctx.takeGive (c.withCor k) = Ctx.takeGive c := by
  delta Ctx.takeGive
  try simp only [current_cor]
  all_goals rfl

theorem actDecode_cor : Ctx.actDecode (c.withCor k) = Ctx.actDecode c := by
  delta Ctx.actDecode
  try simp only [onDeg_cor, atZero_cor]
  all_goals rfl

theorem actAck_cor : Ctx.actAck (c.withCor k) = Ctx.actAck c := by
  delta Ctx.actAck
  try simp only [encryptShare_cor]
  all_goals rfl

theorem actShow_cor : Ctx.actEndorse (c.withCor k) = Ctx.actEndorse c := by
  delta Ctx.actEndorse
  try simp only [mkOut_cor, live_cor]
  all_goals rfl

theorem actOut_cor : Ctx.actOut (c.withCor k) = Ctx.actOut c := by
  delta Ctx.actOut
  try simp only [actGive_cor, actDecode_cor, actAck_cor, actShow_cor]
  all_goals rfl

theorem act_cor : Ctx.act (c.withCor k) = Ctx.act c := by
  delta Ctx.act
  try simp only [actJoin_cor, actEcho_cor, actHold_cor, actSend_cor, actDealing_cor, actCalc_cor, actAttempt_cor, actOut_cor]
  all_goals rfl

theorem takeFrame_cor : Ctx.takeFrame (c.withCor k) = Ctx.takeFrame c := by
  delta Ctx.takeFrame
  try simp only [live_cor]
  all_goals rfl

theorem take_cor : Ctx.take (c.withCor k) = Ctx.take c := by
  delta Ctx.take
  try simp only [takeGive_cor, takeFrame_cor]
  all_goals rfl

theorem passers_cor : Ctx.passers (c.withCor k) = Ctx.passers c := by
  delta Ctx.passers
  try simp only [rebuilds_cor]
  all_goals rfl

theorem boundKey_cor : Ctx.boundKey (c.withCor k) = Ctx.boundKey c := by
  delta Ctx.boundKey
  try simp only [keyFrom_cor]
  all_goals rfl

theorem boundPt_cor : Ctx.boundPt (c.withCor k) = Ctx.boundPt c := by
  delta Ctx.boundPt
  try simp only [ptFrom_cor, itemFrom_cor, boundKey_cor]
  all_goals rfl

theorem truePt_cor : Ctx.truePt (c.withCor k) = Ctx.truePt c := by
  delta Ctx.truePt
  try simp only [take_cor, passers_cor, boundPt_cor]
  all_goals rfl

theorem Lucky_cor : Ctx.Lucky (c.withCor k) = Ctx.Lucky c := by
  delta Ctx.Lucky
  try simp only [layout_cor, Claims_cor, passers_cor, boundPt_cor, truePt_cor]
  all_goals rfl

end Corrupt

end Gyre.Async
