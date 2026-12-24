import Gyre.Async.Quantum.Proof.Hashed.KeepFacts
set_option linter.unusedSectionVars false
namespace Gyre.Async.Hashed.Keep
open Gyre.Async Function Gyre.Async.Hashed.Opn
open Gyre.Async.Rename (withCalls)
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P] {O : Opn P A}
  {c c' : Ctx K A P} {x : Proc P A} [Inj O] (R : O.Rel c c') (s : Sid P A) (st : Step)
include R
theorem toKings_key  :
    c'.actToKings .none (O.proc x) s st = (c.actToKings .none x s st).map (O.res x.party) := by
  simp only [Ctx.actToKings, live_proc x c c', gate_proc R, Ctx.stepPt_none]
  cases c.live x s with
  | none => rfl
  | some y =>
    cases c.gate .none x s st 1 with
    | none => rfl
    | some pub =>
      simp only [Option.bind_some, Option.map_some, map_when, res_facts, List.map_cons, stepVals_myPt R, modeOn_pub R, usedStep_proc]
      by_cases h1 : c.stepVals .none s pub st (c.myPt x s) = []
      · simp only [h1, if_true, List.map_cons, List.map_nil]; rfl
      · simp only [h1, if_false, all_toKing]; rfl
theorem king_key (js n) :
    c'.actKing .none (O.proc x) s st js n = (c.actKing .none x s st js n).map (O.res x.party) := by
  simp only [Ctx.actKing, live_proc x c c', usedStep_proc, has_king, decodes_key R, atZero_eq R, vecOf_proc]
  cases c.live x s with
  | none => rfl
  | some y =>
    simp only [Option.bind_some, map_when, res_facts, List.map_cons, all_fromKing]
    rfl
theorem opened_key (run js cols) :
    c'.actOpened .none (O.proc x) s st run js cols = (c.actOpened .none x s st run js cols).map (O.res x.party) := by
  simp only [Ctx.actOpened, live_proc x c c', usedStep_proc, openedAt_proc, vecOf_proc]
  cases c.live x s with
  | none => rfl
  | some y =>
    simp only [Option.bind_some, map_when]
    rfl
theorem showPts_key  :
    c'.actShowPts .none (O.proc x) s st = (c.actShowPts .none x s st).map (O.res x.party) := by
  simp only [Ctx.actShowPts, live_proc x c c', gate_proc R, Ctx.stepPt_none]
  cases c.live x s with
  | none => rfl
  | some y =>
    cases c.gate .none x s st 1 with
    | none => rfl
    | some pub =>
      simp only [Option.bind_some, Option.map_some, map_when, res_facts, List.map_cons, stepVals_myPt R, modeOn_pub R, usedStep_proc]
      by_cases h1 : c.stepVals .none s pub st (c.myPt x s) = []
      · simp only [h1, if_true, List.map_cons, List.map_nil]; rfl
      · simp only [h1, if_false, all_shown]; rfl
theorem showDec_key (js n) :
    c'.actShowDec .none (O.proc x) s st js n = (c.actShowDec .none x s st js n).map (O.res x.party) := by
  simp only [Ctx.actShowDec, live_proc x c c', usedStep_proc, openedAt_proc, decodes_key R, atZero_eq R, vecOf_proc]
  cases c.live x s with
  | none => rfl
  | some y =>
    simp only [Option.bind_some, map_when]
    rfl
theorem kingSum_key  :
    c'.actKingSum .none (O.proc x) s st = (c.actKingSum .none x s st).map (O.res x.party) := by
  simp only [Ctx.actKingSum, live_proc x c c', mulOn_proc R]
  cases c.live x s with
  | none => rfl
  | some y =>
    cases c.mulOn .none x s st 1 with
    | none => rfl
    | some pub =>
      simp only [Option.bind_some, Option.map_some, map_when, res_facts, List.map_cons, dealersOn_pub, listLen_proc R, has_king,
        hasVecs_proc, vecOf_proc, all_sums]
      rfl
theorem digestEcho_key  :
    c'.actDigestEcho .none (O.proc x) s st = (c.actDigestEcho .none x s st).map (O.res x.party) := by
  simp only [Ctx.actDigestEcho, live_proc x c c', mulOn_proc R]
  cases c.live x s with
  | none => rfl
  | some y =>
    cases c.mulOn .none x s st 1 with
    | none => rfl
    | some pub =>
      simp only [Option.bind_some, Option.map_some, map_when, res_facts, List.map_cons, dealersOn_pub, listLen_proc R,
        hasVecs_proc, vecOf_proc, all_digest, echoedDigest_proc, Option.isNone_map, pub_deal]
      rfl
theorem digestHold_key  :
    c'.actDigestHold .none (O.proc x) s st = (c.actDigestHold .none x s st).map (O.res x.party) := by
  simp only [Ctx.actDigestHold, live_proc x c c', echoedDigest_proc, heldDigest_proc, off, Bool.false_eq_true, if_false]
  cases c.live x s with
  | none => rfl
  | some y =>
    cases x.echoedDigest s st with
    | none => rfl
    | some dg =>
      simp only [Option.bind_some, Option.map_some, map_when, has_digest, Option.isNone_map]
      rfl
theorem check_key (X : Positioned x) :
    c'.actCheck .none (O.proc x) s st = (c.actCheck .none x s st).map (O.res x.party) := by
  simp only [Ctx.actCheck, live_proc x c c', mulOn_proc R, heldDigest_proc, provedIn_proc, off, Bool.false_eq_true, if_false]
  cases hy : c.live x s with
  | none => rfl
  | some y =>
    cases c.mulOn .none x s st 1 with
    | none => rfl
    | some pub =>
      cases x.heldDigest s st with
      | none => rfl
      | some dg =>
        simp only [Option.bind_some, Option.map_some, map_when, res_facts, List.map_cons, checkOn_pub R s _ (myPt_proc R s),
          toAll_fact _ _ _ (X s y (live_joined hy))]
        rfl
omit st in
theorem fallback_key  :
    c'.actFallback (O.proc x) s = (c.actFallback x s).map (O.res x.party) := by
  simp only [Ctx.actFallback, live_proc x c c', has_fell]
  cases c.live x s with
  | none => rfl
  | some y =>
    simp only [Option.bind_some, map_when]
    rfl
theorem proofForm_key (y : Pub P A) (run j) (pf : Proof P A) :
    c'.proofForm .none (O.proc x) s (O.pub y) st run (O.pf s st run j pf) = c.proofForm .none x s y st run pf := by
  have e : (O.pf s st run j pf).dg = none ↔ pf.dg = none := Option.map_eq_none_iff
  unfold Ctx.proofForm
  split_ifs with h
  · subst h
    simp only [shapeOn_pub R, heldDigest_proc, Option.any_map, dg_iff, pf_one, pf_ts]
    congr
  · simp only [e, pf_length, pf_ts]
theorem proofEcho_key (run j) :
    c'.actProofEcho .none (O.proc x) s st run j = (c.actProofEcho .none x s st run j).map (O.res x.party) := by
  simp only [Ctx.actProofEcho, live_proc x c c', mulOn_proc R, firstProof_proc]
  rw [any_same fun y => by cases y <;> rfl]
  cases c.live x s with
  | none => rfl
  | some y =>
    cases c.mulOn .none x s st run with
    | none => rfl
    | some pub =>
      cases x.firstProof s st run j with
      | none => rfl
      | some pf =>
        simp only [Option.bind_some, Option.map_some, map_when, res_facts, List.map_cons, proofForm_key R, all_proofEcho]
        rfl
theorem proofHold_key (run j) :
    c'.actProofHold .none (O.proc x) s st run j = (c.actProofHold .none x s st run j).map (O.res x.party) := by
  simp only [Ctx.actProofHold, live_proc x c c', firstProof_proc, heldProof_proc]
  cases c.live x s with
  | none => rfl
  | some y =>
    cases x.firstProof s st run j with
    | none => rfl
    | some pf =>
      simp only [Option.bind_some, Option.map_some, map_when, has_echoed, has_echo, echoesPart_proc, Option.isNone_map]
      rfl
theorem endsShow_key (run j) :
    c'.actEndsShow .none (O.proc x) s st run j = (c.actEndsShow .none x s st run j).map (O.res x.party) := by
  simp only [Ctx.actEndsShow, live_proc x c c', mulOn_proc R, heldProof_proc, off, Bool.false_eq_true, if_false]
  rw [any_same fun y => by cases y <;> rfl]
  cases c.live x s with
  | none => rfl
  | some y =>
    cases c.mulOn .none x s st run with
    | none => rfl
    | some pub =>
      cases x.heldProof s st run j with
      | none => rfl
      | some pf =>
        simp only [Option.bind_some, Option.map_some, map_when, res_facts, List.map_cons, endsOn_pub R s _ (myPt_proc R s), all_ends]
        rfl
theorem endsDec_key (run j js) :
    c'.actEndsDec .none (O.proc x) s st run j js = (c.actEndsDec .none x s st run j js).map (O.res x.party) := by
  simp only [Ctx.actEndsDec, live_proc x c c', usedStep_proc, endsAt_proc, decodes_key R, atPosition_eq R, vecOf_proc]
  cases c.live x s with
  | none => rfl
  | some y =>
    simp only [Option.bind_some, map_when]
    rfl
theorem take_key (js) :
    c'.actTake .none (O.proc x) s st js = (c.actTake .none x s st js).map (O.res x.party) := by
  simp only [Ctx.actTake, live_proc x c c', mulOn_proc R, heldDigest_proc, openedAt_proc, Ctx.weighed, off, Bool.false_eq_true,
    if_false, onDeg_eq R, atZero_eq R]
  cases c.live x s with
  | none => rfl
  | some y =>
    cases c.mulOn .none x s st 1 with
    | none => rfl
    | some pub =>
      cases x.heldDigest s st with
      | none => rfl
      | some dg =>
        simp only [Option.bind_some, Option.map_some, shapeOn_pub R]
        rw [mapM_move (fun j => O.pf s st 1 j) fun j => checkOf_proc _ dg]
        generalize (List.mapM _ js : Option (List (ℕ × Proof P A))) = o
        cases o with
        | none => rfl
        | some zs =>
          simp only [Option.bind_some, Option.map_some, map_when, res_facts, List.map_cons, List.map_map, R.digestW,
            lookup_move (fun j => O.pf s st 1 j) (·.ts) (·.ts) fun _ _ => rfl]
          rfl
theorem part_key : c'.actPart .none (O.proc x) s st = (c.actPart .none x s st).map (O.res x.party) := by
  have e0 : c'.padAt = c.padAt := by
    funext F s st key j v z
    simp only [Ctx.padAt, R.strm]
  have e : c'.partVals = c.partVals := by
    funext F s st ds k j xs key
    simp only [Ctx.partVals, e0, I_eq R]
  simp only [Ctx.actPart, live_proc x c c', gate_proc R, usedStep_proc, has_fell, e]
  cases c.live x s with
  | none => rfl
  | some y =>
    cases c.gate .none x s st 1 with
    | none => rfl
    | some pub =>
      simp only [Option.bind_some, Option.map_some, map_when, res_facts, List.map_cons, List.map_append, stepVals_myPt R,
        modeOn_pub R, dealersOn_pub, keyHere_proc, hasKeys_proc, List.map_map]
      refine if_congr .rfl (congrArg (fun l => some ({ facts := l } : Res P A)) ?_) rfl
      congr 2
      · congr 1
        split <;> rfl
      · refine List.map_congr_left fun k _ => ?_
        rw [comp]
        split <;> rfl
      · split <;> rfl
omit s st in
theorem calc_key (X : Positioned x) {au au'} (a : Calc P A) (h : ¬ Changed (.arith a)) :
    c'.actCalc .none au' (O.proc x) a = (c.actCalc .none au x a).map (O.res x.party) := by
  cases a with
  | toKings s st => exact toKings_key R s st
  | king s st js n => exact king_key R s st js n
  | opened s st js cols => exact opened_key R s st 1 js cols
  | showPts s st => exact showPts_key R s st
  | showDec s st js n => exact showDec_key R s st js n
  | part s st => exact part_key R s st
  | kingSum s st => exact kingSum_key R s st
  | digestEcho s st => exact digestEcho_key R s st
  | digestHold s st => exact digestHold_key R s st
  | check s st => exact check_key R s st X
  | take s st js => exact take_key R s st js
  | fallback s => exact fallback_key R s
  | mulSend s st salts => exact (h trivial).elim
  | proofEcho s st run j => exact proofEcho_key R s st run j
  | proofHold s st run j => exact proofHold_key R s st run j
  | endsShow s st run j => exact endsShow_key R s st run j
  | endsDec s st run j js => exact endsDec_key R s st run j js
  | mulKing s st js n => exact (h trivial).elim
  | mulTake s st js cols => exact opened_key R s st 2 js cols
end Gyre.Async.Hashed.Keep
