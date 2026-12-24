import Gyre.Async.Proof.Digests.CalcFacts
set_option linter.unusedSectionVars false
namespace Gyre.Async.Rename.Calc
open Gyre.Async.Rename.Mv
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
  {m : Mv K A P} {c' : Ctx K A P} {x : Proc P A} (R : Rel m c') (s : Sid P A) (st : Step)
include R
theorem toKings_key  :
    c'.actToKings .none (m.proc x) s st = (m.c.actToKings .none x s st).map (m.res x.party) := by
  simp only [Ctx.actToKings, live_proc x R, gate_key R, Ctx.stepPt_none]
  cases m.c.live x s with
  | none => rfl
  | some y =>
    cases m.c.gate .none x s st 1 with
    | none => rfl
    | some pub =>
      simp only [Option.bind_some, Option.map_some, map_when, res_facts, List.map_cons, stepVals_myPt R, modeOn_key R, usedStep_proc]
      by_cases h1 : m.c.stepVals .none s pub st (m.c.myPt x s) = []
      · simp only [h1, if_true, List.map_cons, List.map_nil]; rfl
      · simp only [h1, if_false, all_toKing]; rfl
theorem king_key (js n) :
    c'.actKing .none (m.proc x) s st js n = (m.c.actKing .none x s st js n).map (m.res x.party) := by
  simp only [Ctx.actKing, live_proc x R, usedStep_proc, has_king, decodes_key R, atZero_eq R, vecOf_proc]
  cases m.c.live x s with
  | none => rfl
  | some y =>
    simp only [Option.bind_some, map_when, res_facts, List.map_cons, all_fromKing]
    rfl
theorem opened_key (run js cols) :
    c'.actOpened .none (m.proc x) s st run js cols = (m.c.actOpened .none x s st run js cols).map (m.res x.party) := by
  simp only [Ctx.actOpened, live_proc x R, usedStep_proc, openedAt_proc, vecOf_proc]
  cases m.c.live x s with
  | none => rfl
  | some y =>
    simp only [Option.bind_some, map_when]
    rfl
theorem showPts_key  :
    c'.actShowPts .none (m.proc x) s st = (m.c.actShowPts .none x s st).map (m.res x.party) := by
  simp only [Ctx.actShowPts, live_proc x R, gate_key R, Ctx.stepPt_none]
  cases m.c.live x s with
  | none => rfl
  | some y =>
    cases m.c.gate .none x s st 1 with
    | none => rfl
    | some pub =>
      simp only [Option.bind_some, Option.map_some, map_when, res_facts, List.map_cons, stepVals_myPt R, modeOn_key R, usedStep_proc]
      by_cases h1 : m.c.stepVals .none s pub st (m.c.myPt x s) = []
      · simp only [h1, if_true, List.map_cons, List.map_nil]; rfl
      · simp only [h1, if_false, all_shown]; rfl
theorem showDec_key (js n) :
    c'.actShowDec .none (m.proc x) s st js n = (m.c.actShowDec .none x s st js n).map (m.res x.party) := by
  simp only [Ctx.actShowDec, live_proc x R, usedStep_proc, openedAt_proc, decodes_key R, atZero_eq R, vecOf_proc]
  cases m.c.live x s with
  | none => rfl
  | some y =>
    simp only [Option.bind_some, map_when]
    rfl
theorem kingSum_key  :
    c'.actKingSum .none (m.proc x) s st = (m.c.actKingSum .none x s st).map (m.res x.party) := by
  simp only [Ctx.actKingSum, live_proc x R, mulOn_key R]
  cases m.c.live x s with
  | none => rfl
  | some y =>
    cases m.c.mulOn .none x s st 1 with
    | none => rfl
    | some pub =>
      simp only [Option.bind_some, Option.map_some, map_when, res_facts, List.map_cons, dealersOn_key, listLen_key R, has_king,
        hasVecs_proc, vecOf_proc, all_sums]
      rfl
theorem digestEcho_key  :
    c'.actDigestEcho .none (m.proc x) s st = (m.c.actDigestEcho .none x s st).map (m.res x.party) := by
  simp only [Ctx.actDigestEcho, live_proc x R, mulOn_key R]
  cases m.c.live x s with
  | none => rfl
  | some y =>
    cases m.c.mulOn .none x s st 1 with
    | none => rfl
    | some pub =>
      simp only [Option.bind_some, Option.map_some, map_when, res_facts, List.map_cons, dealersOn_key, listLen_key R,
        hasVecs_proc, vecOf_proc, all_digest, echoedDigest_proc, Option.isNone_map, pub_deal]
      rfl
theorem digestHold_key  :
    c'.actDigestHold .none (m.proc x) s st = (m.c.actDigestHold .none x s st).map (m.res x.party) := by
  simp only [Ctx.actDigestHold, live_proc x R, echoedDigest_proc, heldDigest_proc, off, Bool.false_eq_true, if_false]
  cases m.c.live x s with
  | none => rfl
  | some y =>
    cases x.echoedDigest s st with
    | none => rfl
    | some dg =>
      simp only [Option.bind_some, Option.map_some, map_when, has_digest, Option.isNone_map]
      rfl
theorem check_key  :
    c'.actCheck .none (m.proc x) s st = (m.c.actCheck .none x s st).map (m.res x.party) := by
  simp only [Ctx.actCheck, live_proc x R, mulOn_key R, heldDigest_proc, provedIn_proc, off, Bool.false_eq_true, if_false]
  cases m.c.live x s with
  | none => rfl
  | some y =>
    cases m.c.mulOn .none x s st 1 with
    | none => rfl
    | some pub =>
      cases x.heldDigest s st with
      | none => rfl
      | some dg =>
        simp only [Option.bind_some, Option.map_some, map_when, res_facts, List.map_cons, checkOn_key R, all_check]
        rfl
omit st in
theorem fallback_key  :
    c'.actFallback (m.proc x) s = (m.c.actFallback x s).map (m.res x.party) := by
  simp only [Ctx.actFallback, live_proc x R, has_fell]
  cases m.c.live x s with
  | none => rfl
  | some y =>
    simp only [Option.bind_some, map_when]
    rfl
theorem proofForm_key (y : Pub P A) (run) (pf : Proof P A) :
    c'.proofForm .none (m.proc x) s (m.pub y) st run (onProof m.leaf pf) = m.c.proofForm .none x s y st run pf := by
  have e : (onProof m.leaf pf).dg = none ↔ pf.dg = none := Option.map_eq_none_iff
  simp only [Ctx.proofForm, shapeOn_key R, heldDigest_proc, Option.any_map, dg_iff, e, onProof_hashes, onProof_ts]
  congr
theorem proofEcho_key (run j) :
    c'.actProofEcho .none (m.proc x) s st run j = (m.c.actProofEcho .none x s st run j).map (m.res x.party) := by
  simp only [Ctx.actProofEcho, live_proc x R, mulOn_key R, firstProof_proc]
  rw [any_proc fun y => by cases y <;> rfl]
  cases m.c.live x s with
  | none => rfl
  | some y =>
    cases m.c.mulOn .none x s st run with
    | none => rfl
    | some pub =>
      cases x.firstProof s st run j with
      | none => rfl
      | some pf =>
        simp only [Option.bind_some, Option.map_some, map_when, res_facts, List.map_cons, proofForm_key R, all_proofEcho]
        rfl
theorem proofHold_key (run j) :
    c'.actProofHold .none (m.proc x) s st run j = (m.c.actProofHold .none x s st run j).map (m.res x.party) := by
  simp only [Ctx.actProofHold, live_proc x R, firstProof_proc, heldProof_proc]
  cases m.c.live x s with
  | none => rfl
  | some y =>
    cases x.firstProof s st run j with
    | none => rfl
    | some pf =>
      simp only [Option.bind_some, Option.map_some, map_when, has_echoed, has_echo, echoesPart_proc, Option.isNone_map]
      rfl
theorem endsShow_key (run j) :
    c'.actEndsShow .none (m.proc x) s st run j = (m.c.actEndsShow .none x s st run j).map (m.res x.party) := by
  simp only [Ctx.actEndsShow, live_proc x R, mulOn_key R, heldProof_proc, off, Bool.false_eq_true, if_false]
  rw [any_proc fun y => by cases y <;> rfl]
  cases m.c.live x s with
  | none => rfl
  | some y =>
    cases m.c.mulOn .none x s st run with
    | none => rfl
    | some pub =>
      cases x.heldProof s st run j with
      | none => rfl
      | some pf =>
        simp only [Option.bind_some, Option.map_some, map_when, res_facts, List.map_cons, endsOn_key R, all_ends]
        rfl
theorem endsDec_key (run j js) :
    c'.actEndsDec .none (m.proc x) s st run j js = (m.c.actEndsDec .none x s st run j js).map (m.res x.party) := by
  simp only [Ctx.actEndsDec, live_proc x R, usedStep_proc, endsAt_proc, decodes_key R, atPosition_eq R, vecOf_proc]
  cases m.c.live x s with
  | none => rfl
  | some y =>
    simp only [Option.bind_some, map_when]
    rfl
theorem mulSend_key (salts) :
    c'.actMulSend .none (m.proc x) s st salts = (m.c.actMulSend .none x s st salts).map (m.res x.party) := by
  simp only [Ctx.actMulSend, live_proc x R, gate_key R, off, Bool.false_eq_true, if_false, has_fell, provedIn_proc,
    openedAt_proc]
  cases m.c.live x s with
  | none => rfl
  | some y =>
    cases m.c.gate .none x s st 2 with
    | none => rfl
    | some pub =>
      simp only [Option.bind_some, Option.map_some, map_when, res_facts, List.map_cons, List.map_nil, stepVals_myPt R, colsOn_key R, masksOn_key R, wires_myPt R, mkProof_key R, pub_deals, shapes_key R,
        apply_ite (List.map (m.fact x.party)), List.map_append, all_mulVec, all_proof]
      rfl
omit R st in
theorem mapM_move {β γ : Type} (g : β → γ) {f : ℕ → Option β} {f' : ℕ → Option γ} (h : ∀ j, f' j = (f j).map g)
    (js : List ℕ) : (js.mapM fun j => (f' j).map fun z => (j, z)) =
      (js.mapM fun j => (f j).map fun z => (j, z)).map (List.map fun z => (z.1, g z.2)) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [List.mapM_cons, ih, h j]
    cases f j with
    | none => rfl
    | some a => cases (js.mapM fun j => (f j).map fun z => (j, z)) <;> rfl
omit R st in
theorem lookup_move3 {β γ δ : Type} (g : β → γ) (zs : List (ℕ × β × δ)) (j : ℕ) :
    (zs.map fun z => (z.1, g z.2.1, z.2.2)).lookup j = (zs.lookup j).map fun w => (g w.1, w.2) := by
  induction zs with
  | nil => rfl
  | cons z zs ih => simp only [List.map_cons, List.lookup, ih]; split <;> rfl
omit R st in
theorem lookup_move {β γ : Type} (g : β → γ) (zs : List (ℕ × β)) (j : ℕ) :
    (zs.map fun z => (z.1, g z.2)).lookup j = (zs.lookup j).map g := by
  induction zs with
  | nil => rfl
  | cons z zs ih => simp only [List.map_cons, List.lookup, ih]; split <;> rfl
theorem take_key (js) :
    c'.actTake .none (m.proc x) s st js = (m.c.actTake .none x s st js).map (m.res x.party) := by
  simp only [Ctx.actTake, live_proc x R, mulOn_key R, heldDigest_proc, openedAt_proc, Ctx.weighed, off, Bool.false_eq_true,
    if_false, onDeg_eq R, atZero_eq R]
  cases m.c.live x s with
  | none => rfl
  | some y =>
    cases m.c.mulOn .none x s st 1 with
    | none => rfl
    | some pub =>
      cases x.heldDigest s st with
      | none => rfl
      | some dg =>
        simp only [Option.bind_some, Option.map_some, shapeOn_key R]
        rw [mapM_move (onProof m.leaf) fun j => checkOf_proc _ dg]
        generalize (List.mapM _ js : Option (List (ℕ × Proof P A))) = o
        cases o with
        | none => rfl
        | some zs =>
          simp only [Option.bind_some, Option.map_some, map_when, res_facts, List.map_cons, List.map_map, lookup_move,
            Option.map_map, R.digestW]
          rfl
theorem takeVec_key (k) (D : List (Stmts P A)) (n j) : c'.takeVec .none (m.proc x) s st k (D.map (onSts m.leaf)) n j =
    (m.c.takeVec .none x s st k D n j).map fun z => (onProof m.leaf z.1, z.2) := by
  simp only [Ctx.takeVec, frame_proc, stands_proc, R.weight]
  cases x.frame s j (12, some st, 2, 0) with
  | none => rfl
  | some y =>
    cases y <;> try rfl
    cases Ctx.stands .none x s st 2 j with
    | none => rfl
    | some pf =>
      simp only [Option.bind_some, Option.map_some, map_when]
      rfl
theorem mulKing_key (js n) :
    c'.actMulKing .none (m.proc x) s st js n = (m.c.actMulKing .none x s st js n).map (m.res x.party) := by
  simp only [Ctx.actMulKing, live_proc x R, mulOn_key R, has_king, I_eq R]
  cases m.c.live x s with
  | none => rfl
  | some y =>
    cases m.c.mulOn .none x s st 2 with
    | none => rfl
    | some pub =>
      simp only [Option.bind_some, Option.map_some, pub_deals]
      rw [mapM_move (fun z : Proof P A × List A => (onProof m.leaf z.1, z.2)) fun j => takeVec_key R s st _ _ n j]
      generalize (List.mapM _ js : Option (List (ℕ × Proof P A × List A))) = o
      cases o with
      | none => rfl
      | some zs =>
        simp only [Option.bind_some, Option.map_some, map_when, res_facts, List.map_cons, List.map_append, List.map_map,
          lookup_move3, Option.map_map, all_fromKing, Function.comp_def]
        rfl
end Gyre.Async.Rename.Calc
