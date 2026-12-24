import Gyre.Async.Quantum.Proof.Hashed.KeepProc
set_option linter.unusedSectionVars false
namespace Gyre.Async.Hashed.Keep
open Gyre.Async Function Gyre.Async.Hashed.Opn
open Gyre.Async.Rename (withCalls)
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P] {O : Opn P A}
  {c c' : Ctx K A P} {x : Proc P A}
abbrev re (c o : Ctx K A P) : Ctx K A P := { withCalls c o with dealTag := o.dealTag }
section Same
variable (R : O.Rel c c')
include R
theorem I_eq : c'.I = c.I := by rw [R.same]; rfl
theorem cor_eq : c'.cor = c.cor := by rw [R.same]; rfl
theorem nmask_eq : c'.nmask = c.nmask := by rw [R.same]; rfl
theorem cols_eq : c'.cols = c.cols := by rw [R.same]; rfl
theorem mkLeaf_eq : c'.mkLeaf = c.mkLeaf := by rw [R.same]; rfl
theorem fromSlices_eq : c'.fromSlices = c.fromSlices := by rw [R.same]; rfl
theorem circ_eq : c'.circ = c.circ := by rw [R.same]; rfl
theorem layout_eq : c'.layout = c.layout := by rw [R.same]; rfl
theorem onDeg_eq : c'.onDeg = c.onDeg := by rw [R.same]; rfl
theorem atZero_eq : c'.atZero = c.atZero := by rw [R.same]; rfl
theorem atPosition_eq : c'.atPosition = c.atPosition := by rw [R.same]; rfl
theorem attemptResult_eq : c'.attemptResult = c.attemptResult := by rw [R.same]; rfl
end Same
theorem serves_re (c o : Ctx K A P) (F s η msg L V) : ∀ k, (re c o).serves F s η msg L V k = c.serves F s η msg L V k
  | 0 => rfl
  | k + 1 => by simp only [Ctx.serves, serves_re c o F s η msg L V k]; rfl
theorem needs_re (c o : Ctx K A P) (F s η msg look st) : (re c o).needs F s η msg look st = c.needs F s η msg look st := by
  have : ∀ V, (re c o).servedBy F s η msg V st = c.servedBy F s η msg V st := fun V => by
    simp only [Ctx.servedBy, serves_re]; rfl
  simp only [Ctx.needs, this]; rfl
theorem needs_eq (R : O.Rel c c') (s η msg look st) : c'.needs .none s η msg look st = c.needs .none s η msg look st := by
  rw [R.same]; exact needs_re ..
theorem lookup_snd {β γ : Type} (g : β → γ) (i : ℕ) :
    ∀ D : List (ℕ × β), (D.map fun d => (d.1, g d.2)).lookup i = (D.lookup i).map g
  | [] => rfl
  | d :: D => by
    simp only [List.map_cons, List.lookup]
    cases i == d.1
    · exact lookup_snd g i D
    · rfl
theorem wire_map (c o : Ctx K A P) (g : Header P A → Header P A) (s ys) (Ds : List (Counted P A))
    {pt pt' : ℕ → Header P A → Val → A} (h : ∀ i H, pt' i (g H) = pt i H) :
    (re c o).wire .none s ys (Ds.map (List.map fun d => (d.1, g d.2))) pt' = c.wire .none s ys Ds pt := by
  have hg : ∀ n, (Ds.map (List.map fun d : ℕ × Header P A => (d.1, g d.2))).getD n [] =
      (Ds.getD n []).map fun d => (d.1, g d.2) := fun n => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases Ds[n]? <;> rfl
  have ha : (re c o).rowVal .none s ys (Ds.map (List.map fun d => (d.1, g d.2))) pt' = c.rowVal .none s ys Ds pt := by
    funext b r k
    simp only [Ctx.rowVal, hg, yieldOf, eta, List.length_map, List.map_map, Function.comp_def, h]
    rfl
  funext w
  cases w with
  | a b r k => rw [Values.wire_a, Values.wire_a, ha]
  | key k =>
    simp only [Ctx.wire, hg, lookup_snd, ← List.map_take, List.map_map, Function.comp_def, Option.map_map, h]
    rfl
  | pk k ps => simp only [Ctx.wire, ha, List.length_map]; rfl
variable [Inj O]
theorem gateDeal_proc (s : Sid P A) (b : ℕ) :
    Ctx.gateDeal .none (O.proc x) s b = (Ctx.gateDeal .none x s b).map (O.sts) := by
  simp only [Ctx.gateDeal, Ctx.gateDec, Faults.none, if_false, Bool.false_eq_true, heldDec_proc]
  cases x.heldDec s (.deal b) with
  | none => rfl
  | some e => cases e <;> rfl
theorem gateMsg_proc (s : Sid P A) (j : ℕ) : Ctx.gateMsg .none (O.proc x) s j = Ctx.gateMsg .none x s j := by
  simp only [Ctx.gateMsg, Ctx.gateDec, Faults.none, if_false, Bool.false_eq_true, heldDec_proc]
  cases x.heldDec s (.msg j) with
  | none => rfl
  | some e => cases e <;> rfl
theorem gateFix_proc (g : Flag) (s : Sid P A) : Ctx.gateFix .none (O.proc x) g s = Ctx.gateFix .none x g s := by
  simp only [Ctx.gateFix, Ctx.gateDec, Faults.none, Bool.false_eq_true, if_false, heldDec_proc]
  cases x.heldDec s .fix with
  | none => rfl
  | some e => cases e <;> rfl
theorem heldDeals_proc (s : Sid P A) (k : ℕ) :
    Ctx.heldDeals .none (O.proc x) s k = (Ctx.heldDeals .none x s k).map (List.map (O.sts)) := by
  unfold Ctx.heldDeals
  generalize List.range' 1 k = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mapM_cons, gateDeal_proc, ih]
    cases Ctx.gateDeal .none x s a <;> cases List.mapM (Ctx.gateDeal .none x s) l <;> rfl
theorem countedHere_proc (s : Sid P A) (b i : ℕ) :
    Ctx.countedHere .none (O.proc x) s b i = (Ctx.countedHere .none x s b i).map O.hd := by
  simp only [Ctx.countedHere, gateDeal_proc]
  cases Ctx.gateDeal .none x s b with
  | none => rfl
  | some D => simp only [Option.map_some, Option.bind_some, countedAt_sts]
theorem dealersOn_pub (s : Sid P A) (y : Pub P A) : Ctx.dealersOn .none s (O.pub y) = Ctx.dealersOn .none s y := by
  simp only [Ctx.dealersOn, pub_deal, counted_sts, List.map_map]
  rfl
variable (R : O.Rel c c')
include R
theorem shape_sts (s b) (D : Stmts P A) : c'.shape .none s b (O.sts D) = c.shape .none s b D := by
  unfold Ctx.shape
  rw [counted_sts, R.tag]
  simp only [yieldOf, eta, List.length_map, sts_length]
theorem shapes_sts (s) (ds : List (Stmts P A)) : c'.shapes .none s (ds.map O.sts) = c.shapes .none s ds := by
  simp only [Ctx.shapes, List.zipIdx_map, List.map_map, comp_def, Prod.map, shape_sts R, id]
theorem prevFor_proc (s b) : c'.prevFor .none (O.proc x) s b = c.prevFor .none x s b := by
  simp only [Ctx.prevFor, heldDeals_proc, Option.map_map, comp_def, shapes_sts R]
theorem dealsFor_proc (s run) : c'.dealsFor .none (O.proc x) s run = (c.dealsFor .none x s run).map (List.map O.sts) := by
  unfold Ctx.dealsFor
  simp only [Faults.none, Bool.false_eq_true, if_false, heldDeals_proc]
  split_ifs
  · rfl
  · cases Ctx.heldDeals .none x s 2 with
    | none => rfl
    | some ds =>
      simp only [Option.map_some, Option.bind_some, shapes_sts R, circ_eq R]
      split_ifs <;> rfl
theorem pubFor_proc (s st run) :
    c'.pubFor .none (O.proc x) s st run = (c.pubFor .none x s st run).map O.pub := by
  unfold Ctx.pubFor
  simp only [Faults.none, Bool.false_eq_true, if_false, dealsFor_proc R]
  cases c.dealsFor .none x s run with
  | none => rfl
  | some ds =>
    simp only [Option.map_some, Option.bind_some, shapes_sts R, needs_eq R]
    have hm : Ctx.gateMsg .none (O.proc x) s = Ctx.gateMsg .none x s := funext fun j => gateMsg_proc s j
    have ho : (O.proc x).openedAt s = x.openedAt s := funext fun st => openedAt_proc x s st
    simp only [hm, ho, openedAll_proc]
    cases c.needs .none s (.first (c.shapes .none s ds)) (Ctx.gateMsg .none x s) (x.openedAt s) st with
    | none => rfl
    | some z =>
      simp only [Option.bind_some]
      cases x.openedAll s z.2 with
      | none => rfl
      | some vals =>
        simp only [Option.bind_some]
        cases st.needs with
        | none => rfl
        | some n =>
          cases n with
          | msg => cases List.mapM (Ctx.gateMsg .none x s) (List.range' 1 z.1) <;> rfl
          | fix => simp only [gateFix_proc]; cases Ctx.gateFix .none x .noFixGate s <;> rfl
theorem shapeOn_pub (s y) : c'.shapeOn .none s (O.pub y) = c.shapeOn .none s y := by
  simp only [Ctx.shapeOn, pub_deals, shapes_sts R]
theorem modeOn_pub (s y st) : c'.modeOn .none s (O.pub y) st = c.modeOn .none s y st := by
  simp only [Ctx.modeOn, Ctx.mode, shapeOn_pub R, circ_eq R]
theorem hasStep_pub (s y st) : c'.hasStep .none s (O.pub y) st = c.hasStep .none s y st := by
  simp only [Ctx.hasStep, shapeOn_pub R]; rw [R.same]; rfl
theorem runsOn_pub (s y st) : c'.runsOn .none s (O.pub y) st = c.runsOn .none s y st := by
  simp only [Ctx.runsOn, shapeOn_pub R, circ_eq R, pub_vals]
theorem gate_proc (s st run) : c'.gate .none (O.proc x) s st run = (c.gate .none x s st run).map O.pub := by
  unfold Ctx.gate
  rw [pubFor_proc R]
  cases c.pubFor .none x s st run with
  | none => rfl
  | some y =>
    have e2 : (Ctx.countedAll .none s (O.pub y).deals).all (fun D => D.all fun d => ((O.proc x).ptsOn s d.1 d.2).isSome) =
        (Ctx.countedAll .none s y.deals).all (fun D => D.all fun d => (x.ptsOn s d.1 d.2).isSome) := by
      simp only [pub_deals, countedAll_sts, List.all_map, comp_def, ptsOn_proc]
    simp only [Option.map_some, Option.filter, e2, hasStep_pub R, runsOn_pub R, modeOn_pub R]
    split_ifs <;> rfl
section Pts
variable {pt pt' : ℕ → Header P A → Val → A} (s : Sid P A) (y : Pub P A) (h : ∀ i H, pt' i (O.hd H) = pt i H)
include h
theorem wires_pub : c'.wires .none s (O.pub y) pt' = c.wires .none s y pt := by
  simp only [Ctx.wires, pub_deals, shapes_sts R, countedAll_sts]
  rw [R.same]
  exact wire_map _ _ _ _ _ _ h
theorem stepVals_pub (st) : c'.stepVals .none s (O.pub y) st pt' = c.stepVals .none s y st pt := by
  cases st <;> simp only [Ctx.stepVals, wires_pub R s y h, shapeOn_pub R] <;> rw [R.same] <;> rfl
theorem giveVals_pub (j) : c'.giveVals .none s (O.pub y) j pt' = c.giveVals .none s y j pt := by
  simp only [Ctx.giveVals, wires_pub R s y h, shapeOn_pub R]; rw [R.same]; rfl
theorem chkOn_pub (st j) (d : Digest P A) : c'.chkOn .none s (O.pub y) st j (O.dg d) pt' = c.chkOn .none s y st j d pt := by
  simp only [Ctx.chkOn, Ctx.chkPoint, shapeOn_pub R, stepVals_pub R s y h, wires_pub R s y h, R.digestW, circ_eq R]
theorem checkOn_pub (st j) (d : Digest P A) :
    c'.checkOn .none s (O.pub y) st j (O.dg d) pt' = O.pf s st 1 j (c.checkOn .none s y st j d pt) := by
  simp only [Ctx.checkOn, Ctx.mkCheck, shapeOn_pub R, chkOn_pub R s y h, wires_pub R s y h, R.chkMasked]
  rfl
theorem endsOn_pub (st run j) (z : Proof P A) :
    c'.endsOn .none s (O.pub y) st run j (O.pf s st run j z) pt' = c.endsOn .none s y st run j z pt := by
  unfold Ctx.endsOn
  split_ifs with e
  · subst e
    simp only [Ctx.chkEnds, shapeOn_pub R, wires_pub R s y h, R.chkForms]
  · simp only [Ctx.endVals, wires_pub R s y h, pf_ne e, R.mulForms, pub_deals, shapes_sts R]
theorem colsOn_pub (st j) : c'.colsOn .none s (O.pub y) st j pt' = c.colsOn .none s y st j pt := by
  simp only [Ctx.colsOn, Ctx.mulCols, pub_deals, shapes_sts R, stepVals_pub R s y h, wires_pub R s y h, circ_eq R]
theorem masksOn_pub (st j) : c'.masksOn .none s (O.pub y) st j pt' = c.masksOn .none s y st j pt := by
  simp only [Ctx.masksOn, Ctx.mulMasks, pub_deals, shapes_sts R, wires_pub R s y h, circ_eq R]
end Pts
theorem myPt_proc (s i) (H : Header P A) : c'.myPt (O.proc x) s i (O.hd H) = c.myPt x s i H := by
  funext v
  simp only [Ctx.myPt, ptsOn_proc, layout_eq R, hd_prev]
theorem stepVals_myPt (s y st) :
    c'.stepVals .none s (O.pub y) st (c'.myPt (O.proc x) s) = c.stepVals .none s y st (c.myPt x s) :=
  stepVals_pub R s y (myPt_proc R s) st
theorem wires_myPt (s y) : c'.wires .none s (O.pub y) (c'.myPt (O.proc x) s) = c.wires .none s y (c.myPt x s) :=
  wires_pub R s y (myPt_proc R s)
theorem listLen_proc (s y st) : c'.listLen .none (O.proc x) s (O.pub y) st = c.listLen .none x s y st := by
  simp only [Ctx.listLen, stepVals_myPt R]
theorem mulOn_proc (s st run) : c'.mulOn .none (O.proc x) s st run = (c.mulOn .none x s st run).map O.pub := by
  simp only [Ctx.mulOn, Faults.none, Bool.false_eq_true, if_false, startedOn_proc]
  cases x.startedOn s st run with
  | none => rfl
  | some y =>
    simp only [Option.map_some, Option.filter_some, modeOn_pub R, listLen_proc R]
    split <;> rfl
end Gyre.Async.Hashed.Keep
