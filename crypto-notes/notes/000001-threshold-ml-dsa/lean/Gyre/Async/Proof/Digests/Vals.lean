import Gyre.Async.Proof.Digests.Base
set_option linter.unusedSectionVars false
namespace Gyre.Async.Rename
open Classical Gyre.Async.Rename.Mv
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
  {m : Mv K A P} {c' : Ctx K A P} {x : Proc P A}

namespace EncryptVals
theorem findSome_map {α β γ : Type} (f : α → β) (g : β → Option γ) (g' : α → Option γ) (h : ∀ a, g (f a) = g' a) :
    ∀ l : List α, (l.map f).findSome? g = l.findSome? g'
  | [] => rfl
  | a :: l => by simp only [List.map_cons, List.findSome?_cons, h a, findSome_map f g g' h l]
theorem findSome_omap {α γ δ : Type} (g : α → Option γ) (k : γ → δ) :
    ∀ l : List α, l.findSome? (fun a => (g a).map k) = (l.findSome? g).map k
  | [] => rfl
  | a :: l => by
    simp only [List.findSome?_cons]
    cases g a <;> simp [findSome_omap g k l]
theorem onHd_inj : Function.Injective (onHd m.leaf : Header P A → Header P A) := by
  intro H H' e
  have hr : H.roots.map (·.map m.leaf) = H'.roots.map (·.map m.leaf) := congrArg Header.roots e
  have hr' : H.roots = H'.roots := List.map_injective_iff.2 (List.map_injective_iff.2 leaf_inj) hr
  cases H; cases H'
  simp only [onHd, Header.mk.injEq] at e ⊢
  exact ⟨e.1, e.2.1, hr', e.2.2.2⟩
@[simp] theorem onHd_b (H : Header P A) : (onHd m.leaf H).b = H.b := rfl
theorem entry_dec (e : Entry P A) : (onEntry m.leaf e).dec = e.dec := by cases e <;> rfl
theorem heldDec_proc (s : Sid P A) (k : Dec) : (m.proc x).heldDec s k = (x.heldDec s k).map (onEntry m.leaf) := by
  unfold Proc.heldDec Mv.proc
  rw [← findSome_omap]
  exact findSome_map _ _ _ (fun y => by cases y <;> simp [Mv.fact, entry_dec]) _
theorem openedAt_proc (s : Sid P A) (st : Step) : (m.proc x).openedAt s st = x.openedAt s st := by
  unfold Proc.openedAt Mv.proc
  exact findSome_map _ _ _ (fun y => by cases y <;> simp [Mv.fact]) _
theorem openedAll_proc (s : Sid P A) (sts : List Step) : (m.proc x).openedAll s sts = x.openedAll s sts := by
  simp only [Proc.openedAll, openedAt_proc]
theorem ptsOn_proc (s : Sid P A) (i : ℕ) (H : Header P A) : (m.proc x).ptsOn s i (onHd m.leaf H) = x.ptsOn s i H := by
  unfold Proc.ptsOn Mv.proc
  exact findSome_map _ _ _ (fun y => by
    cases y <;> simp only [Mv.fact]
    rename_i s' i' H' xs
    simp only [onHd_inj.eq_iff]) _
theorem gateDeal_proc (s : Sid P A) (b : ℕ) :
    Ctx.gateDeal .none (m.proc x) s b = (Ctx.gateDeal .none x s b).map (onSts m.leaf) := by
  simp only [Ctx.gateDeal, Ctx.gateDec, Faults.none, if_false, Bool.false_eq_true, heldDec_proc]
  cases x.heldDec s (.deal b) with
  | none => rfl
  | some e => cases e <;> rfl
theorem gateMsg_proc (s : Sid P A) (j : ℕ) : Ctx.gateMsg .none (m.proc x) s j = Ctx.gateMsg .none x s j := by
  simp only [Ctx.gateMsg, Ctx.gateDec, Faults.none, if_false, Bool.false_eq_true, heldDec_proc]
  cases x.heldDec s (.msg j) with
  | none => rfl
  | some e => cases e <;> rfl
theorem gateFix_proc (g : Flag) (s : Sid P A) : Ctx.gateFix .none (m.proc x) g s = Ctx.gateFix .none x g s := by
  simp only [Ctx.gateFix, Ctx.gateDec, Faults.none, Bool.false_eq_true, if_false, heldDec_proc]
  cases x.heldDec s .fix with
  | none => rfl
  | some e => cases e <;> rfl
theorem heldDeals_proc (s : Sid P A) (k : ℕ) :
    Ctx.heldDeals .none (m.proc x) s k = (Ctx.heldDeals .none x s k).map (List.map (onSts m.leaf)) := by
  unfold Ctx.heldDeals
  generalize List.range' 1 k = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mapM_cons, gateDeal_proc, ih]
    cases Ctx.gateDeal .none x s a <;> cases List.mapM (Ctx.gateDeal .none x s) l <;> rfl
theorem on_onStmt (st : Stmt P A) (i : ℕ) : (onStmt m.leaf st).on i = (st.on i).map (onSay m.leaf) := by
  simp only [Stmt.on, onStmt, List.getElem?_map]
  cases st.about[i - 1]? with
  | none => rfl
  | some o => cases o <;> rfl
theorem goodOn_onStmt (st : Stmt P A) (i : ℕ) (H : Header P A) :
    (onStmt m.leaf st).goodOn i (onHd m.leaf H) = st.goodOn i H := by
  simp only [Stmt.goodOn, on_onStmt]
  cases st.on i <;> simp [onSay, onHd_inj.eq_iff]
theorem doneOn_onStmt (st : Stmt P A) (i : ℕ) (H : Header P A) :
    (onStmt m.leaf st).doneOn i (onHd m.leaf H) = st.doneOn i H := by
  simp only [Stmt.doneOn, on_onStmt]
  cases st.on i <;> simp [onSay, onHd_inj.eq_iff]
theorem sayers_onSts (s : Sid P A) (D : Stmts P A) (p p' : Stmt P A → Bool) (h : ∀ st, p' (onStmt m.leaf st) = p st) :
    Ctx.sayers s (onSts m.leaf D) p' = Ctx.sayers s D p := by
  simp only [Ctx.sayers, onSts, List.any_map, Function.comp_def, h]
theorem countedAt_key (s : Sid P A) (b : ℕ) (D : Stmts P A) (i : ℕ) :
    Ctx.countedAt .none s b (onSts m.leaf D) i = (Ctx.countedAt .none s b D i).map (onHd m.leaf) := by
  have e1 : (onSts m.leaf D).filterMap (fun z => z.2.on i) = (D.filterMap fun z => z.2.on i).map (onSay m.leaf) := by
    simp only [onSts, List.filterMap_map, Function.comp_def, on_onStmt, List.map_filterMap]
  simp only [Ctx.countedAt, e1, List.map_map, Function.comp_def]
  have e2 : ∀ y : Say P A, (onSay m.leaf y).hd = onHd m.leaf y.hd := fun _ => rfl
  simp only [e2]
  generalize List.filterMap (fun z => z.2.on i) D = l
  rw [show List.map (fun x => onHd m.leaf x.hd) l = (l.map Say.hd).map (onHd m.leaf) by simp [List.map_map, Function.comp_def],
    List.find?_map]
  congr 1
  refine List.find?_congr fun H _ => ?_
  simp only [Function.comp_def, onHd_b, Faults.none, Bool.false_or, Bool.false_and, if_false, Bool.false_eq_true]
  simp only [sayers_onSts s D (fun st => st.goodOn i H) (fun st => st.goodOn i (onHd m.leaf H)) (fun st => goodOn_onStmt st i H),
    sayers_onSts s D (fun st => st.doneOn i H) (fun st => st.doneOn i (onHd m.leaf H)) (fun st => doneOn_onStmt st i H)]
  rfl
end EncryptVals
open Gyre.Async.Rename.EncryptVals

theorem counted_key (s b) (D : Stmts P A) :
    Ctx.counted .none s b (onSts m.leaf D) = (Ctx.counted .none s b D).map fun y => (y.1, onHd m.leaf y.2) := by
  simp only [Ctx.counted, countedAt_key, List.map_filterMap]
  congr 1
  funext i
  cases Ctx.countedAt .none s b D i <;> rfl
theorem shape_key (R : Rel m c') (s b) (sts : Stmts P A) :
    m.c.shape .none s b (onSts m.leaf sts) = m.c.shape .none s b sts := by
  unfold Ctx.shape
  rw [counted_key, R.tag]
  simp only [yieldOf, eta, List.length_map, onSts]
theorem shapes_map (R : Rel m c') (s) (ds : List (Stmts P A)) :
    m.c.shapes .none s (ds.map (onSts m.leaf)) = m.c.shapes .none s ds := by
  simp only [Ctx.shapes, List.zipIdx_map, List.map_map, Function.comp_def, Prod.map, shape_key R, id]
theorem shapes_key (R : Rel m c') (s) (ds : List (Stmts P A)) : c'.shapes .none s (ds.map (onSts m.leaf)) = m.c.shapes .none s ds := by
  rw [show c'.shapes .none s (ds.map (onSts m.leaf)) = m.c.shapes .none s (ds.map (onSts m.leaf)) by rw [R.same]; rfl]
  exact shapes_map R s ds
theorem serves_calls (c o : Ctx K A P) (F s η msg L V) :
    ∀ k, (withCalls c o).serves F s η msg L V k = c.serves F s η msg L V k
  | 0 => rfl
  | k + 1 => by simp only [Ctx.serves, serves_calls c o F s η msg L V k]; rfl
theorem needs_calls (c o : Ctx K A P) (F s η msg look st) :
    (withCalls c o).needs F s η msg look st = c.needs F s η msg look st := by
  have : ∀ V, (withCalls c o).servedBy F s η msg V st = c.servedBy F s η msg V st := fun V => by
    simp only [Ctx.servedBy, serves_calls]; rfl
  simp only [Ctx.needs, this]; rfl
theorem pubFor_calls (R : Rel m c') (y : Proc P A) (s st run) : c'.pubFor .none y s st run = m.c.pubFor .none y s st run := by
  rw [R.same]; simp only [Ctx.pubFor, needs_calls]; rfl
theorem gate_calls (R : Rel m c') (y : Proc P A) (s st run) : c'.gate .none y s st run = m.c.gate .none y s st run := by
  simp only [Ctx.gate, pubFor_calls R]; rw [R.same]; rfl
theorem dealsFor_key (R : Rel m c') (s run) :
    m.c.dealsFor .none (m.proc x) s run = (m.c.dealsFor .none x s run).map (List.map (onSts m.leaf)) := by
  unfold Ctx.dealsFor
  simp only [Faults.none, Bool.false_eq_true, if_false, heldDeals_proc]
  split_ifs
  · rfl
  · cases Ctx.heldDeals .none x s 2 with
    | none => rfl
    | some ds =>
      simp only [Option.map_some, Option.bind_some, shapes_map R]
      split_ifs
      · rfl
      · rfl
theorem pubFor_key (R : Rel m c') (s st run) :
    m.c.pubFor .none (m.proc x) s st run = (m.c.pubFor .none x s st run).map m.pub := by
  unfold Ctx.pubFor
  simp only [Faults.none, Bool.false_eq_true, if_false, dealsFor_key R]
  cases m.c.dealsFor .none x s run with
  | none => rfl
  | some ds =>
    simp only [Option.map_some, Option.bind_some, shapes_map R]
    have hm : Ctx.gateMsg .none (m.proc x) s = Ctx.gateMsg .none x s := funext fun j => gateMsg_proc s j
    have ho : (m.proc x).openedAt s = x.openedAt s := funext fun st => EncryptVals.openedAt_proc s st
    simp only [hm, ho, openedAll_proc]
    cases m.c.needs .none s (.first (m.c.shapes .none s ds)) (Ctx.gateMsg .none x s) (x.openedAt s) st with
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
theorem countedAll_key (s) (ds : List (Stmts P A)) :
    Ctx.countedAll .none s (ds.map (onSts m.leaf)) =
      (Ctx.countedAll .none s ds).map (List.map fun d => (d.1, onHd m.leaf d.2)) := by
  simp only [Ctx.countedAll, List.zipIdx_map, List.map_map, Function.comp_def, Prod.map, id, counted_key]
theorem shapeOn_pub (R : Rel m c') (s y) : m.c.shapeOn .none s (m.pub y) = m.c.shapeOn .none s y := by
  simp only [Ctx.shapeOn, Mv.pub, shapes_map R]
theorem gate_key (R : Rel m c') (s st run) : c'.gate .none (m.proc x) s st run = (m.c.gate .none x s st run).map m.pub := by
  rw [gate_calls R]
  unfold Ctx.gate
  rw [pubFor_key R]
  cases m.c.pubFor .none x s st run with
  | none => rfl
  | some y =>
    have e2 : (Ctx.countedAll .none s (m.pub y).deals).all (fun D => D.all fun d => ((m.proc x).ptsOn s d.1 d.2).isSome) =
        (Ctx.countedAll .none s y.deals).all (fun D => D.all fun d => (x.ptsOn s d.1 d.2).isSome) := by
      simp only [Mv.pub, countedAll_key, List.all_map, Function.comp_def, EncryptVals.ptsOn_proc]
    have e3 : m.c.hasStep .none s (m.pub y) st = m.c.hasStep .none s y st := by simp only [Ctx.hasStep, shapeOn_pub R]
    have e4 : m.c.runsOn .none s (m.pub y) st = m.c.runsOn .none s y st := by
      simp only [Ctx.runsOn, shapeOn_pub R]; rfl
    have e5 : m.c.modeOn .none s (m.pub y) st = m.c.modeOn .none s y st := by simp only [Ctx.modeOn, shapeOn_pub R]
    simp only [Option.map_some, Option.filter, e2, e3, e4, e5]
    split_ifs <;> rfl
theorem prevFor_key (R : Rel m c') (s b) : c'.prevFor .none (m.proc x) s b = m.c.prevFor .none x s b := by
  simp only [Ctx.prevFor, heldDeals_proc, Option.map_map, Function.comp_def, shapes_key R]
theorem attemptResult_key (R : Rel m c') (s η) : c'.attemptResult s η = m.c.attemptResult s η := by rw [R.same]; rfl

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
    (withCalls c o).wire .none s ys (Ds.map (List.map fun d => (d.1, g d.2))) pt' = c.wire .none s ys Ds pt := by
  have hg : ∀ n, (Ds.map (List.map fun d : ℕ × Header P A => (d.1, g d.2))).getD n [] =
      (Ds.getD n []).map fun d => (d.1, g d.2) := fun n => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases Ds[n]? <;> rfl
  have ha : (withCalls c o).rowVal .none s ys (Ds.map (List.map fun d => (d.1, g d.2))) pt' = c.rowVal .none s ys Ds pt := by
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
theorem wires_key (R : Rel m c') (s) (y : Pub P A) {pt pt' : ℕ → Header P A → Val → A}
    (h : ∀ i H, pt' i (onHd m.leaf H) = pt i H) : c'.wires .none s (m.pub y) pt' = m.c.wires .none s y pt := by
  simp only [Ctx.wires, Mv.pub, shapes_key R, countedAll_key]
  rw [R.same]
  exact wire_map _ _ _ _ _ _ h
theorem shapeOn_move (R : Rel m c') (s y) : c'.shapeOn .none s (m.pub y) = m.c.shapeOn .none s y := by
  simp only [Ctx.shapeOn, Mv.pub, shapes_key R]
theorem stepVals_key (R : Rel m c') (s y st) {pt pt' : ℕ → Header P A → Val → A} (h : ∀ i H, pt' i (onHd m.leaf H) = pt i H) :
    c'.stepVals .none s (m.pub y) st pt' = m.c.stepVals .none s y st pt := by
  cases st <;> simp only [Ctx.stepVals, wires_key R s y h, shapeOn_move R] <;> rw [R.same] <;> rfl
theorem giveVals_key (R : Rel m c') (s y j) {pt pt' : ℕ → Header P A → Val → A} (h : ∀ i H, pt' i (onHd m.leaf H) = pt i H) :
    c'.giveVals .none s (m.pub y) j pt' = m.c.giveVals .none s y j pt := by
  simp only [Ctx.giveVals, wires_key R s y h, shapeOn_move R]; rw [R.same]; rfl
theorem myPt_move (R : Rel m c') (s i) (H : Header P A) : c'.myPt (m.proc x) s i (onHd m.leaf H) = m.c.myPt x s i H := by
  funext v
  simp only [Ctx.myPt, EncryptVals.ptsOn_proc]
  rw [R.same]; rfl
theorem giveVals_myPt (R : Rel m c') (s y j) :
    c'.giveVals .none s (m.pub y) j (c'.myPt (m.proc x) s) = m.c.giveVals .none s y j (m.c.myPt x s) :=
  giveVals_key R s y j (myPt_move R s)
end Gyre.Async.Rename
