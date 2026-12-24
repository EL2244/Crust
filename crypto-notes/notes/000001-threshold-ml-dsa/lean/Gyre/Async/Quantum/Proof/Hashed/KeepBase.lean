import Gyre.Async.Quantum.Proof.Hashed.Open
set_option linter.unusedSectionVars false
namespace Gyre.Async.Hashed.Keep
open Gyre.Async Function Gyre.Async.Hashed.Opn
open Gyre.Async.Rename (withCalls)
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P] {O : Opn P A}
class Inj (O : Opn P A) : Prop where
  G : Injective O.G
  V : ∀ s st j k, Injective (O.V s st j k)
  S : Injective O.S
theorem inj_of {c c' : Ctx K A P} (R : O.Rel c c') : Inj O := ⟨R.inj, R.injV, R.injS⟩
def say (O : Opn P A) (y : Say P A) : Say P A := { y with hd := O.hd y.hd }
theorem stmt_eq (st : Stmt P A) : O.stmt st = { st with about := st.about.map (·.map (say O)) } := rfl
@[simp] theorem hd_b (H : Header P A) : (O.hd H).b = H.b := rfl
@[simp] theorem hd_prev (H : Header P A) : (O.hd H).prev = H.prev := rfl
@[simp] theorem hd_N (H : Header P A) : (O.hd H).N = H.N := rfl
@[simp] theorem hd_masked (H : Header P A) : (O.hd H).masked = H.masked := rfl
@[simp] theorem hd_shown (H : Header P A) : (O.hd H).shown = H.shown := rfl
@[simp] theorem hd_roots (H : Header P A) : (O.hd H).roots = H.roots.map O.G := rfl
@[simp] theorem stmt_sid (st : Stmt P A) : (O.stmt st).sid = st.sid := rfl
@[simp] theorem stmt_b (st : Stmt P A) : (O.stmt st).b = st.b := rfl
@[simp] theorem stmt_position (st : Stmt P A) : (O.stmt st).position = st.position := rfl
@[simp] theorem stmt_life (st : Stmt P A) : (O.stmt st).life = st.life := rfl
@[simp] theorem stmt_count (st : Stmt P A) : (O.stmt st).count = st.count := rfl
@[simp] theorem dg_sid (d : Digest P A) : (O.dg d).sid = d.sid := rfl
@[simp] theorem dg_st (d : Digest P A) : (O.dg d).st = d.st := rfl
@[simp] theorem dg_sums (d : Digest P A) : (O.dg d).sums = d.sums := rfl
@[simp] theorem dg_deal (d : Digest P A) : (O.dg d).deal = O.sts d.deal := rfl
@[simp] theorem pf_ts (s st run j) (y : Proof P A) : (O.pf s st run j y).ts = y.ts := rfl
@[simp] theorem pf_masked (s st run j) (y : Proof P A) : (O.pf s st run j y).masked = y.masked := rfl
theorem pf_one (s st j) (y : Proof P A) : (O.pf s st 1 j y).hashes = y.hashes := rfl
theorem pf_ne {run} (h : run ≠ 1) (s st j) (y : Proof P A) : O.pf s st run j y = O.pf s st 2 j y := by
  simp only [Opn.pf, if_neg h]; rfl
@[simp] theorem hashes_length (s st j) (hs : List (List A × ℕ)) : (O.hashes s st j hs).length = hs.length :=
  List.length_mapIdx
theorem hashes_get (s st j) (hs : List (List A × ℕ)) (k : ℕ) :
    (O.hashes s st j hs)[k]? = hs[k]?.map (O.V s st j (k + 1)) := List.getElem?_mapIdx
@[simp] theorem pf_length (s st run j) (y : Proof P A) : (O.pf s st run j y).hashes.length = y.hashes.length := by
  simp only [Opn.pf]; split <;> simp
theorem sts_length (D : Stmts P A) : (O.sts D).length = D.length := List.length_map _
theorem rootOf_hd (h0 : O.G [] = []) (H : Header P A) (l : ℕ) : Ctx.rootOf (O.hd H) l = O.G (Ctx.rootOf H l) := by
  simp only [Ctx.rootOf, Opn.hd, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases H.roots[l - 1]? with
  | none => exact h0.symm
  | some r => rfl
theorem entry_dec (e : Entry P A) : (O.entry e).dec = e.dec := by cases e <;> rfl
theorem pay_name (s src) (y : Pay P A) : (O.pay s src y).name = y.name := by
  cases y with
  | echo e => cases e <;> rfl
  | _ => rfl
theorem on_stmt (st : Stmt P A) (i : ℕ) : (O.stmt st).on i = (st.on i).map (say O) := by
  simp only [Stmt.on, stmt_eq, List.getElem?_map]
  cases st.about[i - 1]? with
  | none => rfl
  | some o => cases o <;> rfl
theorem pub_deals (y : Pub P A) : (O.pub y).deals = y.deals.map O.sts := rfl
theorem pub_deal (y : Pub P A) : (O.pub y).deal = O.sts y.deal := by
  simp only [Pub.deal, pub_deals]
  cases y.deals <;> rfl
theorem pub_vals (y : Pub P A) : (O.pub y).vals = y.vals := rfl
theorem shown_map (lg : Log P A) (s : Sid P A) : Log.certified (lg.map O.entry) s = Log.certified lg s := by
  simp only [Log.certified, List.any_map]
  congr 1
  funext e
  cases e <;> rfl
theorem decision_map (lg : Log P A) (s : Sid P A) (k : Dec) :
    Log.decision (lg.map O.entry) s k = (Log.decision lg s k).map O.entry := by
  simp only [Log.decision, List.find?_map]
  exact congrArg (fun p => (List.find? p lg).map O.entry) (funext fun e => by simp only [comp_apply, entry_dec])
theorem stmtOk_stmt (F : Faults) {au au' : P → Signed P A → Bool} (ha : ∀ q b, au' q (O.signed b) = au q b) (s : Sid P A)
    (b h : ℕ) (st : Stmt P A) : Ctx.stmtOk F au' s b h (O.stmt st) = Ctx.stmtOk F au s b h st := by
  simp only [Ctx.stmtOk, stmt_sid, stmt_b, stmt_life, stmt_position]
  congr 1
  cases s.party h with
  | none => rfl
  | some p => exact ha p (.stmt st)

variable [I : Inj O]
theorem hd_inj : Injective O.hd := by
  intro H H' h
  cases H; cases H'
  simp only [Opn.hd, Header.mk.injEq] at h ⊢
  exact ⟨h.1, h.2.1, List.map_injective_iff.2 I.G h.2.2.1, h.2.2.2⟩
theorem say_inj : Injective (say O) := by
  intro y y' h
  cases y; cases y'
  simp only [say, Say.mk.injEq] at h ⊢
  exact ⟨hd_inj h.1, h.2⟩
theorem stmt_inj : Injective O.stmt := by
  intro st st' h
  cases st; cases st'
  simp only [stmt_eq, Stmt.mk.injEq] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, List.map_injective_iff.2 (Option.map_injective say_inj) h.2.2.2.2.2⟩
theorem sts_inj : Injective O.sts := by
  refine List.map_injective_iff.2 fun a b h => ?_
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.1 (stmt_inj h.2)
theorem dg_inj : Injective O.dg := by
  intro d d' h
  cases d; cases d'
  simp only [Opn.dg, Digest.mk.injEq] at h ⊢
  exact ⟨h.1, sts_inj h.2.1, h.2.2⟩
theorem hashes_inj (s st j) : Injective (O.hashes s st j) := fun a b h => List.ext_getElem? fun k =>
  Option.map_injective (I.V s st j (k + 1)) (by rw [← hashes_get, h, hashes_get])
theorem pf_inj (s st run j) : Injective (O.pf s st run j) := by
  intro d d' h
  cases d; cases d'
  simp only [Opn.pf, Proof.mk.injEq] at h ⊢
  refine ⟨Option.map_injective dg_inj h.1, ?_, h.2.2⟩
  have := h.2.1
  split at this
  exacts [this, hashes_inj _ _ _ this]
theorem entry_inj : Injective O.entry := by
  intro e e' h
  cases e <;> cases e' <;> simp_all [Opn.entry, sts_inj.eq_iff]
theorem signed_inj : Injective O.signed := by
  intro e e' h
  cases e <;> cases e' <;> simp_all [Opn.signed, stmt_inj.eq_iff]
theorem pay_inj (s src) : Injective (O.pay s src) := by
  intro e e' h
  cases e <;> cases e' <;> simp only [Opn.pay, reduceCtorEq, Pay.deal.injEq, Pay.stmt.injEq, Pay.ask.injEq,
    Pay.answer.injEq, Pay.forward.injEq, Pay.echo.injEq, Pay.digest.injEq, Pay.check.injEq, Pay.proof.injEq,
    Pay.proofEcho.injEq, Pay.complaint.injEq, hd_inj.eq_iff, stmt_inj.eq_iff, sts_inj.eq_iff, entry_inj.eq_iff,
    dg_inj.eq_iff, (List.map_injective_iff.2 I.S).eq_iff] at h ⊢ <;>
    first
      | exact h
      | (obtain ⟨rfl, h⟩ := h; exact ⟨rfl, pf_inj _ _ _ _ h⟩)
      | (obtain ⟨rfl, rfl, rfl, h⟩ := h; exact ⟨rfl, rfl, rfl, pf_inj _ _ _ _ h⟩)
theorem pub_inj : Injective O.pub := by
  intro d d' h
  cases d; cases d'
  simp only [Opn.pub, Pub.mk.injEq] at h ⊢
  exact ⟨List.map_injective_iff.2 sts_inj h.1, h.2⟩
theorem msg_inj : Injective O.msg := by
  rintro (⟨s, a, b, c, d, y⟩ | _ | _) (⟨s', a', b', c', d', y'⟩ | _ | _) h <;>
    simp only [Opn.msg, reduceCtorEq, Msg.frame.injEq, Frame.mk.injEq, Msg.obj.injEq, signed_inj.eq_iff] at h ⊢
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, h⟩ := h
    exact ⟨rfl, rfl, rfl, rfl, rfl, pay_inj _ _ h⟩
  all_goals exact h
theorem fact_inj (q : P) : Injective (O.fact q) := by
  intro e e' h
  cases e <;> cases e' <;> simp only [Opn.fact, reduceCtorEq] at h <;> first
    | exact h
    | (injection h; subst_vars; congr 1 <;> first
        | exact pay_inj _ _ ‹_› | exact hd_inj ‹_› | exact stmt_inj ‹_› | exact entry_inj ‹_› | exact pub_inj ‹_›
        | exact dg_inj ‹_› | exact pf_inj _ _ _ _ ‹_› | exact signed_inj ‹_› | exact List.map_injective_iff.2 sts_inj ‹_›)
theorem goodOn_stmt (st : Stmt P A) (i : ℕ) (H : Header P A) : (O.stmt st).goodOn i (O.hd H) = st.goodOn i H := by
  simp only [Stmt.goodOn, on_stmt]
  cases st.on i <;> simp [say, hd_inj.eq_iff]
theorem doneOn_stmt (st : Stmt P A) (i : ℕ) (H : Header P A) : (O.stmt st).doneOn i (O.hd H) = st.doneOn i H := by
  simp only [Stmt.doneOn, on_stmt]
  cases st.on i <;> simp [say, hd_inj.eq_iff]
omit I in
theorem sayers_sts (s : Sid P A) (D : Stmts P A) (p p' : Stmt P A → Bool) (h : ∀ st, p' (O.stmt st) = p st) :
    Ctx.sayers s (O.sts D) p' = Ctx.sayers s D p := by
  simp only [Ctx.sayers, Opn.sts, List.any_map, comp_def, h]
theorem countedAt_sts (s : Sid P A) (b : ℕ) (D : Stmts P A) (i : ℕ) :
    Ctx.countedAt .none s b (O.sts D) i = (Ctx.countedAt .none s b D i).map O.hd := by
  have e1 : (O.sts D).filterMap (fun z => z.2.on i) = (D.filterMap fun z => z.2.on i).map (say O) := by
    simp only [Opn.sts, List.filterMap_map, comp_def, on_stmt, List.map_filterMap]
  unfold Ctx.countedAt
  rw [e1, List.map_map, show (fun x : Say P A => x.hd) ∘ say O = O.hd ∘ fun x => x.hd from rfl, ← List.map_map, List.find?_map]
  congr 2
  funext H
  simp only [comp_def, hd_b, Faults.none, Bool.false_or, Bool.false_and, if_false, Bool.false_eq_true]
  rw [sayers_sts s D _ _ fun st => goodOn_stmt st i H, sayers_sts s D _ _ fun st => doneOn_stmt st i H]
  rfl
theorem counted_sts (s b) (D : Stmts P A) :
    Ctx.counted .none s b (O.sts D) = (Ctx.counted .none s b D).map fun y => (y.1, O.hd y.2) := by
  simp only [Ctx.counted, countedAt_sts, List.map_filterMap]
  congr 1
  funext i
  cases Ctx.countedAt .none s b D i <;> rfl
theorem countedAll_sts (s) (ds : List (Stmts P A)) :
    Ctx.countedAll .none s (ds.map O.sts) = (Ctx.countedAll .none s ds).map (List.map fun d => (d.1, O.hd d.2)) := by
  simp only [Ctx.countedAll, List.zipIdx_map, List.map_map, comp_def, Prod.map, id, counted_sts]
theorem isOpen_map (lg : Log P A) (s : Sid P A) : Log.isOpen (lg.map O.entry) s = Log.isOpen lg s := by
  have h1 : (Entry.opn s ∈ lg.map O.entry) ↔ Entry.opn s ∈ lg := List.mem_map_of_injective (a := Entry.opn s) entry_inj
  have h2 : (Entry.cls s ∈ lg.map O.entry) ↔ Entry.cls s ∈ lg := List.mem_map_of_injective (a := Entry.cls s) entry_inj
  simp only [Log.isOpen, shown_map, decide_eq_decide.2 h1, decide_eq_decide.2 h2]
end Gyre.Async.Hashed.Keep
