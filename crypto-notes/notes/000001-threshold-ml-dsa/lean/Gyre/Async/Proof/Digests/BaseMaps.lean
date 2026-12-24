import Gyre.Async.Statement.Game.DigestMaps
import Gyre.Async.Statement.Model.Log
import Gyre.Async.Statement.Model.Values
set_option linter.unusedSectionVars false
namespace Gyre.Async.Rename
open Function
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

section Inj
variable {g : Leaf P A → Leaf P A} (hg : Injective g)
include hg
theorem onHd_injective : Injective (onHd g : Header P A → Header P A) := by
  intro H H' h
  cases H; cases H'
  simp only [onHd, Header.mk.injEq] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, List.map_injective_iff.2 (List.map_injective_iff.2 hg) h3, h4, h5⟩
theorem onSay_injective : Injective (onSay g : Say P A → Say P A) := by
  intro y y' h
  cases y; cases y'
  simp only [onSay, Say.mk.injEq] at h ⊢
  exact ⟨onHd_injective hg h.1, h.2.1, h.2.2⟩
theorem onStmt_injective : Injective (onStmt g : Stmt P A → Stmt P A) := by
  intro st st' h
  cases st; cases st'
  simp only [onStmt, Stmt.mk.injEq] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    List.map_injective_iff.2 (Option.map_injective (onSay_injective hg)) h.2.2.2.2.2⟩
theorem onSts_injective : Injective (onSts g : Stmts P A → Stmts P A) := by
  refine List.map_injective_iff.2 fun a b h => ?_
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.1 (onStmt_injective hg h.2)
theorem onDigest_injective : Injective (onDigest g : Digest P A → Digest P A) := by
  intro d d' h
  cases d; cases d'
  simp only [onDigest, Digest.mk.injEq] at h ⊢
  exact ⟨h.1, onSts_injective hg h.2.1, h.2.2.1, h.2.2.2⟩
theorem onProof_injective : Injective (onProof g : Proof P A → Proof P A) := by
  intro d d' h
  cases d; cases d'
  simp only [onProof, Proof.mk.injEq] at h ⊢
  exact ⟨Option.map_injective (onDigest_injective hg) h.1, h.2.1, h.2.2.1, h.2.2.2⟩
theorem onEntry_injective : Injective (onEntry g : Entry P A → Entry P A) := by
  intro e e' h
  cases e <;> cases e' <;> simp_all [onEntry, (onSts_injective hg).eq_iff]
theorem onSigned_injective : Injective (onSigned g : Signed P A → Signed P A) := by
  intro e e' h
  cases e <;> cases e' <;> simp_all [onSigned, (onStmt_injective hg).eq_iff]
end Inj

section Read
variable (g : Leaf P A → Leaf P A)
@[simp] theorem onHd_b (H : Header P A) : (onHd g H).b = H.b := rfl
@[simp] theorem onHd_prev (H : Header P A) : (onHd g H).prev = H.prev := rfl
@[simp] theorem onHd_N (H : Header P A) : (onHd g H).N = H.N := rfl
@[simp] theorem onHd_masked (H : Header P A) : (onHd g H).masked = H.masked := rfl
@[simp] theorem onHd_shown (H : Header P A) : (onHd g H).shown = H.shown := rfl
@[simp] theorem onHd_roots (H : Header P A) : (onHd g H).roots = H.roots.map (·.map g) := rfl
@[simp] theorem onStmt_sid (st : Stmt P A) : (onStmt g st).sid = st.sid := rfl
@[simp] theorem onStmt_b (st : Stmt P A) : (onStmt g st).b = st.b := rfl
@[simp] theorem onStmt_position (st : Stmt P A) : (onStmt g st).position = st.position := rfl
@[simp] theorem onStmt_life (st : Stmt P A) : (onStmt g st).life = st.life := rfl
@[simp] theorem onStmt_count (st : Stmt P A) : (onStmt g st).count = st.count := rfl
@[simp] theorem onDigest_sid (dg : Digest P A) : (onDigest g dg).sid = dg.sid := rfl
@[simp] theorem onDigest_st (dg : Digest P A) : (onDigest g dg).st = dg.st := rfl
@[simp] theorem onDigest_sums (dg : Digest P A) : (onDigest g dg).sums = dg.sums := rfl
@[simp] theorem onProof_hashes (pf : Proof P A) : (onProof g pf).hashes = pf.hashes := rfl
@[simp] theorem onProof_ts (pf : Proof P A) : (onProof g pf).ts = pf.ts := rfl
@[simp] theorem onProof_masked (pf : Proof P A) : (onProof g pf).masked = pf.masked := rfl
theorem dec_onEntry (e : Entry P A) : (onEntry g e).dec = e.dec := by cases e <;> rfl
theorem on_onStmt (st : Stmt P A) (i : ℕ) : (onStmt g st).on i = (st.on i).map (onSay g) := by
  simp only [Stmt.on, onStmt, List.getElem?_map]
  cases st.about[i - 1]? with
  | none => rfl
  | some o => cases o <;> rfl
variable {g} (hg : Injective g)
include hg
theorem goodOn_onStmt (st : Stmt P A) (i : ℕ) (H : Header P A) :
    (onStmt g st).goodOn i (onHd g H) = st.goodOn i H := by
  simp only [Stmt.goodOn, on_onStmt]
  cases st.on i with
  | none => rfl
  | some y => simp [onSay, (onHd_injective hg).eq_iff]
theorem doneOn_onStmt (st : Stmt P A) (i : ℕ) (H : Header P A) :
    (onStmt g st).doneOn i (onHd g H) = st.doneOn i H := by
  simp only [Stmt.doneOn, on_onStmt]
  cases st.on i with
  | none => rfl
  | some y => simp [onSay, (onHd_injective hg).eq_iff]
end Read

section Counted
variable {g : Leaf P A → Leaf P A} (hg : Injective g)
include hg
theorem filterMap_on (sts : Stmts P A) (i : ℕ) :
    (onSts g sts).filterMap (fun z => z.2.on i) = (sts.filterMap fun z => z.2.on i).map (onSay g) := by
  simp only [onSts, List.filterMap_map, List.map_filterMap, Function.comp_def, on_onStmt]
theorem sayers_good (s : Sid P A) (sts : Stmts P A) (F : Bool) (i : ℕ) (H : Header P A) :
    Ctx.sayers s (onSts g sts) (fun st => F && (st.on i).any (·.good) || st.goodOn i (onHd g H)) =
      Ctx.sayers s sts (fun st => F && (st.on i).any (·.good) || st.goodOn i H) := by
  simp only [Ctx.sayers, onSts, List.any_map, Function.comp_def, goodOn_onStmt hg, on_onStmt, Option.any_map]
  rfl
theorem sayers_done (s : Sid P A) (sts : Stmts P A) (F : Bool) (i : ℕ) (H : Header P A) :
    Ctx.sayers s (onSts g sts) (fun st => F && (st.on i).any (·.done) || st.doneOn i (onHd g H)) =
      Ctx.sayers s sts (fun st => F && (st.on i).any (·.done) || st.doneOn i H) := by
  simp only [Ctx.sayers, onSts, List.any_map, Function.comp_def, doneOn_onStmt hg, on_onStmt, Option.any_map]
  rfl
theorem countedAt_onSts (F : Faults) (s : Sid P A) (b : ℕ) (sts : Stmts P A) (i : ℕ) :
    Ctx.countedAt F s b (onSts g sts) i = (Ctx.countedAt F s b sts i).map (onHd g) := by
  unfold Ctx.countedAt
  rw [filterMap_on hg, List.map_map, show (fun x : Say P A => x.hd) ∘ onSay g = onHd g ∘ fun x => x.hd from rfl,
    ← List.map_map, List.find?_map]
  congr 2
  funext H
  simp only [Function.comp_def, onHd_b, sayers_good hg, sayers_done hg]
  rfl
theorem counted_onSts (F : Faults) (s : Sid P A) (b : ℕ) (sts : Stmts P A) :
    Ctx.counted F s b (onSts g sts) = (Ctx.counted F s b sts).map fun d => (d.1, onHd g d.2) := by
  simp only [Ctx.counted, countedAt_onSts hg, List.map_filterMap]
  congr 1
  funext j
  cases Ctx.countedAt F s b sts j <;> rfl
end Counted

section Log
variable {g : Leaf P A → Leaf P A} (hg : Injective g)
include hg
theorem shown_map (lg : Log P A) (s : Sid P A) : Log.certified (lg.map (onEntry g)) s = Log.certified lg s := by
  simp only [Log.certified, List.any_map]
  congr 1
  funext e
  cases e <;> rfl
theorem isOpen_map (lg : Log P A) (s : Sid P A) : Log.isOpen (lg.map (onEntry g)) s = Log.isOpen lg s := by
  have h1 : (Entry.opn s ∈ lg.map (onEntry g)) ↔ Entry.opn s ∈ lg := by
    simpa [onEntry] using (List.mem_map_of_injective (onEntry_injective hg) (a := Entry.opn s) (l := lg))
  have h2 : (Entry.cls s ∈ lg.map (onEntry g)) ↔ Entry.cls s ∈ lg := by
    simpa [onEntry] using (List.mem_map_of_injective (onEntry_injective hg) (a := Entry.cls s) (l := lg))
  simp only [Log.isOpen, shown_map hg, decide_eq_decide.2 h1, decide_eq_decide.2 h2]
theorem decision_map (lg : Log P A) (s : Sid P A) (k : Dec) :
    Log.decision (lg.map (onEntry g)) s k = (Log.decision lg s k).map (onEntry g) := by
  simp only [Log.decision, List.find?_map]
  exact congrArg (fun p => (List.find? p lg).map (onEntry g)) (funext fun e => by
    simp only [Function.comp_apply, dec_onEntry])
theorem stmtOk_on (F : Faults) {au au' : P → Signed P A → Bool} (ha : ∀ q b, au' q (onSigned g b) = au q b) (s : Sid P A)
    (b h : ℕ) (st : Stmt P A) : Ctx.stmtOk F au' s b h (onStmt g st) = Ctx.stmtOk F au s b h st := by
  simp only [Ctx.stmtOk, onStmt_sid, onStmt_b, onStmt_life, onStmt_position]
  congr 1
  cases s.party h with
  | none => rfl
  | some p => exact ha p (.stmt st)
end Log
end Gyre.Async.Rename
