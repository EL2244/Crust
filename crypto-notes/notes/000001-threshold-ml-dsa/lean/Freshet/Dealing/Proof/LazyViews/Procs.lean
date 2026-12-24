import Freshet.Dealing.Proof.LazyViews.Reads
import Freshet.Dealing.Proof.LazyViews.Shift
/-! # Steps that change the processes

Bringing the records up to date keeps the relation, and so does a change of the processes and of the views game's votes
and tables that meets the conditions of `Link.setS`. A step of the preparation's game, run on both sides, is its program
on the updated states followed by such a change (`both_act`). -/
noncomputable section
namespace Freshet.Dealing.LazyViews
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {G : Setting} {a : Rho × Mat} {m m' : Marks G} {σ σ' : Joint G} {κ : Fin G.U} {l : Party G}

/-- Fewer marks. -/
theorem Link.weaken (h : Link κ m σ) (ex : ∀ z, m.ex z → m'.ex z) (kd : ∀ k, m'.kd k → m.kd k)
    (kf : ∀ k, m'.kf k → m.kf k) (nd : ∀ v, m'.nd v → m.nd v) (pd : ∀ v, m'.pd v → m.pd v)
    (tf : ∀ k, m'.tf k → m.tf k) (lf : m'.lf → m.lf) (sd : m'.sd → m.sd) (sf : m'.sf → m.sf) : Link κ m' σ :=
  ⟨⟨h.tabs.h, h.tabs.g, fun z hz e => h.tabs.own z hz fun e' => e (ex z e'), h.tabs.rest⟩, h.fresh, h.draws, h.same,
    h.others, h.inv, h.votes, fun k e => h.kd k (kd k e), fun k e => h.kf k (kf k e), fun v e => h.nd v (nd v e),
    fun v e => h.pd v (pd v e), fun k e => h.tf k (tf k e), fun e => h.lf (lf e), fun e => h.sd (sd e), fun e => h.sf (sf e)⟩
theorem Kept.refl (σ : Joint G) : Kept σ σ := ⟨rfl, fun _ _ h => h, fun _ h => h, fun _ h => h⟩
theorem Kept.trans {σ'' : Joint G} (h : Kept σ σ') (h' : Kept σ' σ'') : Kept σ σ'' :=
  ⟨h'.s.trans h.s, fun κ v e => h'.dealt κ v (h.dealt κ v e), fun κ e => h'.keyed κ (h.keyed κ e),
    fun κ e => h'.tabled κ (h.tabled κ e)⟩
theorem SessReady.kept (r : SessReady κ σ) (h : Kept σ σ') : SessReady κ σ' :=
  fun e v => h.dealt κ v (r (h.s ▸ e) v)
theorem KeysReady.kept (r : KeysReady κ σ) (h : Kept σ σ') : KeysReady κ σ' := fun e => h.keyed κ (r (h.s ▸ e))
theorem NoncesReady.kept (r : NoncesReady κ σ) (h : Kept σ σ') : NoncesReady κ σ' := fun e => h.tabled κ (r (h.s ▸ e))
/-- With the deal held and the session ready, its locks went to the views game. -/
theorem Rel.sessOK (hG : G.Valid) (h : Rel κ σ) (r : SessReady κ σ) {d : Deal G} (hd : heldDeal σ.L.s κ = some d) :
    ∃ φ ρ, SessWith σ κ d φ ρ := by
  obtain ⟨d', φ, ρ, w⟩ := h.link.sd ⟨⟨0, views_pos hG⟩, r (by simp [hd]) _⟩
  obtain rfl : d' = d := Option.some.inj (w.held.symm.trans hd)
  exact ⟨φ, ρ, w⟩

/-! ## Processes that agree -/
section Same
variable {p p' p'' : Process G} {s s' s'' : State G}
theorem SameP.refl (p : Process G) : SameP p p := ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩
theorem SameP.symm (h : SameP p p') : SameP p' p :=
  ⟨h.deal.symm, h.plan.symm, h.keys.symm, h.table.symm, h.v1.symm, h.v3.symm, fun i hi => (h.gotC i hi).symm,
    fun i => (h.gotH i).symm, fun j => (h.inbox j).symm, h.rows.symm⟩
theorem SameP.trans (h : SameP p p') (h' : SameP p' p'') : SameP p p'' :=
  ⟨h.deal.trans h'.deal, h.plan.trans h'.plan, h.keys.trans h'.keys, h.table.trans h'.table, h.v1.trans h'.v1,
    h.v3.trans h'.v3, fun i hi => (h.gotC i hi).trans (h'.gotC i hi), fun i => (h.gotH i).trans (h'.gotH i),
    fun j => (h.inbox j).trans (h'.inbox j), h.rows.trans h'.rows⟩
theorem Same.refl (s : State G) : Same s s := ⟨rfl, rfl, rfl, fun _ _ => .refl _⟩
theorem Same.symm (h : Same s s') : Same s' s := ⟨h.dealt.symm, h.sub.symm, h.vouched.symm, fun κ l => (h.proc κ l).symm⟩
theorem Same.trans (h : Same s s') (h' : Same s' s'') : Same s s'' :=
  ⟨h.dealt.trans h'.dealt, h.sub.trans h'.sub, h.vouched.trans h'.vouched, fun κ l => (h.proc κ l).trans (h'.proc κ l)⟩
/-- A record on one side has a record with the same header, digests and verdict on the other. -/
theorem SameP.got (h : SameP p p') {i : Party G} {t} (ht : p.got i = some t) :
    ∃ t', p'.got i = some t' ∧ t'.1 = t.1 ∧ t'.2.1 = t.2.1 ∧ t'.2.2.2 = t.2.2.2 := by
  have e := h.gotH i
  rw [ht] at e
  rcases h' : p'.got i with _ | t'
  · rw [h'] at e; simp at e
  · rw [h'] at e
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
    exact ⟨t', rfl, e.1.symm, e.2.1.symm, e.2.2.symm⟩
theorem SameP.got_none (h : SameP p p') {i : Party G} : p.got i = none ↔ p'.got i = none := by
  have e := congrArg Option.isNone (h.gotH i)
  simp only [Option.isNone_map] at e
  rw [← Option.isNone_iff_eq_none, ← Option.isNone_iff_eq_none, e]
theorem SameP.pt (h : SameP p p') {b : Party G} (hb : b ∈ G.C) (v : Fin G.V) (k : Fin 4) : p.pt b v k = p'.pt b v k := by
  unfold Process.pt; rw [h.gotC b hb]
theorem put_proc (s : State G) (κ : Fin G.U) (l : Party G) (p : Process G) (κ' : Fin G.U) (l' : Party G) :
    (s.put κ l p).proc κ' l' = if κ' = κ ∧ l' = l then p else s.proc κ' l' := by
  unfold State.put
  by_cases h : κ' = κ
  · subst h
    by_cases h' : l' = l
    · subst h'; simp
    · simp [h']
  · simp [h]
@[simp] theorem put_self (s : State G) (κ : Fin G.U) (l : Party G) (p : Process G) : (s.put κ l p).proc κ l = p := by
  simp [put_proc]
/-- A property of processes that the old one and the new one both have. -/
theorem put_cases {β : Type} (f : Process G → β) (s : State G) (κ : Fin G.U) (l : Party G) (p : Process G)
    (h : f p = f (s.proc κ l)) (κ' : Fin G.U) (l' : Party G) : f ((s.put κ l p).proc κ' l') = f (s.proc κ' l') := by
  rw [put_proc]; split_ifs with e
  · rw [h, e.1, e.2]
  · rfl
/-- The invariant reads only what agreeing processes share. -/
theorem Inv.of_same {L : LState G} (I : Inv κ L) (h : Same L.s s) : Inv κ { L with s := s } where
  sentDealt i e := h.dealt ▸ I.sentDealt i e
  gotH l i t hi ht := by
    obtain ⟨t', h1, -, h2, -⟩ := (h.proc κ l).symm.got ht
    obtain ⟨snt, e1, e2⟩ := I.gotH l i t' hi h1
    exact ⟨snt, e1, h2 ▸ e2⟩
  dealOk l d hd := by
    obtain ⟨ok, hc⟩ := I.dealOk l d ((h.proc κ l).deal.trans hd)
    refine ⟨ok, fun i hi => ?_⟩
    obtain ⟨t, h1, h2⟩ := hc i hi
    obtain ⟨t', h3, -, h4, -⟩ := (h.proc κ l).got h1
    exact ⟨t', h3, h4.trans h2⟩
  planOk l π hp := by
    obtain ⟨h1, h2⟩ := I.planOk l π ((h.proc κ l).plan.trans hp)
    exact ⟨h.holdsDeal.1 h1, h2⟩
  tableOk l tab ent ht := by
    obtain ⟨π, h1, h2⟩ := I.tableOk l tab ent ((h.proc κ l).table.trans ht)
    exact ⟨π, h.holdsPlan.1 h1, h2⟩
  v3Keys l v hv := by
    have := I.v3Keys l v (by rw [(h.proc κ l).v3]; exact hv)
    rwa [(h.proc κ l).keys] at this
/-- **A new process of one party** keeps the invariant if it keeps its decisions and keys and meets the clauses itself. -/
theorem Inv.put {L : LState G} (I : Inv κ L) {p : Process G}
    (deal : ∀ d, (L.s.proc κ l).deal = some d → p.deal = some d) (plan : ∀ π, (L.s.proc κ l).plan = some π → p.plan = some π)
    (gotH : ∀ i t, i ∉ G.C → p.got i = some t → ∃ snt, L.sent κ i = some snt ∧ t.2.1 = snt.cm)
    (dealOk : ∀ d, p.deal = some d → d.Ok ∧ ∀ i ∈ d.counted, ∃ t, p.got i = some t ∧ t.2.1 = d.cm i)
    (planOk : ∀ π, p.plan = some π → L.s.HoldsDeal κ l π.deal ∧ π.Ok)
    (tableOk : ∀ tab ent, p.table = some (tab, ent) → ∃ π, L.s.HoldsPlan κ l π ∧ π.Entries ent)
    (v3Keys : ∀ v, p.v3 v ≠ none → p.keys (keyOf v) ≠ none) : Inv κ { L with s := L.s.put κ l p } := by
  have pp : ∀ l', (L.s.put κ l p).proc κ l' = if l' = l then p else L.s.proc κ l' := fun l' => by simp [put_proc]
  have hd : ∀ l' d, (L.s.proc κ l').deal = some d → ((L.s.put κ l p).proc κ l').deal = some d := fun l' d e => by
    rw [pp]; split_ifs with c
    · subst c; exact deal d e
    · exact e
  have hp : ∀ l' π, (L.s.proc κ l').plan = some π → ((L.s.put κ l p).proc κ l').plan = some π := fun l' π e => by
    rw [pp]; split_ifs with c
    · subst c; exact plan π e
    · exact e
  refine ⟨I.sentDealt, fun l' i t hi e => ?_, fun l' d e => ?_, fun l' π e => ?_, fun l' tab ent e => ?_, fun l' v e => ?_⟩
  · change ((L.s.put κ l p).proc κ l').got i = some t at e
    rw [pp] at e; split_ifs at e with c
    · exact gotH i t hi e
    · exact I.gotH l' i t hi e
  · change ((L.s.put κ l p).proc κ l').deal = some d at e
    show d.Ok ∧ ∀ i ∈ d.counted, ∃ t, ((L.s.put κ l p).proc κ l').got i = some t ∧ t.2.1 = d.cm i
    rw [pp] at e ⊢; split_ifs at e ⊢ with c
    · exact dealOk d e
    · exact I.dealOk l' d e
  · change ((L.s.put κ l p).proc κ l').plan = some π at e
    rw [pp] at e; split_ifs at e with c
    · subst c; exact ⟨holdsDeal_mono hd (planOk π e).1, (planOk π e).2⟩
    · exact ⟨holdsDeal_mono hd (I.planOk l' π e).1, (I.planOk l' π e).2⟩
  · change ((L.s.put κ l p).proc κ l').table = some (tab, ent) at e
    rw [pp] at e; split_ifs at e with c
    · subst c
      obtain ⟨π, h1, h2⟩ := tableOk tab ent e
      exact ⟨π, holdsPlan_mono hp h1, h2⟩
    · obtain ⟨π, h1, h2⟩ := I.tableOk l' tab ent e
      exact ⟨π, holdsPlan_mono hp h1, h2⟩
  · change ((L.s.put κ l p).proc κ l').v3 v ≠ none at e
    show ((L.s.put κ l p).proc κ l').keys (keyOf v) ≠ none
    rw [pp] at e ⊢; split_ifs at e ⊢ with c
    · exact v3Keys v e
    · exact I.v3Keys l' v e
end Same

/-! ## New processes -/
/-- The joint state with new processes on both sides and a new state of the views game. -/
def Joint.setS (σ : Joint G) (s s' : State G) (VS : Views.State G.views) : Joint G :=
  { σ with L := { σ.L with s := s }, R := { σ.R with l := { σ.R.l with s := s' } }, VS := VS }
theorem Same.put {s s' : State G} (h : Same s s') {p p' : Process G} (hp : SameP p p') (κ : Fin G.U) (l : Party G) :
    Same (s.put κ l p) (s'.put κ l p') := by
  refine ⟨h.dealt, h.sub, h.vouched, fun κ' l' => ?_⟩
  rw [put_proc, put_proc]; split_ifs
  · exact hp
  · exact h.proc κ' l'
/-- A change that keeps each process's keys, table and votes keeps the clauses on votes. -/
theorem Votes.setS (h : Votes κ σ) {s : State G} (s' : State G)
    (keys : ∀ l, (s.proc κ l).keys = (σ.L.s.proc κ l).keys) (table : ∀ l, (s.proc κ l).table = (σ.L.s.proc κ l).table)
    (v1 : ∀ l, (s.proc κ l).v1 = (σ.L.s.proc κ l).v1) (v3 : ∀ l, (s.proc κ l).v3 = (σ.L.s.proc κ l).v3) :
    Votes κ (σ.setS s s' σ.VS) where
  v1 l v hl := (h.v1 l v hl).trans (congrArg (fun u => (u v).map (named1 κ)) (v1 l)).symm
  v3 l v hl := (h.v3 l v hl).trans (congrArg (fun u => (u v).map (Names.named κ)) (v3 l)).symm
  tabs l k hl := (h.tabs l k hl).trans (by show _ = ((s.proc κ l).table).map _; rw [table])
  keys l k t hl e := h.keys l k t hl (by rw [← keys]; exact e)
  tabled l hl e := h.tabled l hl (by rw [← table]; exact e)
/-- New processes of one party in session `κ` on both sides leave the other sessions alone. -/
theorem Link.others_put (_ : Link κ m σ) (l : Party G) (p p' : Process G) :
    ∀ τ, τ ≠ κ → Away τ σ (σ.setS (σ.L.s.put κ l p) (σ.R.l.s.put κ l p') σ.VS) := fun τ e => by (constructor <;> intros <;> first | rfl | assumption | exact update_of_ne e _ _ | exact update_of_ne (key_index_ne e) _ _ | skip)
/-- **A change of the processes and of the views game's votes and tables.** -/
theorem Link.setS (hG : G.Valid) (h : Link κ m σ) {s s' : State G} {VS : Views.State G.views} (same : Same s s')
    (others : ∀ τ, τ ≠ κ → Away τ σ (σ.setS s s' VS))
    (inv : Inv κ { σ.L with s := s }) (deal : ∀ l d, (σ.L.s.proc κ l).deal = some d → (s.proc κ l).deal = some d)
    (plan : ∀ l π, (σ.L.s.proc κ l).plan = some π → (s.proc κ l).plan = some π)
    (keys : VS.keys = σ.VS.keys) (nonces : VS.nonces = σ.VS.nonces) (votes : Votes κ (σ.setS s s' VS))
    (sd : m.sd → SessOK (σ.setS s s' VS) κ) (sf : m.sf → SessFree (σ.setS s s' VS) κ) :
    Link κ m (σ.setS s s' VS) := by
  have hd : ∀ d, heldDeal σ.L.s κ = some d → heldDeal s κ = some d := fun d => heldDeal_mono hG deal
  have hp : ∀ π, heldPlan σ.L.s κ = some π → heldPlan s κ = some π := fun π => heldPlan_mono hG plan
  refine ⟨⟨h.tabs.h, h.tabs.g, h.tabs.own, h.tabs.rest⟩,
    ⟨h.fresh.pre, h.fresh.lot, h.fresh.seed, h.fresh.master, h.fresh.rows⟩,
    ⟨h.draws.sent, h.draws.seeds, h.draws.masters, h.draws.lotOp,
      fun κ' i b nt => ?_, h.draws.rows, h.draws.pre⟩,
    same, fun τ e => (h.others τ e).away (others τ e), inv, votes, fun k e => ?_, fun k e => ?_, fun v e => ?_, fun v e => ?_, fun k e => ?_, fun e => ?_, sd, sf⟩
  · by_cases c : κ' = κ
    · subst c; exact h.draws.lotEq κ' i b fun t => nt (t.mono hG plan)
    · exact h.draws.lotEq κ' i b fun ⟨π, w, i0, e1, e2⟩ =>
        nt ⟨π, w, i0, (heldPlan_congr fun l => by rw [(others κ' c).procL]).trans e1, e2⟩
  · obtain ⟨π, i0, y, key, h1, h2, h3, h4, h5⟩ := h.kd k e
    exact ⟨π, i0, y, key, hp π h1, h2, h3, (congrFun keys _).trans h4, h5⟩
  · obtain ⟨h1, h2⟩ := h.kf k e
    refine ⟨(congrFun keys _).trans h1, fun i b hb => ?_⟩
    obtain ⟨d, h3, h4⟩ := h2 i b hb
    exact ⟨d, hd d h3, h4⟩
  · obtain ⟨π, nn, h1, h2, h3⟩ := h.nd v e
    exact ⟨π, nn, hp π h1, (congrFun (congrFun nonces _) _).trans h2, h3⟩
  · obtain ⟨π, h1, h2⟩ := h.pd v e
    exact ⟨π, hp π h1, h2⟩
  · exact fun n => (congrFun (congrFun nonces _) _).trans (h.tf k e n)
  · intro i b hb
    obtain ⟨d, h3, h4⟩ := h.lf e i b hb
    exact ⟨d, hd d h3, h4⟩
/-- A change that keeps the locks, and a session's echoes, corrupt dealers' points, column values and decoded rows. -/
theorem SessWith.setS {d : Deal G} {φ : Free G} {ρ : Party G → Fin G.V → Fin 4 → Row G} (w : SessWith σ κ d φ ρ)
    {s s' : State G} {VS : Views.State G.views} (locks : VS.locks = σ.VS.locks)
    (deal : ∀ l, (s.proc κ l).deal = (σ.L.s.proc κ l).deal)
    (got : ∀ l b, b ∈ G.C → (s.proc κ l).got b = (σ.L.s.proc κ l).got b)
    (inbox : ∀ l, (s.proc κ l).inbox = (σ.L.s.proc κ l).inbox ∧ (s'.proc κ l).inbox = (σ.R.l.s.proc κ l).inbox)
    (rows : ∀ l, (s.proc κ l).rows = (σ.L.s.proc κ l).rows ∧ (s'.proc κ l).rows = (σ.R.l.s.proc κ l).rows) :
    SessWith (σ.setS s s' VS) κ d φ ρ where
  held := (heldDeal_congr deal).trans w.held
  locks v := by
    obtain ⟨P, h1, h2⟩ := w.locks v
    exact ⟨P, (congrFun locks _).trans h1, h2⟩
  honest := w.honest
  corrupt b hb hC j hj v k := by
    have hj' : j ∈ σ.L.s.echoers κ d := (echoers_congr deal : s.echoers κ d = _) ▸ hj
    rw [← w.corrupt b hb hC j hj' v k]
    show (s.proc κ j).pt b v k = _
    unfold Process.pt; rw [got j b hC]
  inbox l j u u' h1 h2 := w.inbox l j u u' (by rw [← (inbox l).1]; exact h1) (by rw [← (inbox l).2]; exact h2)
  rows l r r' h1 h2 := w.rows l r r' (by rw [← (rows l).1]; exact h1) (by rw [← (rows l).2]; exact h2)
theorem SessFree.setS (w : SessFree σ κ) {s s' : State G} {VS : Views.State G.views} (locks : VS.locks = σ.VS.locks)
    (inbox : ∀ l, (s.proc κ l).inbox = (σ.L.s.proc κ l).inbox) (rows : ∀ l, (s.proc κ l).rows = (σ.L.s.proc κ l).rows) :
    SessFree (σ.setS s s' VS) κ where
  locks v := (congrFun locks _).trans (w.locks v)
  rows := w.rows
  inbox l j := (congrFun (inbox l) j).trans (w.inbox l j)
  decoded l := (rows l).trans (w.decoded l)
/-- **A change that keeps the echoes, corrupt dealers' points, column values, decoded rows, keys, tables and votes.** -/
theorem Link.setS_plain (hG : G.Valid) (h : Link κ m σ) {s s' : State G} (same : Same s s')
    (others : ∀ τ, τ ≠ κ → Away τ σ (σ.setS s s' σ.VS))
    (inv : Inv κ { σ.L with s := s }) (deal : ∀ l, (s.proc κ l).deal = (σ.L.s.proc κ l).deal)
    (plan : ∀ l π, (σ.L.s.proc κ l).plan = some π → (s.proc κ l).plan = some π)
    (got : ∀ l b, b ∈ G.C → (s.proc κ l).got b = (σ.L.s.proc κ l).got b)
    (inbox : ∀ l, (s.proc κ l).inbox = (σ.L.s.proc κ l).inbox ∧ (s'.proc κ l).inbox = (σ.R.l.s.proc κ l).inbox)
    (rows : ∀ l, (s.proc κ l).rows = (σ.L.s.proc κ l).rows ∧ (s'.proc κ l).rows = (σ.R.l.s.proc κ l).rows)
    (votes : Votes κ (σ.setS s s' σ.VS)) : Link κ m (σ.setS s s' σ.VS) :=
  h.setS hG same others inv (fun l d e => (deal l).trans e) plan rfl rfl votes
    (fun e => by
      obtain ⟨d, φ, ρ, w⟩ := h.sd e
      exact ⟨d, φ, ρ, w.setS rfl deal got inbox rows⟩)
    fun e => (h.sf e).setS rfl (fun l => (inbox l).1) fun l => (rows l).1

/-! ## Records brought up to date -/
/-- The state with each honest process's record of each honest dealer brought up to date. -/
def syncL (κ : Fin G.U) (st : LState G) : LState G :=
  { st with s := { st.s with proc := update st.s.proc κ fun l =>
    let p := st.s.proc κ l
    { p with got := fun i => if i ∉ G.C then (p.got i).map fun t => (t.1, t.2.1, holdingAt κ st i l, t.2.2.2) else p.got i } } }
theorem sync_eq (κ : Fin G.U) : (sync κ : LM G Unit) = modify (syncL κ) := rfl
theorem syncV_eq (κ : Fin G.U) : (syncV κ : SM G Unit) = modifyL (syncL κ) := rfl
/-- Both sides brought up to date. -/
def Joint.sync (κ : Fin G.U) (σ : Joint G) : Joint G :=
  { σ with L := syncL κ σ.L, R := { σ.R with l := syncL κ σ.R.l } }
theorem syncL_proc (κ : Fin G.U) (st : LState G) (κ' : Fin G.U) (l : Party G) : (syncL κ st).s.proc κ' l =
    { st.s.proc κ' l with got := fun i => if κ' = κ ∧ i ∉ G.C then
      ((st.s.proc κ' l).got i).map fun t => (t.1, t.2.1, holdingAt κ st i l, t.2.2.2) else (st.s.proc κ' l).got i } := by
  by_cases h : κ' = κ
  · subst h; simp [syncL]
  · simp [syncL, h]
theorem same_syncL (κ : Fin G.U) (st : LState G) : Same st.s (syncL κ st).s := by
  refine ⟨rfl, rfl, rfl, fun κ' l => ?_⟩
  rw [syncL_proc]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun i hi => by simp [hi], fun i => ?_, fun _ => rfl, rfl⟩
  dsimp only; split_ifs
  · rw [Option.map_map]; rfl
  · rfl
theorem syncL_inbox (κ : Fin G.U) (st : LState G) (κ' : Fin G.U) (l : Party G) :
    ((syncL κ st).s.proc κ' l).inbox = (st.s.proc κ' l).inbox := by rw [syncL_proc]
theorem syncL_rows (κ : Fin G.U) (st : LState G) (κ' : Fin G.U) (l : Party G) :
    ((syncL κ st).s.proc κ' l).rows = (st.s.proc κ' l).rows := by rw [syncL_proc]
theorem synced_syncL (κ : Fin G.U) (st : LState G) : Synced κ (syncL κ st) := by
  intro l i t hi ht
  rw [syncL_proc] at ht
  simp only [hi, not_false_eq_true, and_self, if_true, Option.map_eq_some_iff] at ht
  obtain ⟨t', -, rfl⟩ := ht
  rfl
theorem Link.sync (hG : G.Valid) (h : Link κ m σ) : Link κ m (σ.sync κ) := by
  have sL := same_syncL κ σ.L
  have sR := same_syncL κ σ.R.l
  exact h.setS_plain hG (s := (syncL κ σ.L).s) (s' := (syncL κ σ.R.l).s) (sL.symm.trans (h.same.trans sR))
    (fun κ' e => by (constructor <;> intros <;> first | rfl | assumption | exact update_of_ne e _ _ | exact update_of_ne (key_index_ne e) _ _ | skip))
    (h.inv.of_same sL) (fun l => (sL.proc κ l).deal.symm) (fun l π e => (sL.proc κ l).plan.symm.trans e)
    (fun l b hb => ((sL.proc κ l).gotC b hb).symm) (fun l => ⟨syncL_inbox .., syncL_inbox ..⟩)
    (fun l => ⟨syncL_rows .., syncL_rows ..⟩)
    (h.votes.setS _ (fun l => (sL.proc κ l).keys.symm) (fun l => (sL.proc κ l).table.symm)
      (fun l => (sL.proc κ l).v1.symm) fun l => (sL.proc κ l).v3.symm)
theorem Rel.sync (hG : G.Valid) (h : Rel κ σ) : Rel κ (σ.sync κ) := ⟨h.link.sync hG, h.flags.keyed, h.flags.dealt⟩
theorem SessReady.sync {κ' : Fin G.U} (r : SessReady κ' σ) (κ : Fin G.U) : SessReady κ' (σ.sync κ) :=
  fun e => r (by rw [(same_syncL κ σ.L).heldDeal]; exact e)
theorem KeysReady.sync {κ' : Fin G.U} (r : KeysReady κ' σ) (κ : Fin G.U) : KeysReady κ' (σ.sync κ) :=
  fun e => r (by rw [(same_syncL κ σ.L).heldPlan]; exact e)
theorem NoncesReady.sync {κ' : Fin G.U} (r : NoncesReady κ' σ) (κ : Fin G.U) : NoncesReady κ' (σ.sync κ) :=
  fun e => r (by rw [(same_syncL κ σ.L).heldPlan]; exact e)
/-- New processes under the same flags. -/
theorem Rel.setS (h : Rel κ σ) {s s' : State G} {VS : Views.State G.views}
    (k : Link κ (marksOf κ σ.R) (σ.setS s s' VS)) : Rel κ (σ.setS s s' VS) := ⟨k, h.flags.keyed, h.flags.dealt⟩
/-- **A step of the preparation's game on both sides.** -/
theorem both_act {x : Ask G} {Q : Option x.Value → Option x.Value → Joint G → Prop}
    (h : Both a (σ.sync κ) (lRun (act (σ.sync κ).L.s κ l a x)) (runO (act (σ.sync κ).R.l.s κ l a x))
      fun r r' σ' => Q r.1 r'.1 (σ'.setS r.2 r'.2 σ'.VS)) : Both a σ (lAct κ a l x) (runAct a κ l x) Q := by
  unfold lAct runAct
  rw [sync_eq, syncV_eq]
  refine Both.modify_left (Both.modifyL_right (Both.get_left (Both.getL_right ?_)))
  exact Both.bind h fun r r' σ' e => Both.modify_left (Both.modifyL_right (Both.pure e))
/-- A step of the preparation's game that reads no oracle, on both sides. -/
theorem both_act_pure (hG : G.Valid) {x : Ask G} {Q : Option x.Value → Option x.Value → Joint G → Prop} (h : Rel κ σ)
    (k : Rel κ (σ.sync κ) → Synced κ (σ.sync κ).L → Synced κ (σ.sync κ).R.l → ∃ r r',
      act (σ.sync κ).L.s κ l a x = pure r ∧ act (σ.sync κ).R.l.s κ l a x = pure r' ∧
        Q r.1 r'.1 ((σ.sync κ).setS r.2 r'.2 σ.VS)) : Both a σ (lAct κ a l x) (runAct a κ l x) Q := by
  obtain ⟨r, r', e, e', q⟩ := k (h.sync hG) (synced_syncL κ _) (synced_syncL κ _)
  refine both_act ?_
  rw [e, e']
  exact Both.pure q

/-! ## Columns -/
section Columns
variable {d : Deal G} {φ : Free G} {ρ : Party G → Fin G.V → Fin 4 → Row G}
/-- An up-to-date record of an honest dealer holds the points of its drawn rows. -/
theorem pt_synced {st : LState G} (hs : Synced κ st) {b : Party G} (hb : b ∉ G.C) (hg : (st.s.proc κ l).got b ≠ none)
    (hsent : st.sent κ b ≠ none) {r : Fin G.V → Fin 4 → Row G} (hr : st.rows κ b = some r) (v : Fin G.V) (k : Fin 4) :
    (st.s.proc κ l).pt b v k = Locks.evalRow (r v k) (G.x l) := by
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 hg
  obtain ⟨snt, hsnt⟩ := Option.ne_none_iff_exists'.1 hsent
  simp only [Process.pt, ht, Option.map_some, Option.getD_some, hs l b t hb ht, holdingAt, hsnt, hr]
/-- The reduction's row of a corrupt base dealer is the one that its points fit. -/
theorem baseRow_corrupt (hG : G.Valid) (h : Link κ m σ) (w : SessWith σ κ d φ ρ) {b : Party G} (hb : b ∈ d.base)
    (hC : b ∈ G.C) (v : Fin G.V) (k : Fin 4) : baseRow σ.R.l κ d v k b = ρ b v k := by
  obtain ⟨l, -, hl⟩ := (heldDeal_iff hG).1 w.held
  unfold baseRow
  rw [if_pos hC, ← h.same.echoers]
  refine interpolate_row hG (echoers_card hG hl) fun j hj => ?_
  rw [← (h.same.proc κ j).pt hC, w.corrupt b hb hC j hj]
/-- A holder's points of the base rows. -/
theorem pt_base (h : Link κ m σ) (w : SessWith σ κ d φ ρ) (hs : Synced κ σ.L) (hl : l ∉ G.C)
    (hd : (σ.L.s.proc κ l).deal = some d) {b : Party G} (hb : b ∈ d.base) (v : Fin G.V) (k : Fin 4) :
    (σ.L.s.proc κ l).pt b v k = Locks.evalRow (ρ b v k) (G.x l) := by
  by_cases hC : b ∈ G.C
  · exact w.corrupt b hb hC l (mem_echoers.2 ⟨hl, hd⟩) v k
  · obtain ⟨t, ht, -⟩ := (h.inv.dealOk l d hd).2 b (base_sub d hb)
    obtain ⟨snt, hsnt, -⟩ := h.inv.gotH l b t hC ht
    exact pt_synced hs hC (by simp [ht]) (by simp [hsnt]) (w.honest b hb hC).1 v k
/-- **A holder's column is the views game's polynomial at its point**, once its records are up to date. -/
theorem column_eq (hG : G.Valid) (h : Link κ m σ) {d : Deal G} {φ : Free G} {ρ : Party G → Fin G.V → Fin 4 → Row G}
    (w : SessWith σ κ d φ ρ) (hs : Synced κ σ.L) (hl : l ∉ G.C) (hd : (σ.L.s.proc κ l).deal = some d) (v : Fin G.V)
    (k : Fin 4) (x : G.F) :
    (σ.L.s.proc κ l).column d v k x = Locks.dealt G.x d.base (fun b => ρ b v k) x (G.x l) :=
  sum_congr rfl fun b hb => by rw [pt_base h w hs hl hd hb]
/-- The reduction's rows of the base give the views game's polynomial less the free part. -/
theorem dealt_baseRow (hG : G.Valid) (h : Link κ m σ) {d : Deal G} {φ : Free G} {ρ : Party G → Fin G.V → Fin 4 → Row G}
    (w : SessWith σ κ d φ ρ) (v : Fin G.V) (k : Fin 4) (x y : G.F) :
    Locks.dealt G.x d.base (fun b => ρ b v k) x y =
      Locks.dealt G.x d.base (baseRow σ.R.l κ d v k) x y + Locks.shift G.x G.C (φ v k) x y := by
  rw [← sum_lag_shift hG (h.inv.deal_ok hG w.held) (φ v k) x y]
  unfold Locks.dealt
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b hb => ?_
  rw [← mul_add]; congr 1
  by_cases hC : b ∈ G.C
  · rw [baseRow_corrupt hG h w hb hC, shift_left _ hC, add_zero]
  · obtain ⟨-, r, h1, h2⟩ := w.honest b hb hC
    rw [h2]; simp only [baseRow, if_neg hC, h1, Option.map_some, Option.getD_some]
/-- The reduction's column is the lazy game's less the free part. -/
theorem column_shift (hG : G.Valid) (h : Link κ m σ) {d : Deal G} {φ : Free G} {ρ : Party G → Fin G.V → Fin 4 → Row G}
    (w : SessWith σ κ d φ ρ) (hs : Synced κ σ.L) (hs' : Synced κ σ.R.l) (hl : l ∉ G.C)
    (hd : (σ.L.s.proc κ l).deal = some d) (v : Fin G.V) (k : Fin 4) (x : G.F) :
    (σ.L.s.proc κ l).column d v k x = (σ.R.l.s.proc κ l).column d v k x + Locks.shift G.x G.C (φ v k) x (G.x l) := by
  rw [column_eq hG h w hs hl hd, dealt_baseRow hG h w]
  congr 1
  refine sum_congr rfl fun b hb => ?_
  congr 1
  by_cases hC : b ∈ G.C
  · rw [baseRow_corrupt hG h w hb hC, ← (h.same.proc κ l).pt hC, pt_base h w hs hl hd hb]
  · obtain ⟨t, ht, -⟩ := (h.inv.dealOk l d hd).2 b (base_sub d hb)
    obtain ⟨snt, hsnt, -⟩ := h.inv.gotH l b t hC ht
    obtain ⟨-, r, h1, -⟩ := w.honest b hb hC
    rw [pt_synced hs' hC (fun e => by simp [(h.same.proc κ l).got_none.2 e] at ht) (by simp [← h.draws.sent, hsnt]) h1]
    simp only [baseRow, if_neg hC, h1, Option.map_some, Option.getD_some]
end Columns
end Freshet.Dealing.LazyViews
