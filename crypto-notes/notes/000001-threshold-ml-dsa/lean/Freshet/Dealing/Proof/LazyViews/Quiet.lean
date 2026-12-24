import Freshet.Dealing.Proof.LazyViews.Steps
import Freshet.Dealing.Proof.LazyViews.Shift
/-! # Steps that change one process's column values, decoded rows or notarize votes

Such a step keeps the relation once the session's locks went to the views game and the new values carry the free part. -/
noncomputable section
namespace Freshet.Dealing.LazyViews
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {G : Setting} {σ : Joint G} {κ : Fin G.U} {l : Party G}

theorem put_ne (s : State G) {κ κ' : Fin G.U} {l l' : Party G} (p : Process G) (h : ¬ (κ' = κ ∧ l' = l)) :
    (s.put κ l p).proc κ' l' = s.proc κ' l' := by
  by_cases hκ : κ' = κ
  · subst hκ
    have hl : l' ≠ l := fun e => h ⟨rfl, e⟩
    simp [State.put, update_of_ne hl]
  · simp [State.put, update_of_ne hκ]
/-- A part of a process that the new process keeps is kept by all. -/
theorem put_field {β : Type} (f : Process G → β) {s : State G} {p : Process G} (h : f p = f (s.proc κ l)) (κ' l') :
    f ((s.put κ l p).proc κ' l') = f (s.proc κ' l') := by
  by_cases e : κ' = κ ∧ l' = l
  · obtain ⟨rfl, rfl⟩ := e; rw [put_self, h]
  · rw [put_ne s p e]

/-- A new process that keeps all but its column values, decoded rows and notarize votes. -/
structure Quiet (p p₀ : Process G) : Prop where
  got : p.got = p₀.got
  deal : p.deal = p₀.deal
  plan : p.plan = p₀.plan
  keys : p.keys = p₀.keys
  table : p.table = p₀.table
  v3 : p.v3 = p₀.v3

theorem Inv.putQuiet {L : LState G} (I : Inv κ L) {p : Process G} (q : Quiet p (L.s.proc κ l)) :
    Inv κ { L with s := L.s.put κ l p } :=
  I.put (fun _ e => q.deal.trans e) (fun _ e => q.plan.trans e) (fun i t hi e => I.gotH l i t hi (q.got ▸ e))
    (fun d e => q.got ▸ I.dealOk l d (q.deal ▸ e)) (fun π e => I.planOk l π (q.plan ▸ e))
    (fun tab ent e => I.tableOk l tab ent (q.table ▸ e)) fun v e => q.keys ▸ I.v3Keys l v (q.v3 ▸ e)

theorem SessWith.put {d : Deal G} {φ : Free G} {ρ : Party G → Fin G.V → Fin 4 → Row G} (w : SessWith σ κ d φ ρ)
    {p p' : Process G} {VS : Views.State G.views} (locks : VS.locks = σ.VS.locks) (q : Quiet p (σ.L.s.proc κ l))
    (inbox : ∀ j u u', p.inbox j = some u → p'.inbox j = some u' →
      ∀ v k, u v k = u' v k + Locks.shift G.x G.C (φ v k) (G.x l) (G.x j))
    (rows : ∀ r r', p.rows = some r → p'.rows = some r' →
      ∀ v k y, Locks.evalRow (r v k) y = Locks.evalRow (r' v k) y + Locks.shift G.x G.C (φ v k) (G.x l) y) :
    SessWith (σ.setS (σ.L.s.put κ l p) (σ.R.l.s.put κ l p') VS) κ d φ ρ := by
  have got := put_field Process.got q.got
  have deal := put_field Process.deal q.deal
  refine ⟨(heldDeal_congr (deal κ)).trans w.held, fun v => ?_, w.honest, fun b hb hC j hj v k => ?_,
    fun l' j u u' h h' => ?_, fun l' r r' h h' => ?_⟩
  · show ∃ P, VS.locks _ = some P ∧ _
    rw [locks]; exact w.locks v
  · have hj' : j ∈ σ.L.s.echoers κ d := (echoers_congr (deal κ)) ▸ hj
    have := w.corrupt b hb hC j hj' v k
    show ((σ.L.s.put κ l p).proc κ j).pt b v k = _
    unfold Process.pt at this ⊢
    rw [got]; exact this
  · change ((σ.L.s.put κ l p).proc κ l').inbox j = some u at h
    change ((σ.R.l.s.put κ l p').proc κ l').inbox j = some u' at h'
    by_cases e : l' = l
    · subst e; rw [put_self] at h h'; exact inbox j u u' h h'
    · rw [put_ne _ _ fun c => e c.2] at h h'; exact w.inbox l' j u u' h h'
  · change ((σ.L.s.put κ l p).proc κ l').rows = some r at h
    change ((σ.R.l.s.put κ l p').proc κ l').rows = some r' at h'
    by_cases e : l' = l
    · subst e; rw [put_self] at h h'; exact rows r r' h h'
    · rw [put_ne _ _ fun c => e c.2] at h h'; exact w.rows l' r r' h h'

/-- **A quiet change of one process keeps the relation.** -/
theorem Rel.putQuiet (hG : G.Valid) (h : Rel κ σ) (hd : ∀ v, σ.R.dealtV κ v = true) {p p' : Process G}
    (sp : SameP p p') (q : Quiet p (σ.L.s.proc κ l)) {VS : Views.State G.views} (keys : VS.keys = σ.VS.keys)
    (nonces : VS.nonces = σ.VS.nonces) (tabs : VS.tabs = σ.VS.tabs) (v3 : VS.v3 = σ.VS.v3)
    (v1 : ∀ l' v, l' ∉ G.C → VS.v1 l' (G.index κ v) = (((σ.L.s.put κ l p).proc κ l').v1 v).map (named1 κ))
    (sess : SessOK (σ.setS (σ.L.s.put κ l p) (σ.R.l.s.put κ l p') VS) κ)
    (others : ∀ τ, τ ≠ κ → Away τ σ (σ.setS (σ.L.s.put κ l p) (σ.R.l.s.put κ l p') VS) := by intro τ e; (constructor <;> intros <;> first | rfl | assumption | exact update_of_ne e _ _ | exact update_of_ne (key_index_ne e) _ _ | skip)) :
    Rel κ (σ.setS (σ.L.s.put κ l p) (σ.R.l.s.put κ l p') VS) := by
  refine h.setS (h.link.setS hG (h.link.same.put sp κ l) others (h.link.inv.putQuiet q)
    (fun l' d e => (put_field Process.deal q.deal κ l').trans e)
    (fun l' π e => (put_field Process.plan q.plan κ l').trans e) keys nonces ⟨v1, fun l' v hl => ?_,
      fun l' k hl => ?_, fun l' k t hl e => ?_, fun l' hl e => ?_⟩ (fun _ => sess) fun m => ?_)
  · show VS.v3 _ _ = (((σ.L.s.put κ l p).proc κ l').v3 v).map _
    rw [v3, put_field Process.v3 q.v3]; exact h.link.votes.v3 l' v hl
  · show VS.tabs _ _ = ((σ.L.s.put κ l p).proc κ l').table.map _
    rw [tabs, put_field Process.table q.table]; exact h.link.votes.tabs l' k hl
  · change ((σ.L.s.put κ l p).proc κ l').keys k = some t at e
    rw [put_field Process.keys q.keys] at e
    show ∃ key, VS.keys _ = some key ∧ _
    rw [keys]; exact h.link.votes.keys l' k t hl e
  · change ((σ.L.s.put κ l p).proc κ l').table ≠ none at e
    rw [put_field Process.table q.table] at e
    exact h.link.votes.tabled l' hl e
  · have := m ⟨0, views_pos hG⟩
    rw [hd] at this; cases this
theorem setS_self (σ : Joint G) : σ.setS σ.L.s σ.R.l.s σ.VS = σ := rfl
end Freshet.Dealing.LazyViews
