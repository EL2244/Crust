import LateApproval.Proof.Plan
import Common.Tools.Law

/-! # The log of a caller follows the record of the host -/
noncomputable section
namespace LateApproval
open Common Common.KeyOnly Finset Function Classical MoulinTables
variable {F : Form} {p : Profile}

section Logged
variable {Q α L σ : Type} {R : Q → Type} (note : (x : Q) → R x → L → L)
theorem logged_ret (a : α) (l : L) : logged (R := R) note (.ret a) l = .ret (a, l) := rfl
theorem logged_draw {β : Type} (q : PMF β) (k : β → Prog Q R α) (l : L) : logged note (.draw q k) l = .draw q fun b => logged note (k b) l := rfl
theorem logged_ask (x : Q) (k : R x → Prog Q R α) (l : L) : logged note (.ask x k) l = .ask x fun r => logged note (k r) (note x r l) := rfl
/-- An event on the state of the host is bounded by an event on the log, if an invariant ties the two. -/
theorem logged_le {h : (x : Q) → σ → PMF (R x × σ)} (Inv : L → σ → Prop)
    (step : ∀ x l s, Inv l s → ∀ r ∈ (h x s).support, Inv (note x r.1 l) r.2) {E : α × σ → Prop} {E' : (α × L) × σ → Prop}
    (imp : ∀ a l s, Inv l s → E (a, s) → E' ((a, l), s)) (D : Prog Q R α) {l : L} {s : σ} (i : Inv l s) :
    (lawWith h D s).toOuterMeasure {r | E r} ≤ (lawWith h (logged note D l) s).toOuterMeasure {r | E' r} := by
  rw [← mean_ind, ← mean_ind]
  induction D generalizing l s with
  | ret a => simp only [logged_ret, lawWith, mean_pure]; exact ind_mono (imp a l s i)
  | draw q k ih => simp only [logged_draw, lawWith, mean_bind]; exact mean_mono _ fun b _ => ih b i
  | ask x k ih => simp only [logged_ask, lawWith, mean_bind]; exact mean_mono _ fun r hr => ih r.1 (step x l s i r hr)
end Logged

/-- Each released message has a list with a pass, and the log holds the message of the latest list of each kit. -/
def Log.Tied (L : Log) (s : Seen F p) : Prop :=
  (∀ msg ∈ L.released, Passed s msg) ∧ ∀ κ n i, s.home κ = some (n, i) → ∃ e, s.lists n = some e ∧ e.list.msg = L.home κ
theorem tied_start : Log.Tied {} ({} : Seen F p) := ⟨fun _ h => h.elim, fun _ _ _ h => nomatch h⟩
/-- A call within the rules keeps the tie. -/
theorem Log.Tied.note {Q : ℕ} {L : Log} {s : Seen F p} {x : Use F p} (flag : F.Cover → Bool) (r : x.Reply) (w : Writes) (o : Drawn)
    (rules : s.Rules Q x) (h : L.Tied s) : (L.note flag x (r, w)).Tied (s.note x r o) := by
  cases x with
  | complete l =>
    have new : s.lists l.coin = none := rules.2.1
    have old {n e} (he : s.lists n = some e) : (s.note (.complete l) r o).lists n = some e :=
      (update_of_ne (by rintro rfl; rw [new] at he; cases he) ..).trans he
    refine ⟨fun msg hm => ?_, fun κ n i e => ?_⟩
    · obtain ⟨n, e, he, a⟩ := h.1 msg hm
      exact ⟨n, e, old he, a⟩
    · change ((l.positions.map (·.kit)).idxOf? κ).elim (s.home κ) (fun i => some (l.coin, i)) = _ at e
      show ∃ e : Entry p, _ ∧ e.list.msg = if κ ∈ l.positions.map (·.kit) then l.msg else L.home κ
      cases z : (l.positions.map (·.kit)).idxOf? κ with
      | none =>
        rw [z] at e
        rw [if_neg (List.idxOf?_eq_none_iff.1 z)]
        obtain ⟨e', a, b⟩ := h.2 κ n i e
        exact ⟨e', old a, b⟩
      | some j =>
        rw [z] at e
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
        rw [if_pos (by_contra fun c => by rw [List.idxOf?_eq_none_iff.2 c] at z; cases z)]
        exact ⟨_, update_self .., rfl⟩
  | verdict a κ c D =>
    obtain ⟨-, e, ⟨hm, he, -⟩, un, -⟩ := rules
    have here : (s.note (.verdict a κ c D) r o).lists e.list.coin = some { e with asked := e.asked + 1, passed := r.map fun _ => e.asked } := by
      simp [Seen.note, Seen.after, hm, he]
    have there {n} (hn : n ≠ e.list.coin) : (s.note (.verdict a κ c D) r o).lists n = s.lists n := by
      simp [Seen.note, Seen.after, hm, hn.symm]
    have stays {msg} (hp : Passed s msg) : Passed (s.note (.verdict a κ c D) r o) msg := by
      obtain ⟨n, e', he', a', b'⟩ := hp
      refine ⟨n, e', (there ?_).trans he', a', b'⟩
      rintro rfl
      exact b' (Option.some.inj (he.symm.trans he') ▸ un)
    have home (κ' n i) (z : s.home κ' = some (n, i)) : ∃ e', (s.note (.verdict a κ c D) r o).lists n = some e' ∧ e'.list.msg = L.home κ' := by
      obtain ⟨e', a', b'⟩ := h.2 κ' n i z
      by_cases hn : n = e.list.coin
      · subst hn
        exact ⟨_, here, Option.some.inj (he.symm.trans a') ▸ b'⟩
      · exact ⟨e', (there hn).trans a', b'⟩
    rw [Log.note]
    split_ifs with z
    · exact ⟨fun msg m => stays (h.1 msg m), home⟩
    · refine ⟨fun msg m => ?_, home⟩
      rcases m with rfl | m
      · obtain ⟨e', a', b'⟩ := h.2 κ _ _ hm
        exact ⟨_, _, here, Option.some.inj (he.symm.trans a') ▸ b', by simpa using z⟩
      · exact stays (h.1 msg m)
  | _ => exact h

end LateApproval
