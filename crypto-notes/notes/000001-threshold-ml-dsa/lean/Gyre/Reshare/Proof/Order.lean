import Gyre.Reshare.Proof.Locked
import Gyre.Reshare.Proof.Carry
import Gyre.Engine.Proof.Formed
/-! # The record of a run is well formed -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header opensOf Valid Twin walk together)
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {s s' : State p}

theorem Extends.born_prefix (h : Extends s s') : s.born <+: s'.born := by
  obtain ⟨l, hl⟩ := h.first
  unfold State.born
  rw [← hl, List.reverse_append, List.filterMap_append, List.eraseDups_append]
  exact List.prefix_append _ _
theorem Extends.born_get (h : Extends s s') {g : ℕ} {M} (hg : s.born[g]? = some M) : s'.born[g]? = some M := by
  obtain ⟨l, hl⟩ := h.born_prefix
  rw [← hl, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hg).1, hg]

theorem Extends.descends (h : Extends s s') {g n} (hn : Descends g s n) : Descends g s' n := ⟨h.born_get hn.1, hn.2⟩
theorem Extends.onLine (h : Extends s s') {g sid} (hn : OnLine g s sid) : OnLine g s' sid :=
  let ⟨n, a, b⟩ := hn; ⟨n, a, h.descends b⟩
theorem eraseDups_split {β : Type} [BEq β] [LawfulBEq β] (L l : List β) (b : β) (r : List β) (h : L.eraseDups = l ++ b :: r) :
    ∃ L₁ L₂, L = L₁ ++ b :: L₂ ∧ ∀ a ∈ L₁, a ∈ l := by
  induction l generalizing L with
  | nil =>
    cases L with
    | nil => simp at h
    | cons a L => rw [List.eraseDups_cons] at h; cases h; exact ⟨[], L, rfl, by simp⟩
  | cons c l ih =>
    cases L with
    | nil => simp at h
    | cons a L =>
      rw [List.eraseDups_cons, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨F₁, F₂, e, hF⟩ := ih _ h
      obtain ⟨A, A', rfl, rfl, e'⟩ := List.filter_eq_append_iff.1 e
      obtain ⟨u, w, rfl, hu, -⟩ := List.filter_eq_cons_iff.1 e'
      refine ⟨a :: (A ++ u), w, by simp, fun x hx => ?_⟩
      by_cases hxa : x = a
      · simp [hxa]
      rcases List.mem_cons.1 hx with hx | hx
      · exact (hxa hx).elim
      rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_cons_of_mem _ (hF x (List.mem_filter.2 ⟨hx, by simpa using hxa⟩))
      · exact (hu x hx (by simpa using hxa)).elim

/-- The resharing that made a sharing was used before each batch that reads the sharing. -/
def Ordered (s : State p) : Prop := ∀ l y r, s.first = l ++ y :: r → ∀ old c n M V, y.1.1.name = some (.moved old c n M V) →
  (Name.moved old c n M V).Fit → ((⟨.reshare old c, n⟩, M), V, 0) ∈ r
theorem Change.first_cases (h : Change Γ H E ω s s') :
    s'.first = s.first ∨ ∃ n x M V k, Acts s n x M ∧ s'.first = ((x.task, M), V, k) :: s.first := by
  have mark : ∀ {n x M} (t : State p) V k, Acts s n x M → t.first = s.first →
      (t.mark (x.task, M) V k).first = s.first ∨
        ∃ n' x' M' V' k', Acts s n' x' M' ∧ (t.mark (x.task, M) V k).first = ((x'.task, M'), V', k') :: s.first := by
    intro n x M t V k a e
    simp only [State.mark, e]
    split
    · exact .inl rfl
    · exact .inr ⟨n, x, M, V, k, a, rfl⟩
  cases h <;> first | exact .inl rfl | exact mark _ _ _ ‹_› rfl
theorem Reached.ordered (G : Γ.Good) (h : Reached Γ H E ω s) (hL : ¬ Lucky Γ H E ω s) : Ordered s := by
  induction h with
  | refl => intro l y r e; cases l <;> cases e
  | @tail s₁ s₂ h₁ h₂ ih =>
    have c := change_of_next Γ H E ω h₂
    have hL₁ : ¬ Lucky Γ H E ω s₁ := fun a => hL (c.extends.lucky a)
    have B := (reaches p Γ G H E ω).2 s₁ h₁
    rcases c.first_cases with e | ⟨n, x, M, V, k, a, e⟩
    · intro l y r e'; exact ih hL₁ l y r (e ▸ e')
    intro l y r e' old c' m M' V' hn fit
    rw [e] at e'
    cases l with
    | cons _ l => exact ih hL₁ l y r (List.cons.inj e').2 old c' m M' V' hn fit
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj e'
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (B.holds x (List.mem_of_getElem? a.proc) _ hn)
      obtain ⟨_, _, _, _, -, -, -, hf, -⟩ := (B.key_spec G hL₁ (stored_mem hv) fit).2.2.2.2 _ _ _ _ _ rfl
      exact hf

theorem Basic.used_view (G : Γ.Good) (B : Basic Γ H E ω s) (hL : ¬ Lucky Γ H E ω s) {sid : Sid p} (fit : sid.1.Fit) {V k}
    (h : (sid, V, k) ∈ s.first) : ∃ j x, s.member sid j = some x ∧ lockView Γ H E s sid <+: V ∧ V <+: x.view ∧
      LockedAt Γ H E sid (lockView Γ H E s sid) := by
  obtain ⟨hl, -, j, v, hs⟩ := B.first.2 sid V k h
  obtain ⟨x, hx, hV, -⟩ := B.said j sid _ hs
  obtain ⟨L, hLV, a⟩ := exists_lockedAt hl
  rw [B.lockView_eq G hL fit hx (hLV.trans hV) a]
  exact ⟨j, x, hx, hLV, hV, a⟩
theorem OnLine.fit {g : ℕ} {sid : Sid p} (h : OnLine g s sid) : sid.1.Fit := by
  obtain ⟨n, hn, -, fit⟩ := h
  obtain ⟨⟨kind, r⟩, M⟩ := sid
  cases kind <;> cases hn <;> exact fit
theorem mem_uses {g : ℕ} {b} : b ∈ (record Γ H E g s).uses ↔
    ∃ sid V k, (sid, V, k) ∈ s.first ∧ OnLine g s sid ∧ b = used Γ H E s sid := by
  constructor
  · intro hb
    obtain ⟨sid, hs, rfl⟩ := List.mem_map.1 hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 hs)
    exact ⟨x.1, x.2.1, x.2.2, List.mem_reverse.1 (List.mem_filter.1 hx).1, by simpa using (List.mem_filter.1 hx).2, rfl⟩
  · rintro ⟨sid, V, k, h, hs, rfl⟩
    exact List.mem_map.2 ⟨sid, List.mem_eraseDups.2 (List.mem_map.2
      ⟨(sid, V, k), List.mem_filter.2 ⟨List.mem_reverse.2 h, by simpa using hs⟩, rfl⟩), rfl⟩
/-- The key generation of a counted run. -/
theorem Counted.key {g N : ℕ} (h : Counted Γ H E g N ω s) : ∃ c r M V rho t i, s.born[g]? = some (⟨.keygen c, r⟩, M) ∧ c.Fit ∧
    (s.stored i (.born c r M V rho t)).isSome ∧ s.Protects (.born c r M V rho t) ∧
    (record Γ H E g s).batches = used Γ H E s (⟨.keygen c, r⟩, M) :: (record Γ H E g s).uses := by
  obtain ⟨-, -, root, e, ⟨hb, fit⟩, ⟨i, hi⟩, hp⟩ := h
  obtain ⟨c, r, M, V, rho, t, e'⟩ := root.root_born
  rw [e] at e' hb
  subst e'
  exact ⟨c, r, M, V, rho, t, i, hb, fit, hi, hp, by simp only [Record.batches, record, hb]; rfl⟩
theorem Counted.mem_batches {g N : ℕ} (h : Counted Γ H E g N ω s) {b} (hb : b ∈ (record Γ H E g s).batches) :
    ∃ sid V k, (sid, V, k) ∈ s.first ∧ sid.1.Fit ∧ b = used Γ H E s sid := by
  obtain ⟨c, r, M, V, rho, t, i, hg, fit, -, -, e⟩ := h.key
  rw [e] at hb
  rcases List.mem_cons.1 hb with rfl | hb
  · obtain ⟨-, V, k, h⟩ := mem_born.1 (List.mem_of_getElem? hg)
    exact ⟨_, V, k, h, fit, rfl⟩
  · obtain ⟨sid, V, k, a, b, c⟩ := mem_uses.1 hb
    exact ⟨sid, V, k, a, b.fit, c⟩
end Gyre.Reshare
