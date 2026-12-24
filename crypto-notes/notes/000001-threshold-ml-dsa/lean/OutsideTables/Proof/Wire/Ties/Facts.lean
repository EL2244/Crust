import OutsideTables.Proof.Wire.Ties.Defs
import OutsideTables.Proof.Wire.Screens.Values

/-! # What the rules of the board give for the last message under a label -/
noncomputable section
namespace OutsideTables.Wire.Ties
open Common Finset Function Classical
open MoulinTables (Name Item Fp)
open Screens (Done Next Inv Stands holds_set mem_note)
variable {p : Profile} {R : Rings p} (C : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ)

structure Tidy (B : Board R) : Prop where
  inv : Inv C Cs cap B
  coin : ∀ l j, j ∈ B.who (.list l) → B.Holds C l.signers (.coin l.coin) ∧ ∀ l', j ∈ B.who (.list l') → l'.coin = l.coin → l' = l
  respond : ∀ l i π v j, j ∈ B.who (.respond l i π v) → ∃ e, j ∈ B.who (.answer l i π v e)
def Listed (B : Board R) (n : Name) : Prop := ∃ l, l.coin = n ∧ Done Cs B (.list l)
def Answered (B : Board R) (n : Name) : Prop := ∃ l i π v e, (l.at i).attempt = n ∧ Done Cs B (.answer l i π v e)
def Responded (B : Board R) (n : Name) : Prop := ∃ l i π v, (l.at i).attempt = n ∧ Done Cs B (.respond l i π v)

variable {C Cs cap} {B B' B'' : Board R} {j : p.Holder} {l : Listing p} {i : ℕ} {π : Pick} {v : Fp} {e : R.L × R.K}
theorem next_trans (a : Next B B') (b : Next B' B'') : Next B B'' where
  key h := (b.key (by rw [a.key h]; exact h)).trans (a.key h)
  jobs _ _ h := b.jobs _ _ (a.jobs _ _ h)
  handed := a.handed.trans b.handed
  who l := (a.who l).trans (b.who l)
  sent l j h := (b.sent l j (a.who l h)).trans (a.sent l j h)
theorem Listed.next {n} (h : Listed Cs B n) (x : Next B B') : Listed Cs B' n := h.imp fun _ h => ⟨h.1, x.done h.2⟩
theorem Answered.next {n} (h : Answered Cs B n) (x : Next B B') : Answered Cs B' n :=
  let ⟨l, i, π, v, e, a, b⟩ := h; ⟨l, i, π, v, e, a, x.done b⟩
theorem Responded.next {n} (h : Responded Cs B n) (x : Next B B') : Responded Cs B' n :=
  let ⟨l, i, π, v, a, b⟩ := h; ⟨l, i, π, v, a, x.done b⟩
theorem tidy_start : Tidy C Cs cap ({} : Board R) :=
  ⟨Screens.inv_start, fun _ _ h => absurd h (notMem_empty _), fun _ _ _ _ _ h => absurd h (notMem_empty _)⟩
theorem Tidy.same (h : Tidy C Cs cap B) (n : Next B B') (w : B'.who = B.who) (k : Screens.Jobs C cap B') : Tidy C Cs cap B' :=
  ⟨h.inv.same n w k, fun l j hj => by rw [w] at hj ⊢; exact (h.coin l j hj).imp_left n.holds, w ▸ h.respond⟩
theorem Tidy.note (h : Tidy C Cs cap B) {L : Label R} (a : B.Allows C Cs cap (.send j L)) (m) : Tidy C Cs cap (B.note j L m) := by
  refine ⟨h.inv.note a m, fun l' j' hj => ?_, fun l' i π v j' hj => ?_⟩
  · rcases mem_note.1 hj with hb | ⟨rfl, rfl⟩
    · refine ⟨(h.coin _ _ hb).1, fun l₂ h₂ k => ?_⟩
      rcases mem_note.1 h₂ with h₂ | ⟨rfl, rfl⟩
      exacts [(h.coin _ _ hb).2 _ h₂ k, absurd hb (a.2.2.2.2.2 _ k.symm)]
    · refine ⟨a.2.2.1, fun l₂ h₂ k => ?_⟩
      rcases mem_note.1 h₂ with h₂ | ⟨-, e⟩
      · exact absurd h₂ (a.2.2.2.2.2 _ k)
      · cases e; rfl
  · rcases mem_note.1 hj with hb | ⟨rfl, rfl⟩
    exacts [(h.respond _ _ _ _ _ hb).imp fun _ k => mem_note.2 (.inl k), a.2.imp fun _ k => mem_note.2 (.inl k)]
/-- A board with the same senders, jobs, key and hand-offs. -/
theorem Tidy.congr (h : Tidy C Cs cap B) (w : B'.who = B.who) (s : B'.sent = B.sent) (k : B'.key = B.key) (b : B'.jobs = B.jobs)
    (c : B'.count = B.count) (d : B.handed ⊆ B'.handed) : Tidy C Cs cap B' ∧ Next B B' :=
  have n : Next B B' := ⟨fun _ => k, by simp [b], d, by simp [w], by simp [s]⟩
  ⟨h.same n w ⟨by rw [b, k]; exact h.inv.jobs.fine, by rw [Screens.attempts, b, c]; exact h.inv.jobs.count⟩, n⟩
theorem Last.done {L : Label R} (h : Last C Cs cap B j L) (m) : Done Cs (B.note j L m) L :=
  ⟨⟨j, mem_note.2 (.inr ⟨rfl, rfl⟩)⟩, fun x hx => mem_note.2 (by
    by_cases c : x = j
    exacts [.inr ⟨c, rfl⟩, .inl (h.2.2 (mem_erase.2 ⟨c, hx⟩))])⟩
theorem Tidy.not_listed (h : Tidy C Cs cap B) (a : Last C Cs cap B j (.list l)) : ¬ Listed Cs B l.coin := by
  rintro ⟨l', k, ⟨j', h'⟩, d⟩
  have S : l'.signers = l.signers := holds_set (h.coin _ _ h').1 (k ▸ a.1.2.2.1)
  exact a.1.2.2.2.2.2 l' k (d (by have := a.1.1; simp only [Label.listing] at this ⊢; rwa [S]))
theorem Tidy.masked (h : Tidy C Cs cap B) (a : j ∈ B.who (.answer l i π v e)) : j ∈ B.who (.mask l i π) :=
  (h.inv.opened _ _ _ _ _ (h.inv.answered _ _ _ _ _ _ a).1).1
/-- Each signer of an attempt stands in a complete Respond on it. -/
theorem Tidy.in_respond (h : Tidy C Cs cap B) (m : j ∈ B.who (.mask l i π)) {l' i' π' v'} (d : Done Cs B (.respond l' i' π' v'))
    (k : (l'.at i').attempt = (l.at i).attempt) : j ∈ B.who (.respond l' i' π' v') := by
  obtain ⟨j', h'⟩ := d.1
  obtain ⟨e', h'⟩ := h.respond _ _ _ _ _ h'
  have S : l'.signers = l.signers := holds_set (h.inv.stands (h.masked h')).1 (k ▸ (h.inv.stands m).1)
  exact d.2 (by have := h.inv.member _ _ m; simp only [Label.listing] at this ⊢; rwa [S])
theorem Tidy.answer_last (h : Tidy C Cs cap B) (a : Last C Cs cap B j (.answer l i π v e)) :
    Stands C B l i ∧ ¬ Answered Cs B (l.at i).attempt ∧ ¬ Responded Cs B (l.at i).attempt := by
  have m := (h.inv.opened _ _ _ _ _ a.1.2.1).1
  refine ⟨h.inv.stands m, ?_, ?_⟩
  · rintro ⟨l', i', π', v', e', k, d⟩
    exact a.1.2.2 _ _ _ _ _ (.inl k) (h.inv.in_answer m d (.inl k))
  · rintro ⟨l', i', π', v', k, d⟩
    obtain ⟨e', h'⟩ := h.respond _ _ _ _ _ (h.in_respond m d k)
    exact a.1.2.2 _ _ _ _ _ (.inl k) h'
theorem Tidy.respond_last (h : Tidy C Cs cap B) (a : Last C Cs cap B j (.respond l i π v)) :
    Stands C B l i ∧ ¬ Responded Cs B (l.at i).attempt ∧ ∀ l' i' π' v' e', (l'.at i').attempt = (l.at i).attempt → Done Cs B (.answer l' i' π' v' e') →
      l' = l ∧ i' = i ∧ π' = π ∧ v' = v := by
  obtain ⟨e, he⟩ := a.1.2
  have m := h.masked he
  have one {l' i' π' v' e'} (k : (l'.at i').attempt = (l.at i).attempt) (h' : j ∈ B.who (.answer l' i' π' v' e')) : l' = l ∧ i' = i ∧ π' = π ∧ v' = v := by
    cases (h.inv.answered _ _ _ _ _ _ he).2 _ _ _ _ _ h' (.inl k); exact ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨h.inv.stands m, ?_, fun l' i' π' v' e' k d => one k (h.inv.in_answer m d (.inl k))⟩
  rintro ⟨l', i', π', v', k, d⟩
  have r := h.in_respond m d k
  obtain ⟨e', h'⟩ := h.respond _ _ _ _ _ r
  obtain ⟨rfl, rfl, rfl, rfl⟩ := one k h'
  exact a.2.1 r
/-- An item has an honest keeper. -/
theorem Given.keeper (g : Given C Cs) (y : Item) : ∃ t, p.keeper y t ∉ C := by
  by_contra! h
  have := card_le_card_of_injOn (s := univ) (t := C) (p.keeper y) (fun t _ => h t) (g.ok.keepers.1 y).injOn
  have := g.helpers
  simp at *; omega

end OutsideTables.Wire.Ties
