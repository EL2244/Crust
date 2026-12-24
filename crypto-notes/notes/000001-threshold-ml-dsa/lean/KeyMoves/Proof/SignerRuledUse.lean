import KeyMoves.Proof.SignerPlan
import MoulinTables.Proof.Use.Strong
import MoulinTables.Proof.Ruled.Top

/-! # The rules of use hold book by book, under one cap on commitments -/
noncomputable section
namespace ManyBooks
open Common Common.KeyOnly Common.Ladder Function Classical MoulinTables MoulinTables.Ruled
open KeyMoves (Crew CrewCalls VaultCalls Books aroundAll gameMany)
open scoped ENNReal
variable {ι : Type} {s : ι → Crew} {α β : Type} {Q : ℕ} {H : Bytes → Out} {k : Public}

abbrev Rep (s : ι → Crew) := Two (fun _ : Bytes => Out) (KeyMoves.VaultCalls.Reply s)
variable (s Q) in
/-- A call of one book as a call among all. -/
def emb (i : ι) : (y : Bytes ⊕ Ask (s i).p) → CodeAll s (Two (fun _ => Out) Ask.Reply y)
  | .inl y => call (R := Rep s) (.inl y)
  | .inr y => call (R := Rep s) (.inr ⟨i, y⟩)
variable (s Q) in
def books : (x : Bytes ⊕ CrewCalls s) → Books s → CodeAll s (Two (fun _ => Out) (KeyMoves.CrewCalls.Reply s) x × Books s)
  | .inl x, B => (·, B) <$> call (R := Rep s) (.inl x)
  | .inr ⟨i, x⟩, B => (fun r => (r.1, update B.1 i r.2, B.2 + r.2.tries - (B.1 i).tries)) <$>
    (Book.step (s i).C (s i).C' (Q - B.2 + (B.1 i).tries) x (B.1 i)).via (emb s i)
theorem aroundAll_eq (A : KeyMoves.Forger s α) : aroundAll s Q A = A.serve (books s Q) (fun _ => {}, 0) := rfl

variable (Q H k) in
/-- Each call of a vault keeps the rules of its record, and at most `a` commitments are left. -/
def KeepsAll : CodeAll s α → ((i : ι) → Seen₃ (s i).p) → ℕ → Prop
  | .ret _, _, _ => True
  | .draw _ f, z, a => ∀ b, KeepsAll (f b) z a
  | .ask (.inl x) f, z, a => KeepsAll (f (H x)) z a
  | .ask (.inr x) f, z, a => (z x.1).Rules Q x.2.use ∧ (commits s x).toNat ≤ a ∧ ∀ r o, (z x.1).Gives H k x.2 r o →
      KeepsAll (f r) (update z x.1 ((z x.1).note x.2.use (x.2.up r) o)) (a - (commits s x).toNat)

theorem note_tries {i : ι} (t : Seen₃ (s i).p) (x : Ask (s i).p) (r o) : (t.note x.use r o).tries = t.tries + (commits s ⟨i, x⟩).toNat := by
  cases x <;> rfl
theorem rules_cap {i : ι} {t : Seen₃ (s i).p} {x : Ask (s i).p} {Q' : ℕ} (h : t.Rules Q' x.use) (le : Q' ≤ Q) (top : t.tries ≤ Q') :
    t.Rules Q x.use ∧ t.tries + (commits s ⟨i, x⟩).toNat ≤ Q' := by
  cases x
  case commit => exact ⟨⟨h.1, h.2.1, h.2.2.1.trans_le le, h.2.2.2⟩, h.2.2.1⟩
  all_goals exact ⟨h, top⟩
theorem keeps_emb {i : ι} {Q' t₀ : ℕ} (le : Q' ≤ Q) (f : β → CodeAll s α) (c : Code (s i).p β) (z : (i : ι) → Seen₃ (s i).p) (t : Seen₃ (s i).p)
    (low : t₀ ≤ t.tries) (top : t.tries ≤ Q') (h : Abides (strongUser Q' H k)
      (fun r t' => t₀ ≤ t'.tries → t'.tries ≤ Q' → KeepsAll Q H k (f r) (update z i t') (Q' - t'.tries)) c t) :
    KeepsAll Q H k ((c.via (emb s i)).bind f) (update z i t) (Q' - t.tries) := by
  induction c generalizing t with
  | ret a => exact h low top
  | draw p g ih => exact fun b => ih b t low top (h b)
  | ask x g ih =>
    rcases x with x | x
    · exact ih _ t low top (h _ rfl)
    obtain ⟨a, b⟩ := rules_cap h.1 le top
    refine ⟨by simpa only [update_self] using a, by omega, fun r o e => ?_⟩
    simp only [update_self, update_idem] at e ⊢
    have n := note_tries t x (x.up r) o
    have := ih r _ (by omega) (by omega) (h.2 r _ ⟨o, e, rfl⟩)
    rwa [n, Nat.sub_add_eq] at this
/-- One call of a book keeps the rules, under any cap. -/
theorem step_abides {p : Profile} {C C' : Finset p.Party} (ok : p.Ok) (hC : C ⊆ C') (hf : C'.card ≤ p.f) (Q : ℕ) (x : Call p) {B : Book p} {t : Seen₃ p}
    (h : B.Sound C C' ∧ Linked C' H k B t) : Abides (strongUser Q H k) (fun o t => o.2.Sound C C' ∧ Linked C' H k o.2 t) (Book.step C C' Q x B) t := by
  unfold Book.step
  split
  · next k' e => rw [h.2.key k' e]; exact (follows_strong ok hC hf).act ok hC hf h.1 h.2 x
  · split
    · simp only [Abides.ite_iff, Abides.map_iff, Abides.pure_iff]
      exact ⟨fun _ => h, fun _ => ⟨trivial, fun r _ ⟨_, g, e⟩ => e ▸ ⟨h.1.fades (.grow h.1.toLocal rfl rfl rfl rfl (fun _ e => e) fun _ e => e),
        { h.2 with
          key := fun k' z => g.elim (fun g => by cases g.symm.trans z) fun g => Option.some.inj (z.symm.trans g)
          masks := { h.2.masks with } }⟩⟩⟩
    · exact h
theorem keeps_around {rank} (ok : ∀ i, (s i).Ok rank) (A : KeyMoves.Forger s α) : KeepsAll Q H k (aroundAll s Q A) (fun _ => {}) Q := by
  suffices ∀ (B : Books s) z, (∀ i, ((B.1 i).Sound (s i).C (s i).C' ∧ Linked (s i).C' H k (B.1 i) (z i)) ∧ (B.1 i).tries ≤ B.2) → B.2 ≤ Q →
      KeepsAll Q H k (A.serve (books s Q) B) z (Q - B.2) from this (fun _ => {}, 0) _ (fun i => ⟨⟨Book.Sound.first (ok i).1 (ok i).2.2.1 (ok i).2.2.2,
        by simp, by simp, by simp, by simp, by simp, rfl, by simp, by simp, ⟨by simp, by simp⟩, by simp⟩, le_rfl⟩) (Nat.zero_le _)
  induction A with
  | ret a => exact fun _ _ _ _ => trivial
  | draw p f ih => exact fun B z a b c => ih c B z a b
  | ask x f ih =>
    intro B z inv top
    rcases x with x | ⟨i, x⟩
    · exact ih _ B z inv top
    have e := (inv i).1.2.tries
    have le := (inv i).2
    have := keeps_emb (H := H) (k := k) (t₀ := (B.1 i).tries) (Q' := Q - B.2 + (B.1 i).tries) (Q := Q) (by omega)
      (fun r : x.Reply × Book (s i).p => (f r.1).serve (books s Q) (update B.1 i r.2, B.2 + r.2.tries - (B.1 i).tries))
      (Book.step (s i).C (s i).C' (Q - B.2 + (B.1 i).tries) x (B.1 i)) z (z i) e.ge (by omega)
      ((step_abides (ok i).1 (ok i).2.2.1 (ok i).2.2.2 _ x (inv i).1).mono fun r t h low up => by
        have e' := h.2.tries
        have := ih r.1 (update B.1 i r.2, B.2 + r.2.tries - (B.1 i).tries) (update z i t) (fun j => by
          by_cases n : j = i
          · subst n; simp only [update_self]; exact ⟨h, by omega⟩
          · simp only [update_of_ne n]; exact ⟨(inv j).1, by have := (inv j).2; omega⟩) (by show _ - _ ≤ _; omega)
        rwa [show Q - (update B.1 i r.2, B.2 + r.2.tries - (B.1 i).tries).2 = Q - B.2 + (B.1 i).tries - t.tries by show _ - (_ - _) = _; omega] at this)
    rw [update_eq_self, show Q - B.2 + (B.1 i).tries - (z i).tries = Q - B.2 by omega] at this
    rw [Prog.serve, books, Law.map_bind]
    exact this

end ManyBooks
