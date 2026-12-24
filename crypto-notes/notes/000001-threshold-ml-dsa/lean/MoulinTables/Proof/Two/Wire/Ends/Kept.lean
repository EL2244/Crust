import MoulinTables.Proof.Two.Wire.Ends.Outcomes

/-! # What the desk and the vault keep in two rounds -/
noncomputable section
namespace MoulinTables.Two.Wire.Ends
open Common Common.KeyOnly Finset Function Classical Book
open MoulinCores (Chal)
variable {p : Profile} {R : Rings p} {C : Finset p.Party} {g : Bytes → Out} {key : Key}

theorem sent_next (o : Open p) (toss more) : sent (next o toss more) = o.view.steps.sum := by simp [sent, next]
theorem total_next (o : Open p) (toss more) : (next o toss more).steps.sum = o.view.steps.sum + more := by simp [next]
theorem before_next {o : Open p} (h : o.view.steps = [] → o.view.toss = 0) (toss more) : before (next o toss more) = o.view := by
  obtain ⟨⟨l, t, s⟩, n⟩ := o
  by_cases e : s = []
  · subst e; simp only [before]; rw [if_pos (by simp [next]), show t = 0 from h rfl]; rfl
  · rw [before, if_neg (by have := List.length_pos_iff.2 e; simp [next]; omega)]; simp [e, next]
theorem names_at {v : View p} {i : ℕ} (h : i < v.list.positions.length) : Names v.list (.attempt (attemptAt v i)) :=
  .inr ⟨v.list.positions[i], List.getElem_mem h, by simp [attemptAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]⟩
theorem Picked.grown {V V' : Vault p} {v c} (h : Picked g key V v c) (e : ∀ z y, V.shifts z = some y → V'.shifts z = some y) : Picked g key V' v c :=
  ⟨h.1, fun i hi => let ⟨x, a, y, b, d⟩ := h.2 i hi; ⟨x, a, y, e _ _ b, d⟩⟩
theorem Picked.take {V : Vault p} {v w c c'} (h : Picked g key V v c) (h' : Picked g key V w c') (l : w.list = v.list) (t : c' ≠ [] → w.toss = v.toss)
    (n : c'.length ≤ c.length) : c' = c.take c'.length := by
  refine List.ext_getElem (by simp [n]) fun i a b => ?_
  obtain ⟨x, d, y, e, f⟩ := h.2 i (by omega); obtain ⟨x', d', y', e', f'⟩ := h'.2 i a
  rw [t (List.ne_nil_of_length_pos (by omega)), l, e] at e'
  rw [l, Option.mem_def, show _ = some x from d] at d'
  rw [l, ← Option.some.inj e', ← Option.some.inj d', f] at f'
  simpa using (Option.some.inj f').symm
theorem Picked.unique {V : Vault p} {v c c'} (h : Picked g key V v c) (h' : Picked g key V v c') : c' = c := by
  rw [h.take h' rfl (fun _ => rfl) (by rw [h.1, h'.1]), h'.1, ← h.1, List.take_length]

/-- What stood keeps its value. -/
structure Stable (s s' : State R) : Prop where
  key : s.desk.book.key ≠ none → s'.desk.book.key = s.desk.book.key
  named : ∀ k, s.desk.named k ≠ none → s'.desk.named k = s.desk.named k
  attempts : ∀ a, .attempt a ∈ s.desk.book.made → s'.vault.attempts a = s.vault.attempts a
  coins : ∀ a, .coin a ∈ s.desk.book.made → s'.vault.coins a = s.vault.coins a
  shifts : ∀ z y, s.vault.shifts z = some y → s'.vault.shifts z = some y
  noise : ∀ a ∈ s.desk.book.committed, s'.noise a = s.noise a
  made : s.desk.book.made ⊆ s'.desk.book.made
  marks : ∀ j y, s.desk.book.mark j y ≠ none → s'.desk.book.mark j y ≠ none
variable {s s' : State R} {B : Board R}
theorem only_congr {T : Item → Prop} {V V' : Vault p} (a : ∀ a, T (.attempt a) → V'.attempts a = V.attempts a)
    (c : ∀ n, T (.coin n) → V'.coins n = V.coins n) : only T (values (R := R) key V') = only T (values key V) := by
  simp only [only, values]
  congr 1 <;> funext x <;> split_ifs with e <;> first | rfl | rw [a _ e] | rw [c _ e]
theorem Stable.list (t : Stable s s') (k : Kept C g key s) {j} {l : Listing p} (h : ∀ y, Names l y → s.desk.book.mark j y ≠ none) (c) :
    listJob key s'.desk s'.vault l c = listJob key s.desk s.vault l c := by
  have m (y) (e : Names l y) := k.marks j y (h y e)
  obtain ⟨-, c₁, -, c₂, c₃⟩ := m _ (.inl rfl)
  simp only [listJob, Desk.setting, Desk.at', t.key c₃, t.named _ c₂, t.coins _ c₁]
  rw [only_congr (fun a e => t.attempts _ (m _ e).2.1) fun a e => t.coins _ (m _ e).2.1]
  congr 2
  funext x; split_ifs with e; exacts [by rw [t.named _ (m x e).2.2.1], rfl]
theorem Stable.commit (t : Stable s s') (k : Kept C g key s) {j a} (h : s.desk.book.mark j (.attempt a) ≠ none) (y) :
    commitJob key s'.desk s'.vault y a = commitJob key s.desk s.vault y a := by
  obtain ⟨-, c₁, c₂, -, c₃⟩ := k.marks j _ h
  simp only [commitJob, Desk.setting, Desk.at', t.key c₃]
  rw [only_congr (T := (· = .attempt a)) (V := s.vault) (V' := s'.vault) (fun b e => by rw [Item.attempt.inj e]; exact t.attempts _ c₁) nofun]
  congr 2
  funext x; split_ifs with e; exacts [by rw [e, t.named _ c₂], rfl]
/-- The jobs on the board, and what they fix, keep their form. -/
theorem Stable.jobs (t : Stable s s') (k : Kept C g key s) (f : Follows g key s B) :
    (∀ l, ∀ J ∈ B.jobs l, J = jobOf key s'.desk s'.vault s'.noise J.setting.chals l ∧
      match l with | .step v => Picked g key s'.vault v J.setting.chals | _ => J.setting.chals = []) ∧
    (∀ l, ∀ J ∈ B.bases l, J = listJob key s'.desk s'.vault l []) ∧
    (∀ a, ∀ F ∈ B.fixed a, F = fixedOf key s' a ∧ ∃ j, s'.desk.book.mark j (.attempt a) ≠ none) ∧
    ∀ n, ∀ F ∈ B.coins n, F = (s'.desk.at' (some (.coin n)), s'.vault.coins n) ∧ ∃ j, s'.desk.book.mark j (.coin n) ≠ none := by
  refine ⟨fun l J e => ?_, fun l J e => ?_, fun a F e => ?_, fun n F e => ?_⟩
  · obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.2 (mt (f.jobs l).1.2 (by simp [show B.jobs l = _ from e]))
    obtain ⟨a, b⟩ := (f.jobs l).2 J e
    cases l with
    | commit x =>
      obtain ⟨c, d⟩ := k.committed.1 j x ((f.commits j x).1 hj)
      exact ⟨by simp only [jobOf] at a ⊢; rw [t.noise x c, t.commit k d]; exact a, b⟩
    | list x => exact ⟨by simp only [jobOf] at a ⊢; rw [t.list k (k.called j _ ((f.lists j x).1 hj)).2.2.1]; exact a, b⟩
    | step v => exact ⟨by simp only [jobOf] at a ⊢; rw [t.list k (k.called j _ ((f.steps j v).1 hj).2).2.2.1]; exact a, b.grown t.shifts⟩
  · obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.2 (mt (f.bases l).1.2 (by simp [show B.bases l = _ from e]))
    rw [t.list k (k.called j _ ((f.lists j l).1 hj)).2.2.1]; exact (f.bases l).2 J e
  · obtain ⟨x, j, y⟩ := (f.fixed a).1 F e
    exact ⟨by rw [fixedOf, t.commit k y]; exact x, j, t.marks _ _ y⟩
  · obtain ⟨x, j, y⟩ := f.coins n F e
    obtain ⟨-, c₁, c₂, -⟩ := k.marks j _ y
    exact ⟨by rw [Desk.at', t.named _ c₂, t.coins _ c₁]; exact x, j, t.marks _ _ y⟩

/-- Nobody sends on a view: lists may be forgotten, and what is spent stays so. -/
structure Fades (B B' : Book p) : Prop where
  called : B'.called = B.called
  lists : ∀ j n o, B'.lists j n = some o → B.lists j n = some o
  spent : ∀ j y, B.mark j y = some .spent → B'.mark j y = some .spent
  committed : B.committed ⊆ B'.committed
theorem Kept.quiet (k : Kept C g key s) (t : Stable s s') (f : Fades s.desk.book s'.desk.book) (keyed : ∀ k ∈ s'.desk.book.key, k = key.pub)
    (marks : ∀ j y, s'.desk.book.mark j y ≠ none → s.desk.book.mark j y ≠ none ∨
      j ∈ p.preparers \ C ∧ y ∈ s'.desk.book.made ∧ s'.desk.named (some y) ≠ none ∧ s'.desk.named none ≠ none ∧ s'.desk.book.key ≠ none)
    (committed : (∀ j a, (j, a) ∈ s'.desk.committed → (j, a) ∈ s.desk.committed ∨ a ∈ s'.desk.book.committed ∧ s.desk.book.mark j (.attempt a) ≠ none) ∧
      ∀ a ∈ s'.desk.book.committed, ∃ j, (j, a) ∈ s'.desk.committed) : Kept C g key s' := by
  refine ⟨keyed, fun j y e => ?_, ⟨fun j a e => ?_, committed.2⟩, fun j v e => ?_, f.called ▸ k.chain, fun j n o e => f.called ▸ k.lists j n o (f.lists j n o e)⟩
  · rcases marks j y e with a | a
    · obtain ⟨b, c, d, x, z⟩ := k.marks j y a
      exact ⟨b, t.made c, by rwa [t.named _ d], by rwa [t.named _ x], by rwa [t.key z]⟩
    · exact a
  · rcases committed.1 j a e with b | b
    · exact ⟨f.committed (k.committed.1 j a b).1, t.marks _ _ (k.committed.1 j a b).2⟩
    · exact ⟨b.1, t.marks _ _ b.2⟩
  · obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, d, x⟩ := k.called j v (f.called ▸ e)
    exact ⟨a₁, a₂, fun y z => t.marks _ _ (a₃ y z), f.spent _ _ a₄, a₅, f.called ▸ a₆, a₇, a₈, d, x.grown t.shifts⟩
theorem Inv.quiet (h : Inv C g key s B) (t : Stable s s') (f : Fades s.desk.book s'.desk.book) (keyed : ∀ k ∈ s'.desk.book.key, k = key.pub)
    (marks : ∀ j y, s'.desk.book.mark j y ≠ none → s.desk.book.mark j y ≠ none ∨
      j ∈ p.preparers \ C ∧ y ∈ s'.desk.book.made ∧ s'.desk.named (some y) ≠ none ∧ s'.desk.named none ≠ none ∧ s'.desk.book.key ≠ none)
    (c₁ : s'.desk.committed = s.desk.committed) (c₂ : s'.desk.book.committed = s.desk.book.committed) : Inv C g key s' B := by
  obtain ⟨k, o⟩ := h
  have jb := t.jobs k o
  exact ⟨k.quiet t f keyed marks ⟨fun j a e => .inl (c₁ ▸ e), by rw [c₁, c₂]; exact k.committed.2⟩, o.whole, c₁ ▸ o.commits, f.called ▸ o.lists,
    f.called ▸ o.steps, fun j n => ⟨f.called ▸ (o.last j n).1, fun x e => (o.last j n).2 x (f.lists j n x e)⟩,
    fun l => ⟨(o.jobs l).1, jb.1 l⟩, fun l => ⟨(o.bases l).1, jb.2.1 l⟩, fun a => ⟨jb.2.2.1 a, f.called ▸ (o.fixed a).2⟩, jb.2.2.2⟩

end MoulinTables.Two.Wire.Ends
