import MoulinTables.Proof.Wire.Ends.Outcomes

/-! # What the desk and the vault keep -/
noncomputable section
namespace MoulinTables.Wire.Ends
open Common Common.KeyOnly Finset Function Classical Book
open MoulinCores (Chal)
variable {p : Profile} {R : Rings p} {C : Finset p.Party} {g : Bytes → Out} {key : Key}

theorem position_at {v : View p} {i} (h : i < v.list.positions.length) : v.list.positions[i]? = some (position v i) := by
  simp [position, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
theorem position_list {v w : View p} (h : v.list = w.list) (i) : position v i = position w i := by simp [position, h]
theorem done_next (o : Open p) (toss reply more) : done (next o toss reply more) = o.view.total := by simp [done, View.total]
theorem sent_next (o : Open p) (toss reply more) : sent (next o toss reply more) = done o.view := by simp [sent, done]
theorem done_le (v : View p) : done v ≤ v.total := by
  rcases v.steps.eq_nil_or_concat with e | ⟨s, x, e⟩ <;> simp [done, View.total, e]
theorem before_next {o : Open p} (h : o.view.steps = [] → o.view.toss = 0) (toss reply more) : before (next o toss reply more) = o.view := by
  obtain ⟨⟨l, t, s⟩, c, n⟩ := o
  by_cases e : s = []
  · subst e; simp only [before]; rw [if_pos (by simp), show t = 0 from h rfl]
  · rw [before, if_neg (by have := List.length_pos_iff.2 e; simp; omega)]; simp [e]
theorem Picked.grown {V V' : Vault p} {v c} (h : Picked g key V v c) (e : ∀ z y, V.shifts z = some y → V'.shifts z = some y) : Picked g key V' v c :=
  ⟨h.1, fun i hi => (h.2 i hi).imp fun _ a => ⟨e _ _ a.1, a.2⟩⟩
theorem Picked.take {V : Vault p} {v w c c'} (h : Picked g key V v c) (h' : Picked g key V w c') (l : w.list = v.list) (t : c' ≠ [] → w.toss = v.toss)
    (n : c'.length ≤ c.length) : c' = c.take c'.length := by
  refine List.ext_getElem (by simp [n]) fun i a b => ?_
  obtain ⟨y, e, f⟩ := h.2 i (by omega); obtain ⟨y', e', f'⟩ := h'.2 i a
  rw [t (List.ne_nil_of_length_pos (by omega)), l, e] at e'
  rw [l, position_list l, ← Option.some.inj e', f] at f'
  simpa using (Option.some.inj f').symm
theorem Picked.unique {V : Vault p} {v c c'} (h : Picked g key V v c) (h' : Picked g key V v c') : c' = c := by
  rw [h.take h' rfl (fun _ => rfl) (by rw [h.1, h'.1]), h'.1, ← h.1, List.take_length]
/-- Where all parties may reclaim, the invariant reads no record. -/
theorem local_congr {B B' : Book p} (h : B.Local C univ) (hm : B'.mark = B.mark) (hc : B'.called = B.called) (hl : B'.lists = B.lists)
    (h₁ : B'.made = B.made) (h₂ : B'.committed = B.committed) : B'.Local C univ := by
  refine ⟨?_, ?_, ?_, hc ▸ h.once, hc ▸ h.before, ?_, fun j hj => (hj (mem_univ _)).elim, ?_, fun j hj => (hj (mem_univ _)).elim,
    fun j hj => (hj (mem_univ _)).elim, hc ▸ h.single⟩
  · rw [hm, h₁]; exact h.honest
  · rw [hm, h₂]; exact h.free
  · rw [hm, hc, h₂]; exact h.called
  · rw [hm, hc, hl]; exact h.opened
  · rw [hm, hc]; exact h.masked

/-- The invariant, from the parts that `Local` does not give. -/
theorem Kept.of {s : State R} (keyed : ∀ k ∈ s.desk.book.key, k = key.pub) (loc : s.desk.book.Local C univ)
    (marks : ∀ j y, s.desk.book.mark j y ≠ none → j ∈ p.preparers \ C ∧ y ∈ s.desk.book.made ∧ s.desk.named (some y) ≠ none ∧
      s.desk.named none ≠ none ∧ s.desk.book.key ≠ none)
    (committed : (∀ j a, (j, a) ∈ s.desk.committed → a ∈ s.desk.book.committed ∧ s.desk.book.mark j (.attempt a) ≠ none) ∧
      ∀ a ∈ s.desk.book.committed, ∃ j, (j, a) ∈ s.desk.committed)
    (called : ∀ j v, v ∈ s.desk.book.called j → (∀ y, Names v.list y → s.desk.book.mark j y ≠ none) ∧ (v.steps = [] → v.toss = 0) ∧
      (v.steps.flatMap (·.1)).length = done v ∧ ∃ chals, Picked g key s.vault v chals)
    (chain : ∀ j v v', v ∈ s.desk.book.called j → v' ∈ s.desk.book.called j → v.list.coin = v'.list.coin →
      v.steps.length ≤ v'.steps.length → v.steps <+: v'.steps ∧ (v.steps ≠ [] → v.toss = v'.toss))
    (lists : ∀ j n o, s.desk.book.lists j n = some o → (∀ v ∈ s.desk.book.called j, v.list.coin = n → v.steps.length ≤ o.view.steps.length) ∧
      Picked g key s.vault o.view o.chals ∧ o.sent = done o.view ∧
      ∀ i < o.sent, ∃ v ∈ s.body j n i, v ∈ s.desk.book.called j ∧ v.list = o.view.list ∧ v.steps ≠ [] ∧ Released v i) : Kept C g key s := by
  refine ⟨keyed, loc, marks, committed, fun j v e => ?_, fun j v v' e e' a => ⟨loc.once j v e v' e' a, chain j v v' e e' a⟩, fun j n o e => ?_,
    fun j v i e m => ?_⟩
  · obtain ⟨a, -, b, c, d, t, -⟩ := loc.called j v e
    obtain ⟨x, y, z, w⟩ := called j v e
    refine ⟨a, b.1, b.2.1, b.2.2.2.1, b.2.2.2.2, x, d, y, ?_, t, z, w⟩
    rcases v.steps.eq_nil_or_concat' with u | ⟨l, x, u⟩
    · rw [before, if_pos (by simp [u])]; exact c
    · have := loc.before j v e l x u
      by_cases n : l = []
      · rw [before, if_pos (by simp [u, n])]; exact c
      · rw [before, if_neg (by have := List.length_pos_iff.2 n; simp [u]; omega), u, List.dropLast_concat]; rwa [if_neg n] at this
  · obtain ⟨a, b, c, -, -, d⟩ := loc.opened j n o e
    obtain ⟨x, y, z, w⟩ := lists j n o e
    exact ⟨b, a, x, y, z, fun i lo hi => by rw [(d i _ (position_at hi)).2, if_neg (by omega)], w⟩
  · have hi : i < v.total := m.2
    rcases loc.masked j v e i hi _ (Listing.at_kit (position_at (hi.trans_le (loc.called j v e).2.2.2.2.2.1))) with a | a
    exacts [⟨_, a, .inr rfl⟩, ⟨_, a, .inl rfl⟩]

/-- What stood keeps its value. -/
structure Stable (s s' : State R) : Prop where
  key : s.desk.book.key ≠ none → s'.desk.book.key = s.desk.book.key
  named : ∀ k, s.desk.named k ≠ none → s'.desk.named k = s.desk.named k
  nonces : ∀ a, .attempt a ∈ s.desk.book.made → s'.vault.nonces a = s.vault.nonces a
  kits : ∀ a, .kit a ∈ s.desk.book.made → s'.vault.kits a = s.vault.kits a
  coins : ∀ a, .coin a ∈ s.desk.book.made → s'.vault.coins a = s.vault.coins a
  shifts : ∀ z y, s.vault.shifts z = some y → s'.vault.shifts z = some y
  noise : ∀ a ∈ s.desk.book.committed, s'.noise a = s.noise a
  made : s.desk.book.made ⊆ s'.desk.book.made
  marks : ∀ j y, s.desk.book.mark j y ≠ none → s'.desk.book.mark j y ≠ none
variable {s s' : State R} {B : Board R}
theorem Stable.list (t : Stable s s') (k : Kept C g key s) {j} {l : Listing p} (h : ∀ y, Names l y → s.desk.book.mark j y ≠ none) (c) :
    listJob key s'.desk s'.vault l c = listJob key s.desk s.vault l c := by
  have m (y) (e : Names l y) := k.marks j y (h y e)
  obtain ⟨-, c₁, -, c₂, c₃⟩ := m _ (.inl rfl)
  simp only [listJob, values, Desk.setting, Desk.at', t.key c₃, t.named _ c₂, t.coins _ c₁]
  congr 2
  · funext x; split_ifs with e; exacts [by rw [t.named _ (m x e).2.2.1], rfl]
  · funext a; split_ifs with e; exacts [by rw [t.nonces _ (m _ e).2.1], rfl]
  · funext a; split_ifs with e; exacts [by rw [e, t.coins _ c₁], rfl]
  · funext a; split_ifs with e; exacts [by rw [t.nonces _ (m _ e).2.1], rfl]
  · funext a; split_ifs with e; exacts [by rw [t.kits _ (m _ e).2.1], rfl]
  · funext a; split_ifs with e; exacts [by rw [t.kits _ (m _ e).2.1], rfl]
theorem Stable.commit (t : Stable s s') (k : Kept C g key s) {j a} (h : s.desk.book.mark j (.attempt a) ≠ none) (y) :
    commitJob s'.desk s'.vault y a = commitJob s.desk s.vault y a := by
  obtain ⟨-, c₁, c₂, -, c₃⟩ := k.marks j _ h
  simp only [commitJob, Desk.setting, Desk.at', t.key c₃, t.nonces _ c₁]
  congr 2
  funext x; split_ifs with e; exacts [by rw [e, t.named _ c₂], rfl]
/-- The jobs on the board keep their form. -/
theorem Stable.jobs (t : Stable s s') (k : Kept C g key s) (f : Follows g key s B) :
    (∀ l, ∀ J ∈ B.jobs l, J = jobOf key s'.desk s'.vault s'.noise J.setting.chals l ∧
      match l with | .step v => Picked g key s'.vault v J.setting.chals | _ => J.setting.chals = []) ∧
    ∀ l, ∀ J ∈ B.bases l, J = listJob key s'.desk s'.vault l [] := by
  refine ⟨fun l J e => ?_, fun l J e => ?_⟩
  · obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.2 (mt (f.jobs l).1.2 (by simp [show B.jobs l = _ from e]))
    obtain ⟨a, b⟩ := (f.jobs l).2 J e
    cases l with
    | commit x =>
      obtain ⟨c, d⟩ := k.committed.1 j x ((f.commits j x).1 hj)
      exact ⟨by simp only [jobOf] at a ⊢; rw [t.noise x c, t.commit k d]; exact a, b⟩
    | list x => exact ⟨by simp only [jobOf] at a ⊢; rw [t.list k (k.called j _ ((f.lists j x).1 hj)).2.2.2.2.2.1]; exact a, b⟩
    | step v => exact ⟨by simp only [jobOf] at a ⊢; rw [t.list k (k.called j _ ((f.steps j v).1 hj).2).2.2.2.2.2.1]; exact a, b.grown t.shifts⟩
  · obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.2 (mt (f.bases l).1.2 (by simp [show B.bases l = _ from e]))
    rw [t.list k (k.called j _ ((f.lists j l).1 hj)).2.2.2.2.2.1]; exact (f.bases l).2 J e

/-- A step in which nobody sends on a view. -/
theorem Kept.quiet (k : Kept C g key s) (t : Stable s s') (f : Fades C univ s.desk.book s'.desk.book) (keyed : ∀ k ∈ s'.desk.book.key, k = key.pub)
    (marks : ∀ j y, s'.desk.book.mark j y ≠ none → s.desk.book.mark j y ≠ none ∨
      j ∈ p.preparers \ C ∧ s'.desk.named (some y) ≠ none ∧ s'.desk.named none ≠ none ∧ s'.desk.book.key ≠ none)
    (committed : (∀ j a, (j, a) ∈ s'.desk.committed → (j, a) ∈ s.desk.committed ∨ a ∈ s'.desk.book.committed ∧ s.desk.book.mark j (.attempt a) ≠ none) ∧
      ∀ a ∈ s'.desk.book.committed, ∃ j, (j, a) ∈ s'.desk.committed) (body : s'.body = s.body) : Kept C g key s' := by
  refine .of keyed (k.loc.fades f) (fun j y e => ?_) ⟨fun j a e => ?_, committed.2⟩ (fun j v e => ?_) (fun j v v' e e' a => ?_) fun j n o e => ?_
  · rcases marks j y e with a | a
    · obtain ⟨b, c, d, x, z⟩ := k.marks j y a
      exact ⟨b, t.made c, by rwa [t.named _ d], by rwa [t.named _ x], by rwa [t.key z]⟩
    · exact ⟨a.1, (f.honest j y e).2, a.2⟩
  · rcases committed.1 j a e with b | b
    · exact ⟨f.committed (k.committed.1 j a b).1, t.marks _ _ (k.committed.1 j a b).2⟩
    · exact ⟨b.1, t.marks _ _ b.2⟩
  · obtain ⟨-, -, -, -, -, a, -, b, -, -, c, d, x⟩ := k.called j v (f.called ▸ e)
    exact ⟨fun y z => t.marks _ _ (a y z), b, c, d, x.grown t.shifts⟩
  · exact (k.chain j v v' (f.called ▸ e) (f.called ▸ e') a).2
  · obtain ⟨-, -, a, b, c, -, d⟩ := k.lists j n o (f.lists j n o e).1
    rw [f.called, body]; exact ⟨a, b.grown t.shifts, c, d⟩
theorem Inv.quiet (h : Inv C g key s B) (t : Stable s s') (f : Fades C univ s.desk.book s'.desk.book) (keyed : ∀ k ∈ s'.desk.book.key, k = key.pub)
    (marks : ∀ j y, s'.desk.book.mark j y ≠ none → s.desk.book.mark j y ≠ none ∨
      j ∈ p.preparers \ C ∧ s'.desk.named (some y) ≠ none ∧ s'.desk.named none ≠ none ∧ s'.desk.book.key ≠ none)
    (c₁ : s'.desk.committed = s.desk.committed) (c₂ : s'.desk.book.committed = s.desk.book.committed) (body : s'.body = s.body) :
    Inv C g key s' B := by
  obtain ⟨k, o⟩ := h
  have jb := t.jobs k o
  refine ⟨k.quiet t f keyed marks ⟨fun j a e => .inl (c₁ ▸ e), by rw [c₁, c₂]; exact k.committed.2⟩ body, c₁ ▸ o.commits, f.called ▸ o.lists,
    f.called ▸ o.steps, fun j n => ⟨f.called ▸ (o.last j n).1, fun x e => (o.last j n).2 x (f.lists j n x e).1⟩, f.called ▸ o.masked,
    fun l => ⟨(o.jobs l).1, jb.1 l⟩, fun l => ⟨(o.bases l).1, jb.2 l⟩⟩

end MoulinTables.Wire.Ends
