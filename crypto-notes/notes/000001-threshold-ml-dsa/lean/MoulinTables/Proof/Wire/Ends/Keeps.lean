import MoulinTables.Proof.Wire.Ends.Sends

/-! # Each move keeps the invariant, and each of its posts is allowed -/
noncomputable section
namespace MoulinTables.Wire.Ends
open Common Common.KeyOnly Finset Function Classical Book
open MoulinCores (Chal)
variable {p : Profile} {R : Rings p} {C C' F : Finset p.Party} {Q : ℕ} {g : Bytes → Out} {key : Key} {s : State R} {B : Board R}

/-- Marks fade, or lists are forgotten. -/
theorem Inv.fades (h : Inv C g key s B) {B' : Book p} {V' : Vault p} (gr : Grown s.vault V') (f : Fades C univ s.desk.book B') (hk : B'.key = s.desk.book.key)
    (h₁ : B'.made = s.desk.book.made) (h₂ : B'.committed = s.desk.book.committed) (hm : ∀ j y, B'.mark j y ≠ none ↔ s.desk.book.mark j y ≠ none) :
    Inv C g key { s with desk := { s.desk with book := B' }, vault := V' } B :=
  h.quiet ⟨fun _ => hk, fun _ _ => rfl, fun _ _ => by rw [gr.1], fun _ _ => by rw [gr.1], fun _ _ => by rw [gr.1], gr.2, fun _ _ => rfl, h₁.ge,
    fun j y => (hm j y).2⟩ f (hk ▸ h.1.keyed) (fun j y e => .inl ((hm j y).1 e)) rfl h₂ rfl
theorem leave_marks (B : Book p) (j n keep l y) : (B.leave j n keep).mark l y ≠ none ↔ B.mark l y ≠ none := by
  rw [leave_mark]; simp only [In]; grind
theorem one_marks (B : Book p) {j y} (m) (e : B.mark j y ≠ none) (l z) :
    (B.setMarks j (update (B.mark j) y (some m))).mark l z ≠ none ↔ B.mark l z ≠ none := by
  rw [setMarks_mark]; simp only [update_apply]; grind
/-- A new item is made. -/
theorem Inv.makes (h : Inv C g key s B) (y : Item) (V' : Vault p) (a : ∀ a, .attempt a ∈ s.desk.book.made → V'.nonces a = s.vault.nonces a)
    (b : ∀ a, .kit a ∈ s.desk.book.made → V'.kits a = s.vault.kits a) (c : ∀ a, .coin a ∈ s.desk.book.made → V'.coins a = s.vault.coins a)
    (d : V'.shifts = s.vault.shifts) :
    Inv C g key { s with desk := { s.desk with book := { s.desk.book with made := insert y s.desk.book.made } }, vault := V' } B :=
  h.quiet ⟨fun _ => rfl, fun _ _ => rfl, a, b, c, fun _ _ e => d ▸ e, fun _ _ => rfl, Set.subset_insert .., fun _ _ e => e⟩
    (.grow h.1.loc rfl rfl rfl rfl (Set.subset_insert ..) fun _ e => e) h.1.keyed (fun _ _ e => .inl e) rfl rfl rfl

theorem keeps_call (h : Inv C g key s B) {x : Call p} (named) (hx : s.desk.Admits x) {r B' V'}
    (go : Goes g key (half key) C C' Q s.desk.book s.vault x r B' V') : let n := s.desk.note named B' x r
    match n.2 with
    | none => Inv C g key { s with desk := n.1, vault := V' } B
    | some (j, l, chals) => let J := jobOf key n.1 V' s.noise chals l
      B.Allows C (.send j l J) ∧ ∀ M, Joins B M j l → Inv C g key { s with desk := n.1, vault := V', body := bodies s.body j l } (B.note M j l J) := by
  have lo := h.1.loc
  have close (j n) {V'} (gr : Grown s.vault V') := h.fades gr (.close lo j n) rfl rfl rfl (leave_marks _ _ _ _)
  have held {j y B'} (f : Fades C univ s.desk.book B') (hk : B'.key = s.desk.book.key) (h₁ : B'.made = s.desk.book.made)
      (h₂ : B'.committed = s.desk.book.committed) (hm : ∀ l z, s.desk.book.mark l z ≠ none → B'.mark l z ≠ none)
      (hn : ∀ l z, B'.mark l z ≠ none → s.desk.book.mark l z ≠ none ∨ l = j ∧ z = y ∧ j ∈ p.preparers \ C ∧ s.desk.book.key ≠ none) :
      Inv C g key { s with desk := (s.desk.note named B' (.hold j y) ()).1 } B := by
    refine h.quiet ⟨fun _ => hk, fun k e => ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ e => e, fun _ _ => rfl, h₁.ge, hm⟩ f
      (hk ▸ h.1.keyed) (fun l z e => (hn l z e).imp id ?_) rfl h₂ rfl
    · obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 e
      simp [Desk.note, e]
    · rintro ⟨rfl, rfl, a, b⟩
      have e : B'.mark l z ≠ none := e
      exact ⟨a, by simp [Desk.note, e], by simp [Desk.note, e], hk ▸ b⟩
  cases go with
  | refused =>
    cases x with
    | hold j y => exact held (.grow lo rfl rfl rfl rfl subset_rfl subset_rfl) rfl rfl rfl (fun _ _ e => e) fun _ _ e => .inl e
    | _ => exact h
  | known => exact h
  | key e =>
    refine h.quiet ⟨fun a => (a e).elim, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ e => e, fun _ _ => rfl, subset_rfl,
      fun _ _ e => e⟩ (.grow lo rfl rfl rfl rfl subset_rfl subset_rfl) (fun k a => ?_) (fun _ _ e => .inl e) rfl rfl rfl
    have a : (if KeyTest key.2 then some key.pub else none) = some k := a
    split_ifs at a; exact (Option.some.inj a).symm
  | nonce _ e => exact h.makes _ _ (fun a u => update_of_ne (by rintro rfl; exact e u) ..) (fun _ _ => rfl) (fun _ _ => rfl) rfl
  | kit _ e => exact h.makes _ _ (fun _ _ => rfl) (fun a u => update_of_ne (by rintro rfl; exact e u) ..) (fun _ _ => rfl) rfl
  | coin _ e => exact h.makes _ _ (fun _ _ => rfl) (fun _ _ => rfl) (fun a u => update_of_ne (by rintro rfl; exact e u) ..) rfl
  | commit | ask | reclaim => exact hx.elim
  | plus _ gr => exact h.fades gr (.grow lo rfl rfl rfl rfl subset_rfl subset_rfl) rfl rfl rfl fun _ _ => .rfl
  | hold a b c d =>
    refine held (Fades.one lo s.desk.book.took ⟨(mem_sdiff.1 b).2, c⟩ (by simp [In, d]) (by simp [d]) (by rintro a rfl; simp)) rfl rfl rfl
      (fun l z e => ?_) fun l z e => ?_ <;> simp only [setMarks_mark, update_apply] at * <;> grind
  | take a b =>
    exact h.fades (.refl _) (Fades.one lo _ (lo.honest _ _ (by simp [a])) (by simp [In, a]) (by simp [a]) (by rintro a ⟨⟩ _; exact b)) rfl rfl rfl
      (one_marks _ _ (by simp [a]))
  | list t => exact list_allowed h t (sends_list h.1 t rfl rfl rfl rfl rfl rfl)
  | complete t => exact list_allowed h t (sends_list h.1 t rfl rfl rfl rfl rfl rfl)
  | shut _ _ gr => exact close _ _ gr
  | step ho st gr hc pk =>
    have u := sends_step h.1 ho st gr hc pk rfl rfl rfl rfl rfl rfl
    have e := u.lists _ _ |>.trans (if_pos ⟨rfl, (h.1.lists _ _ _ ho).1.symm⟩)
    simp only [Desk.note, e, Option.map_some]
    exact step_allowed h ho st u
  | @masks j n toss reply more o chals _ _ _ ho st gr hc pk =>
    have u (r) := sends_step (B' := (s.desk.book.stepped j n o toss reply more chals).note n r) h.1 ho st gr hc pk rfl rfl rfl rfl rfl rfl
    have e (r) := (u r).lists _ _ |>.trans (if_pos ⟨rfl, (h.1.lists _ _ _ ho).1.symm⟩)
    simp only [Desk.note, e, Option.map_some]
    exact step_allowed h ho st (u _)
  | close => exact close _ _ (.refl _)
  | spendIn => exact close _ _ (.refl _)
  | spend a b => exact h.fades (.refl _) (Fades.one lo s.desk.book.took (lo.honest _ _ a) b (fun _ => rfl) (by simp)) rfl rfl rfl (one_marks _ _ a)
  | restart =>
    refine h.fades (.refl _) (.restart lo _) rfl rfl rfl fun l z => ?_
    show (s.desk.book.setMarks _ _).mark l z ≠ none ↔ _
    rw [setMarks_mark]; split_ifs with e <;> simp [e]

theorem keeps_commit (h : Inv C g key s B) {j a} (w : s.desk.Waits j a) {B' : Book p}
    (hB : B' = s.desk.book ∨ B' = { s.desk.book with committed := insert a s.desk.book.committed, tries := s.desk.book.tries + 1 })
    (ha : a ∈ B'.committed) {y} (hy : y = s.noise ∨ a ∉ s.desk.book.committed ∧ ∃ z, y = update s.noise a z) :
    let J := commitJob s.desk s.vault (y a) a
    B.Allows C (.send j (.commit a) J) ∧ ∀ M, Joins B M j (.commit a) →
      Inv C g key { s with desk := { s.desk with book := B', committed := insert (j, a) s.desk.committed }, noise := y } (B.note M j (.commit a) J) := by
  intro J
  obtain ⟨k, f⟩ := h
  have mk : s.desk.book.mark j (.attempt a) ≠ none := by simp [w.1]
  have sub : s.desk.book.committed ⊆ B'.committed := by rcases hB with rfl | rfl; exacts [subset_rfl, Set.subset_insert ..]
  have same : B'.key = s.desk.book.key ∧ B'.made = s.desk.book.made ∧ B'.mark = s.desk.book.mark ∧ B'.called = s.desk.book.called ∧
    B'.lists = s.desk.book.lists ∧ B'.records = s.desk.book.records := by rcases hB with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := same
  set s' : State R := { s with desk := { s.desk with book := B', committed := insert (j, a) s.desk.committed }, noise := y }
  have t : Stable s s' := ⟨fun _ => e₁, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ e => e, fun b e => by
    rcases hy with rfl | ⟨n, z, rfl⟩
    exacts [rfl, update_of_ne (by rintro rfl; exact n e) ..], e₂.ge, fun _ _ e => e₃ ▸ e⟩
  have jb := t.jobs k f
  have job : commitJob s'.desk s'.vault (y a) a = J := t.commit k mk _
  refine ⟨⟨(mem_sdiff.1 (k.marks j _ mk).1).2, fun e => w.2 ((f.commits j a).1 e), ?_, trivial⟩, fun M hM => ⟨k.quiet t
    (.grow k.loc e₄ e₆ e₃ e₅ e₂.ge sub) (e₁ ▸ k.keyed) (fun _ _ e => .inl (e₃ ▸ e)) ⟨fun i b e => ?_, fun b e => ?_⟩ rfl, ?_⟩⟩
  · cases e : B.jobs (.commit a) with
    | none => exact .inl rfl
    | some J' => exact .inr (congrArg _ ((jb.1 _ J' e).1.trans job))
  · rcases e with e | e
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact .inr ⟨ha, mk⟩
    · exact .inl e
  · by_cases z : b = a
    · exact ⟨j, .inl (by rw [z])⟩
    · obtain ⟨i, u⟩ := k.committed.2 b (by rcases hB with rfl | rfl; exacts [e, e.resolve_left z])
      exact ⟨i, .inr u⟩
  · have other {l} (e : l ≠ .commit a) : (B.note M j (.commit a) J).who l = B.who l := by
      show M.who l = _; rw [hM, update_of_ne e]
    refine ⟨fun i b => ?_, fun i l => ?_, fun i v => ?_, fun i n => ?_, fun i => ?_, fun l => ?_, fun l => ⟨?_, jb.2 l⟩⟩
    · show i ∈ M.who _ ↔ (i, b) ∈ insert (j, a) s.desk.committed
      rw [hM, Set.mem_insert_iff, ← f.commits]
      by_cases z : b = a
      · subst z; simp
      · simp [z]
    · rw [other (l := .list l) nofun]; exact e₄ ▸ f.lists i l
    · rw [other (l := .step v) nofun]; exact e₄ ▸ f.steps i v
    · exact ⟨e₄ ▸ (f.last i n).1, e₅ ▸ (f.last i n).2⟩
    · exact e₄ ▸ f.masked i
    · by_cases z : l = .commit a
      · subst z
        refine ⟨?_, fun J' e => ?_⟩
        · show update B.jobs _ _ _ = none ↔ M.who _ = ∅
          rw [hM]; simp
        · obtain rfl : J = J' := by simpa [Board.note] using e
          exact ⟨job.symm, rfl⟩
      · rw [other z, show (B.note M j (.commit a) J).jobs l = B.jobs l from update_of_ne z ..]; exact ⟨(f.jobs l).1, jb.1 l⟩
    · rw [other (l := .list l) nofun]; exact (f.bases l).1

theorem partKeeps : PartKeeps := fun p R C C' Q g key => by
  refine ⟨⟨.of nofun ?_ (fun _ _ e => (e rfl).elim) ⟨nofun, nofun⟩ nofun nofun nofun, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩,
    fun s B M h e => ⟨h.1, e ▸ h.2.commits, e ▸ h.2.lists, e ▸ h.2.steps, h.2.last, h.2.masked, e ▸ h.2.jobs, e ▸ h.2.bases⟩,
    fun s B x named h hx o ho => keeps_call h named hx (goes_stepped h.1.keyed x _ ho), fun s B j a h w o ho ha y hy => ?_, fun s B j n i κ h e => ?_⟩
  · exact ⟨fun _ _ e => (e rfl).elim, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
  · refine keeps_commit h w ?_ ha hy
    have := goes_stepped h.1.keyed _ _ ho
    generalize o.1.1 = r, o.1.2 = B', o.2 = V' at this
    cases this
    exacts [.inl rfl, .inr rfl]
  · obtain ⟨o, ho, e⟩ := Option.bind_eq_some_iff.1 e
    split_ifs at e with hi
    obtain rfl := Option.some.inj e
    obtain ⟨-, a₂, -, -, a₅, -, a₇⟩ := h.1.lists j n o ho
    obtain ⟨v, v₁, v₂, v₃, v₄, v₅⟩ := a₇ i hi
    obtain ⟨-, -, -, b₁, -, -, -, -, -, b₂, -⟩ := h.1.called j _ a₂
    have lt : i < o.view.list.positions.length := (a₅ ▸ hi).trans_le ((done_le _).trans b₂)
    have wh := (h.2.steps j v).2 ⟨v₄, v₂⟩
    refine ⟨v, v₁, by omega, by rw [position_list v₃], fun k => ⟨wh, by rwa [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]⟩, ?_,
      fun o' e => by rw [Option.some.inj (ho.symm.trans e)] at v₃; exact v₃, fun r hr => ?_⟩
    · obtain ⟨J, hJ⟩ := Option.ne_none_iff_exists'.1 (mt (h.2.jobs (.step v)).1.1 (ne_empty_of_mem wh))
      refine ⟨J, hJ, ?_⟩
      rw [((h.2.jobs _).2 J hJ).1, ← position_list v₃]
      exact if_pos (.inr (Listing.mem_items.2 ⟨i, Listing.at_kit (position_at (v₃ ▸ lt))⟩))
    · have := goes_stepped h.1.keyed _ _ hr
      generalize r.1.1 = r₁, r.1.2 = B', r.2 = V' at this
      cases this with
      | refused => exact h
      | reclaim a b c => exact h.fades (.refl _) (.reclaim h.1.loc a (.inl (mem_univ _))) rfl rfl rfl (leave_marks _ _ _ _)

end MoulinTables.Wire.Ends
