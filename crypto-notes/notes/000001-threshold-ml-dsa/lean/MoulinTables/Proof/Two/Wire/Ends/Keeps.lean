import MoulinTables.Proof.Two.Wire.Ends.Sends

/-! # Each move in two rounds keeps the invariant, and its posts are allowed -/
noncomputable section
namespace MoulinTables.Two.Wire.Ends
open Common Common.KeyOnly Finset Function Classical Book
open MoulinCores (Chal)
variable {p : Profile} {R : Rings p} {C C' F : Finset p.Party} {Q : ℕ} {g : Bytes → Out} {key : Key} {s : State R} {B : Board R}

/-- Marks fade, or lists are forgotten. -/
theorem Inv.fades (h : Inv C g key s B) {B' : Book p} {V' : Vault p} (gr : Grown s.vault V') (f : Fades s.desk.book B') (hk : B'.key = s.desk.book.key)
    (h₁ : B'.made = s.desk.book.made) (h₂ : B'.committed = s.desk.book.committed) (hm : ∀ j y, B'.mark j y ≠ none ↔ s.desk.book.mark j y ≠ none) :
    Inv C g key { s with desk := { s.desk with book := B' }, vault := V' } B :=
  h.quiet ⟨fun _ => hk, fun _ _ => rfl, fun _ _ => by rw [gr.1], fun _ _ => by rw [gr.1], gr.2, fun _ _ => rfl, h₁.ge,
    fun j y => (hm j y).2⟩ f (hk ▸ h.1.keyed) (fun j y e => .inl ((hm j y).1 e)) rfl h₂
theorem leave_marks (B : Book p) (j n keep l y) : (B.leave j n keep).mark l y ≠ none ↔ B.mark l y ≠ none := by
  rw [leave_mark]; grind
theorem fades_leave (B : Book p) (j n keep) : Fades B (B.leave j n keep) :=
  ⟨rfl, fun _ _ _ => leave_lists B, fun l y e => by rw [leave_mark]; grind, subset_rfl⟩
theorem Fades.refl (B : Book p) : Fades B B := ⟨rfl, fun _ _ _ e => e, fun _ _ e => e, subset_rfl⟩
theorem one_marks (B : Book p) {j y} (m) (e : B.mark j y ≠ none) (l z) :
    (B.setMarks j (update (B.mark j) y (some m))).mark l z ≠ none ↔ B.mark l z ≠ none := by
  rw [setMarks_mark]; simp only [ite_apply, update_apply]; grind
theorem one_spent (B : Book p) {j y} (m) (e : B.mark j y = some .spent → m = .spent) (l z) (h : B.mark l z = some .spent) :
    (B.setMarks j (update (B.mark j) y (some m))).mark l z = some .spent := by
  rw [setMarks_mark]; simp only [ite_apply, update_apply]; grind
/-- A new item is made. -/
theorem Inv.makes (h : Inv C g key s B) (y : Item) (V' : Vault p) (a : ∀ a, .attempt a ∈ s.desk.book.made → V'.attempts a = s.vault.attempts a)
    (c : ∀ a, .coin a ∈ s.desk.book.made → V'.coins a = s.vault.coins a) (d : V'.shifts = s.vault.shifts) :
    Inv C g key { s with desk := { s.desk with book := { s.desk.book with made := insert y s.desk.book.made } }, vault := V' } B :=
  h.quiet ⟨fun _ => rfl, fun _ _ => rfl, a, c, fun _ _ e => d ▸ e, fun _ _ => rfl, Set.subset_insert .., fun _ _ e => e⟩
    ⟨rfl, fun _ _ _ e => e, fun _ _ e => e, subset_rfl⟩ h.1.keyed (fun _ _ e => .inl e) rfl rfl
/-- The challenges that a message reads. -/
theorem Sends.picks {B' V' j v chals} (h : Sends g key s B' V' j v chals) (k : Kept C g key s) {c}
    (e : c ∈ (ran g key (Desk.picks { s.desk with book := B' } (.step v)) V').support) : c = (chals, V') := by
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (k.marks j _ (h.names _ (.inl rfl))).2.2.2.2
  rwa [ran_eq, law_picks (fair_half key) (h.key'.trans (k.keyed x hx ▸ hx)) h.picked, PMF.mem_support_pure_iff] at e

theorem keeps_call (h : Inv C g key s B) {x : Call p} (named) (hx : s.desk.Admits x) {r B' V'}
    (go : Goes g key (half key) C C' Q s.desk.book s.vault x r B' V') : let n := s.desk.note named B' x r
    match n.2 with
    | none => Inv C g key { s with desk := n.1, vault := V' } B
    | some (j, l) => ∀ c ∈ (ran g key (n.1.picks l) V').support, let J := jobOf key n.1 c.2 s.noise c.1 l
      c.2 = V' ∧ (Fresh C B j J l → B.Allows C (.send j l J)) ∧
        ∀ M, Joins B M j l → Inv C g key { s with desk := n.1, vault := c.2 } (B.note C M j l J) := by
  have close (j n) {V'} (gr : Grown s.vault V') := h.fades gr (fades_leave _ j n fun _ => False) rfl rfl rfl (leave_marks _ _ _ _)
  have held {j y B'} (f : Fades s.desk.book B') (hk : B'.key = s.desk.book.key) (h₁ : B'.made = s.desk.book.made)
      (h₂ : B'.committed = s.desk.book.committed) (hm : ∀ l z, s.desk.book.mark l z ≠ none → B'.mark l z ≠ none)
      (hn : ∀ l z, B'.mark l z ≠ none → s.desk.book.mark l z ≠ none ∨
        l = j ∧ z = y ∧ j ∈ p.preparers \ C ∧ y ∈ s.desk.book.made ∧ s.desk.book.key ≠ none) :
      Inv C g key { s with desk := (s.desk.note named B' (.hold j y) ()).1 } B := by
    refine h.quiet ⟨fun _ => hk, fun k e => ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ e => e, fun _ _ => rfl, h₁.ge, hm⟩ f
      (hk ▸ h.1.keyed) (fun l z e => (hn l z e).imp id ?_) rfl h₂
    · obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 e
      simp [Desk.note, e]
    · rintro ⟨rfl, rfl, a, c, b⟩
      have e : B'.mark l z ≠ none := e
      exact ⟨a, h₁ ▸ c, by simp [Desk.note, e], by simp [Desk.note, e], hk ▸ b⟩
  have listed {j l B'} (t : Lists s.desk.book j l) (u : Sends g key s B' s.vault j { list := l } []) :
      ∀ c ∈ (ran g key (Desk.picks { s.desk with book := B' } (.list l)) s.vault).support,
        let J := jobOf key { s.desk with book := B' } c.2 s.noise c.1 (.list l)
        c.2 = s.vault ∧ (Fresh C B j J (.list l) → B.Allows C (.send j (.list l) J)) ∧
          ∀ M, Joins B M j (.list l) → Inv C g key { s with desk := { s.desk with book := B' }, vault := c.2 } (B.note C M j (.list l) J) := by
    intro c e
    rw [ran_eq] at e
    obtain rfl : c = ([], s.vault) := (PMF.mem_support_pure_iff ..).1 e
    exact ⟨rfl, fun _ => (list_allowed h t u).1, (list_allowed h t u).2⟩
  cases go with
  | refused =>
    cases x with
    | hold j y => exact held (.refl _) rfl rfl rfl (fun _ _ e => e) fun _ _ e => .inl e
    | _ => exact h
  | known => exact h
  | key e =>
    refine h.quiet ⟨fun a => (a e).elim, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ e => e, fun _ _ => rfl, subset_rfl,
      fun _ _ e => e⟩ ⟨rfl, fun _ _ _ e => e, fun _ _ e => e, subset_rfl⟩ (fun k a => ?_) (fun _ _ e => .inl e) rfl rfl
    have a : (if KeyTest key.2 then some key.pub else none) = some k := a
    split_ifs at a; exact (Option.some.inj a).symm
  | attempt _ e => exact h.makes _ _ (fun a u => update_of_ne (by rintro rfl; exact e u) ..) (fun _ _ => rfl) rfl
  | coin _ e => exact h.makes _ _ (fun _ _ => rfl) (fun a u => update_of_ne (by rintro rfl; exact e u) ..) rfl
  | commit | ask | reclaim => exact hx.elim
  | plus _ gr => exact h.fades gr (.refl _) rfl rfl rfl fun _ _ => .rfl
  | hold a b c d =>
    refine held ⟨rfl, fun _ _ _ e => e, one_spent _ _ (by simp [d]), subset_rfl⟩ rfl rfl rfl
      (fun l z e => ?_) fun l z e => ?_ <;> simp only [setMarks_mark, ite_apply, update_apply] at * <;> grind
  | take a b => exact h.fades (.refl _) ⟨rfl, fun _ _ _ e => e, one_spent _ _ (by simp [a]), subset_rfl⟩ rfl rfl rfl (one_marks _ _ (by simp [a]))
  | list t => exact listed t (sends_list h.1 t rfl rfl rfl rfl rfl rfl)
  | complete t => exact listed t (sends_list h.1 t rfl rfl rfl rfl rfl rfl)
  | shut _ _ gr => exact close _ _ gr
  | @step j n toss more o _ chals ho st gr hc pk =>
    obtain ⟨ch, u⟩ := sends_step (B' := answered s.desk.book j n o toss more) h.1 ho st gr hc pk rfl rfl rfl rfl rfl rfl
    have e := u.lists _ _ |>.trans (if_pos ⟨rfl, (h.1.lists _ _ _ ho).1.symm⟩)
    simp only [Desk.note, e, Option.map_some]
    intro c hc
    obtain rfl := u.picks h.1 hc
    exact ⟨rfl, step_allowed h ho st u⟩
  | @ready j n toss more o _ r chals ho st gr hc pk =>
    obtain ⟨ch, u⟩ := sends_step (B' := (answered s.desk.book j n o toss more).note n { r with ready := r.ready ++ chals })
      h.1 ho st gr hc pk rfl rfl rfl rfl rfl rfl
    have e := u.lists _ _ |>.trans (if_pos ⟨rfl, (h.1.lists _ _ _ ho).1.symm⟩)
    simp only [Desk.note, e, Option.map_some]
    intro c hc
    obtain rfl := u.picks h.1 hc
    exact ⟨rfl, step_allowed h ho st u⟩
  | close => exact close _ _ (.refl _)
  | spendIn => exact close _ _ (.refl _)
  | spend a b => exact h.fades (.refl _) ⟨rfl, fun _ _ _ e => e, one_spent _ _ fun _ => rfl, subset_rfl⟩ rfl rfl rfl (one_marks _ _ a)
  | @restart j =>
    have m (l z) : (s.desk.book.setMarks j fun y => (s.desk.book.mark j y).map fun _ => Mark.spent).mark l z =
        if l = j then (s.desk.book.mark j z).map fun _ => .spent else s.desk.book.mark l z := by rw [setMarks_mark]; split_ifs <;> rfl
    refine h.fades (.refl _) ⟨rfl, fun l n o e => ?_, fun l z e => (m l z).trans ?_, subset_rfl⟩ rfl rfl rfl fun l z => ?_
    · by_cases x : l = j <;> simp_all
    · split_ifs with x; exacts [by subst x; simp [e], e]
    · refine (iff_of_eq (congrArg (· ≠ none) (m l z))).trans ?_
      split_ifs with e <;> simp [e]

theorem keeps_commit (h : Inv C g key s B) {j a} (w : s.desk.Waits j a) {B' : Book p}
    (hB : B' = s.desk.book ∨ B' = { s.desk.book with committed := insert a s.desk.book.committed, tries := s.desk.book.tries + 1 })
    (ha : a ∈ B'.committed) {y} (hy : y = s.noise ∨ a ∉ s.desk.book.committed ∧ ∃ z, y = update s.noise a z) :
    let J := commitJob key s.desk s.vault (y a) a
    B.Allows C (.send j (.commit a) J) ∧ ∀ M, Joins B M j (.commit a) →
      Inv C g key { s with desk := { s.desk with book := B', committed := insert (j, a) s.desk.committed }, noise := y } (B.note C M j (.commit a) J) := by
  intro J
  obtain ⟨k, f⟩ := h
  have mk : s.desk.book.mark j (.attempt a) ≠ none := by simp [w.1]
  have sub : s.desk.book.committed ⊆ B'.committed := by rcases hB with rfl | rfl; exacts [subset_rfl, Set.subset_insert ..]
  have same : B'.key = s.desk.book.key ∧ B'.made = s.desk.book.made ∧ B'.mark = s.desk.book.mark ∧ B'.called = s.desk.book.called ∧
    B'.lists = s.desk.book.lists := by rcases hB with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := same
  set s' : State R := { s with desk := { s.desk with book := B', committed := insert (j, a) s.desk.committed }, noise := y }
  have t : Stable s s' := ⟨fun _ => e₁, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ e => e, fun b e => by
    rcases hy with rfl | ⟨n, z, rfl⟩
    exacts [rfl, update_of_ne (by rintro rfl; exact n e) ..], e₂.ge, fun _ _ e => e₃ ▸ e⟩
  have jb := t.jobs k f
  have job : commitJob key s'.desk s'.vault (y a) a = J := t.commit k mk _
  refine ⟨⟨(mem_sdiff.1 (k.marks j _ mk).1).2, fun e => w.2 ((f.commits j a).1 e), ?_, only_bits (T := (· = .attempt a)), ?_, trivial⟩, fun M hM => ⟨k.quiet t
    ⟨e₄, fun _ _ _ e => e₅ ▸ e, fun _ _ e => e₃ ▸ e, sub⟩ (e₁ ▸ k.keyed) (fun _ _ e => .inl (e₃ ▸ e)) ⟨fun i b e => ?_, fun b e => ?_⟩, ?_⟩⟩
  · cases e : B.jobs (.commit a) with
    | none => exact .inl rfl
    | some J' => exact .inr (congrArg _ ((jb.1 _ J' e).1.trans job))
  · rintro b rfl
    cases e : B.fixed b with
    | none => exact .inl rfl
    | some F => exact .inr (congrArg _ ((f.fixed b).1 F e).1)
  · rcases e with e | e
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact .inr ⟨ha, mk⟩
    · exact .inl e
  · by_cases z : b = a
    · exact ⟨j, .inl (by rw [z])⟩
    · obtain ⟨i, u⟩ := k.committed.2 b (by rcases hB with rfl | rfl; exacts [e, e.resolve_left z])
      exact ⟨i, .inr u⟩
  · have other {l} (e : l ≠ .commit a) : (B.note C M j (.commit a) J).who l = B.who l := by
      show M.who l = _; rw [hM, update_of_ne e]
    have fx (b) : (B.note C M j (.commit a) J).fixed b = if b = a then some (J.fixes b) else B.fixed b := by
      simp only [Board.note, Label.Reads]; congr
    refine ⟨f.whole, fun i b => ?_, fun i l => ?_, fun i v => ?_, fun i n => ?_, fun l => ?_, fun l => ⟨?_, jb.2.1 l⟩,
      fun b => ⟨fun F e => ?_, fun i v e z => ?_⟩, jb.2.2.2⟩
    · show i ∈ M.who _ ↔ (i, b) ∈ insert (j, a) s.desk.committed
      rw [hM, Set.mem_insert_iff, ← f.commits]
      by_cases z : b = a
      · subst z; simp
      · simp [z]
    · rw [other (l := .list l) nofun]; exact e₄ ▸ f.lists i l
    · rw [other (l := .step v) nofun]; exact e₄ ▸ f.steps i v
    · exact ⟨e₄ ▸ (f.last i n).1, e₅ ▸ (f.last i n).2⟩
    · by_cases z : l = .commit a
      · subst z
        refine ⟨?_, fun J' e => ?_⟩
        · show update B.jobs _ _ _ = none ↔ M.who _ = ∅
          rw [hM]; simp
        · obtain rfl : J = J' := by simpa [Board.note] using e
          exact ⟨job.symm, rfl⟩
      · rw [other z, show (B.note C M j (.commit a) J).jobs l = B.jobs l from update_of_ne z ..]; exact ⟨(f.jobs l).1, jb.1 l⟩
    · rw [other (l := .list l) nofun]; exact (f.bases l).1
    · rw [fx] at e
      split_ifs at e with z
      · subst z
        exact ⟨by rw [fixedOf, t.commit k mk]; exact (Option.some.inj e).symm, j, t.marks _ _ mk⟩
      · exact jb.2.2.1 b F e
    · rw [fx]
      split_ifs
      exacts [by simp, (f.fixed b).2 i v (e₄ ▸ e) z]

theorem partKeeps : PartKeeps := fun p R C C' Q g key => by
  refine ⟨⟨⟨nofun, fun _ _ e => (e rfl).elim, ⟨nofun, nofun⟩, nofun, nofun, nofun⟩, id, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
      by simp⟩,
    fun s B M h e => ⟨h.1, h.2.whole, e ▸ h.2.commits, e ▸ h.2.lists, e ▸ h.2.steps, h.2.last, e ▸ h.2.jobs, e ▸ h.2.bases, h.2.fixed, h.2.coins⟩,
    fun s B x named h hx o ho => keeps_call h named hx (goes_stepped h.1.keyed x _ ho), fun s B j a h w o ho ha y hy => ?_, fun s B j n i a h e => ?_⟩
  · refine keeps_commit h w ?_ ha hy
    have := goes_stepped h.1.keyed _ _ ho
    generalize o.1.1 = r, o.1.2 = B', o.2 = V' at this
    cases this
    exacts [.inl rfl, .inr rfl]
  · obtain ⟨o, ho, e⟩ := Option.bind_eq_some_iff.1 e
    split_ifs at e with hi
    obtain rfl := Option.some.inj e
    obtain ⟨-, a₂, -, a₄⟩ := h.1.lists j n o ho
    obtain ⟨-, -, b₁, -, -, -, b₂, -⟩ := h.1.called j _ a₂
    have nm := names_at (v := o.view) (i := i) (by omega)
    have fx := (h.2.fixed _).2 j _ a₂ nm
    refine ⟨fun k => ⟨(mem_sdiff.1 (h.1.marks j _ (b₁ _ nm)).1).2, fx⟩, ?_, fun r hr => ?_⟩
    · obtain ⟨F, hF⟩ := Option.ne_none_iff_exists'.1 fx
      rw [hF, Option.elim, ((h.2.fixed _).1 F hF).1]
      exact if_pos rfl
    · have := goes_stepped h.1.keyed _ _ hr
      generalize r.1.1 = r₁, r.1.2 = B', r.2 = V' at this
      cases this with
      | refused => exact h
      | reclaim a b c => exact h.fades (.refl _) (fades_leave ..) rfl rfl rfl (leave_marks _ _ _ _)

end MoulinTables.Two.Wire.Ends
