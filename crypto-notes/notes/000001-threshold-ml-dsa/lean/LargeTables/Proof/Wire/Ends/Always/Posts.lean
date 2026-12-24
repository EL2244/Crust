import LargeTables.Proof.Wire.Ends.Always.Quiet

/-! # The messages are allowed, and keep the invariant -/
noncomputable section
namespace LargeTables.Wire.Ends.Always
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Position)
open MoulinCores (Chal)
open LargeTables.Signer.Using (baseOf tossed listed Lists listed_mark listed_called send_called send_lists)
variable {p : Profile} {R : Rings p} {g : Bytes → Out} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {s : State R} {B : Rec R} (h : Inv g C C' key s B)
include h

theorem commit_ok {j a y} (w : s.desk.Waits Q j a) (hy : ∀ b ∈ s.desk.book.committed, y b = s.noise b) :
    B.Allows C (.send j (.commit a) (s.commitJob (y a) a) []) ∧
      Inv g C C' key { s with desk := s.desk.commits j a, noise := y } (B.sent C j (.commit a) (s.commitJob (y a) a) []) := by
  obtain ⟨k, F⟩ := h
  have mk : s.desk.book.mark j (.attempt a) ≠ none := by rw [w.1]; nofun
  obtain ⟨B₁, e₁, e₂⟩ : ∃ B₁ : Book p, (s.desk.commits j a).book = B₁ ∧ ∃ T, B₁ = { s.desk.book with committed := insert a s.desk.book.committed, tries := T } := by
    refine ⟨_, rfl, ?_⟩
    simp only [Desk.commits]
    split_ifs with z
    · exact ⟨s.desk.book.tries, by rw [Set.insert_eq_of_mem z]⟩
    · exact ⟨_, rfl⟩
  obtain ⟨T, rfl⟩ := e₂
  have e : s.desk.commits j a = { s.desk with
      book := { s.desk.book with committed := insert a s.desk.book.committed, tries := T }, committed := insert (j, a) s.desk.committed } := by rw [← e₁]; rfl
  rw [e]
  have f : Frame s { s with desk := { s.desk with
      book := { s.desk.book with committed := insert a s.desk.book.committed, tries := T }, committed := insert (j, a) s.desk.committed }, noise := y } :=
    .book (fun _ => rfl) rfl rfl rfl hy (.refl _)
  refine ⟨⟨(k.loc.honest j _ mk).1, fun z => w.2.1 ((F.commits j a).1 z), ?_, trivial⟩,
    ⟨k.loc.grow rfl rfl rfl (fun _ e => e) (Set.subset_insert ..), k.keyed, k.marks, k.shared, k.named, k.unmade, ⟨fun l b z => ?_, fun b z => ?_⟩, k.picks⟩,
    fun l b => ?_, fun l b => ?_, fun l b => ?_, fun l b => ?_, F.last, fun l => ⟨jobs_none F rfl rfl l, fun z hz => ?_⟩,
    fun l => ⟨?_, F.bases_frame k f l⟩, fun l v z => F.cleared l v ?_⟩
  · cases z : B.jobs (.commit a) with
    | none => exact .inl rfl
    | some u =>
      obtain ⟨l, -, hl⟩ := F.sent (l := .commit a) fun x => by rw [(F.jobs _).1.2 x] at z; cases z
      rw [hy a (k.committed.1 l a hl).1]
      exact .inr (congrArg some ((F.jobs _).2 u z))
  · rcases z with z | z
    · cases z; exact ⟨Set.mem_insert .., mk⟩
    · exact (k.committed.1 l b z).imp (Set.mem_insert_of_mem _) id
  · rcases z with rfl | z
    · exact ⟨j, Set.mem_insert ..⟩
    · exact (k.committed.2 b z).imp fun _ => Set.mem_insert_of_mem _
  · rw [mem_who (B := B) rfl, F.commits]; simp [and_comm]
  · rw [mem_who (B := B) rfl, F.lists]; simp
  · rw [mem_who (B := B) rfl, F.numbers]; simp
  · rw [mem_who (B := B) rfl, F.releases]; simp
  · change update B.jobs _ _ l = _ at hz
    by_cases x : l = .commit a
    · subst x; rw [update_self] at hz; cases hz; rfl
    · rw [update_of_ne x] at hz; exact F.jobs_frame k f l z hz
  · show _ ↔ update B.who _ _ _ = _
    rw [update_of_ne (by simp)]; exact (F.bases l).1
  · simpa using (mem_who (B := B) rfl).1 z

theorem list_ok {j l} (t : Lists s.desk.book j l) (ρ S) : B.Allows C (.send j (.list l) (s.listJob key l) []) ∧
    Inv g C C' key (s.onDesk { s.desk with book := { listed s.desk.book j l with records := ρ, signed := S } }) (B.sent C j (.list l) (s.listJob key l) []) := by
  obtain ⟨k, F⟩ := h
  have lab : Under (.list l) (baseOf l) := .inl ⟨rfl, rfl⟩
  have lists (i n o) (e : (listed s.desk.book j l).lists i n = some o) :
      if i = j ∧ n = (baseOf l).list.coin then o.view = baseOf l else s.desk.book.lists i n = some o := by
    rw [listed, send_lists] at e
    split_ifs at e ⊢
    · cases e; rfl
    · exact e
  refine ⟨⟨k.loc.lists_honest t, fun z => k.loc.fresh t ((F.lists j l).1 z) rfl, job_same F lab ⟨fun _ => rfl, nofun⟩, t.signs, t.valid.1, t.valid.2.1,
    t.valid.2.2.1, t.valid.2.2.2, ?_, ?_⟩,
    k.book ((k.loc.list t).grow rfl rfl rfl (fun _ e => e) fun _ e => e) rfl rfl rfl (fun i y => ?_) rfl rfl ⟨fun i v e τ a => ?_, fun i n o τ e a => ?_⟩,
    follows_send F k (.book (fun _ => rfl) rfl rfl rfl (fun _ _ => rfl) (.refl _)) (y := (s.listJob key l, [])) rfl (listed_called j l) lists lab rfl rfl rfl
      (if_pos rfl).symm rfl ⟨rfl, fun _ => rfl, nofun⟩ nofun⟩
  · cases e : B.last j l.coin with
    | none => rfl
    | some v => exact (k.loc.fresh t ((F.last j _).1 v e).1 ((F.last j _).1 v e).2).elim
  · cases e : B.bases l with
    | none => exact .inl rfl
    | some J => exact .inr (congrArg some ((F.bases l).2 J e))
  · show (listed s.desk.book j l).mark i y ≠ none ↔ _
    have := t.items y; rw [listed_mark]; grind
  · rcases (listed_called ..).1 e with ⟨-, rfl⟩ | e
    · cases a
    · exact k.picks.1 i v e τ a
  · have := lists i n o e
    split_ifs at this
    · rw [this] at a; cases a
    · exact k.picks.2 i n o τ this a

/-- A later message, after which the list may be forgotten. -/
theorem later_ok {j n o o' t T ρ l} {B₁ : Book p} {B' : Rec R} (ho : s.desk.book.lists j n = some o) (a : Later s.desk.book j o o' t) (gr : Grown s.desk.shifts T)
    (pk : Picked g key T o.view.list t o'.chals) (c : B₁ = { s.desk.book.send j n o' with records := ρ } ∨
      B₁ = ({ s.desk.book.send j n o' with records := ρ } : Book p).leave j n fun _ => False)
    (lab : Under l o'.view) (who : B'.who = update B.who l (insert j (B.who l))) (jobs : B'.jobs = update B.jobs l (some (s.listJob key o.view.list, o'.chals)))
    (last : B'.last = update B.last j (update (B.last j) o'.view.list.coin (some o'.view))) (bases : B'.bases = B.bases) (cl : B'.cleared = B.cleared)
    (clr : j ∈ keepers o'.view.list.signers → o'.view.counts.length = 1 → (j, o'.view) ∈ B.cleared) :
    Inv g C C' key (s.onDesk { s.desk with book := B₁, shifts := T }) B' := by
  obtain ⟨k, F⟩ := h
  have oi := (k.loc.opened j n o ho).2.1
  have lists (i m u) (e : (s.desk.book.send j n o').lists i m = some u) :
      if i = j ∧ m = o'.view.list.coin then u = o' else s.desk.book.lists i m = some u := by
    rw [send_lists] at e; rw [a.list, oi]
    split_ifs at e ⊢
    · cases e; rfl
    · exact e
  have one : Inv g C C' key (s.onDesk { s.desk with book := { s.desk.book.send j n o' with records := ρ }, shifts := T }) B' := by
    refine ⟨k.book ((k.loc.later ho a).grow rfl rfl rfl (fun _ e => e) fun _ e => e) rfl rfl rfl (fun _ _ => Iff.rfl) rfl rfl
      ⟨fun i v e τ z => ?_, fun i m u τ e z => ?_⟩,
      follows_send F k (.book (fun _ => rfl) rfl rfl rfl (fun _ _ => rfl) gr) rfl (send_called j n o') (fun i m u e => ?_) lab who jobs last
        (by rw [bases, if_neg (by simp [a.toss])]) cl ⟨by rw [a.list]; rfl, fun z => (by rw [a.toss] at z; cases z), fun τ z => ?_⟩ clr⟩
    · rcases (send_called j n o' i v).1 e with ⟨-, rfl⟩ | e
      · obtain rfl : t = τ := Option.some.inj (a.toss.symm.trans z)
        exact ⟨_, a.list ▸ pk⟩
      · exact (k.picks.1 i v e τ z).imp fun _ b => b.grown gr
    · have := lists i m u e
      split_ifs at this
      · subst this
        obtain rfl : t = τ := Option.some.inj (a.toss.symm.trans z)
        exact a.list ▸ pk
      · exact (k.picks.2 i m u τ this z).grown gr
    · have := lists i m u e
      split_ifs at this ⊢
      exacts [by rw [this], this]
    · obtain rfl : t = τ := Option.some.inj (a.toss.symm.trans z)
      exact a.list ▸ pk
  rcases c with rfl | rfl
  · exact one
  · exact inv_calm' one (.leave (.close one.1.loc j n))
/-- The base of an open list. -/
theorem base_eq {j v} (e : v ∈ s.desk.book.called j) : B.bases v.list = some (s.listJob key v.list) := by
  have w := (h.2.lists j _).2 (h.1.loc.called j v e).2.2.2.1
  obtain ⟨J, hJ⟩ := Option.ne_none_iff_exists'.1 (mt (h.2.bases v.list).1.1 (ne_empty_of_mem w))
  rw [hJ, (h.2.bases _).2 J hJ]

end LargeTables.Wire.Ends.Always
