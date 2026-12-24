import OutsideTables.Proof.Wire.Gates.Reads

/-! # The last boards: the invariant -/
noncomputable section
namespace OutsideTables.Wire.Gates
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Fp)
open MoulinTables.Wire.Locks (keeps_drawn)
variable {p : Profile} {R : Rings p} (C : Finset p.Helper) (Cs : Finset p.Holder) {cap : ℕ}

/-- All honest signers have sent on the list. -/
def Done (B : Board R) (l : Listing p) : Prop := l.signers \ Cs ⊆ B.who (.list l) ∧ ∃ j, j ∈ B.who (.list l)
/-- The table holds a seed for a commitment of a corrupt keeper exactly if the cells hold one. -/
def Logged (M : Notes R) (T : Cells R) : Prop := ∀ n a x c, a ∈ C →
  (M.log (n, a, c) = some x → T (cell (.commit n a x)) = some c) ∧ (T (cell (.commit n a x)) = some c → M.log (n, a, c) ≠ none)
structure Inv (B : Board R) (T : Cells R) : Prop where
  given : ∀ b a, (a, b) ∈ B.handed → ∃ J ∈ B.jobs b, Sealing T b a J.order (B.sealed b a)
  lists : ∀ j l, j ∈ B.who (.list l) → B.Holds C l.signers (.coin l.coin) ∧ (∀ y ∈ l.items, B.Holds C l.signers y) ∧
    (∀ t, p.keeper (.coin l.coin) t ∉ C → ∃ c : p.Helper → Long, T (.inr (.seals l.coin)) = some c ∧ l.sealed t = c (p.keeper (.coin l.coin) t)) ∧
    ∀ l', l'.coin = l.coin → j ∈ B.who (.list l') → l' = l
  steps : ∀ j l, j ∈ B.who l → j ∈ l.listing.signers \ Cs ∧ (l ≠ .list l.listing → B.Holds C l.listing.signers (.attempt l.position.attempt))
  answers : ∀ j l i π v e l' i' π' v' e', j ∈ B.who (.answer l i π v e) → j ∈ B.who (.answer l' i' π' v' e') →
    (l'.at i').attempt = (l.at i).attempt → l' = l ∧ i' = i
  commits : ∀ n a x, B.set (.commit n a x) ≠ none → a ∉ C ∧ ∃ l, l.coin = n ∧ Done Cs B l ∧ ∀ e ∈ B.settled l, ∀ t, p.keeper (.coin n) t = a → e t = x
  settled : ∀ l e, B.settled l = some e → Done Cs B l ∧
    ∀ t, p.keeper (.coin l.coin) t ∈ C → T (cell (.commit l.coin (p.keeper (.coin l.coin) t) (e t))) = some (l.sealed t)
  log : Logged C B.toNotes T
  shows : ∀ n a b x, B.set (.show n a b x) ≠ none → ∃ l i π v e, (l.at i).attempt = n ∧ (l, i, b) ∈ B.released ∧
    l.signers \ Cs ⊆ B.who (.answer l i π v e) ∧ B.Holds C l.signers (.attempt n)
variable {C Cs} {B B' : Board R} {T T' : Cells R}
theorem Inv.first : Inv C Cs ({} : Board R) fun _ => none :=
  ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp [Logged], by simp⟩
theorem holds_mono (jobs : ∀ b J, B.jobs b = some J → B'.jobs b = some J) (handed : B.handed ⊆ B'.handed) {S y} (h : B.Holds C S y) : B'.Holds C S y :=
  let ⟨J, a, b, c, d⟩ := h; ⟨J, jobs _ _ a, b, c, fun x hx => handed (d x hx)⟩
theorem holds_one {S S' y} (h : B.Holds C S y) (h' : B.Holds C S' y) : S = S' := by
  obtain ⟨J, a, -, rfl, -⟩ := h; obtain ⟨J', a', -, rfl, -⟩ := h'
  cases Option.some.inj (a.symm.trans a'); rfl
/-- A post that sends nothing and sets nothing. -/
theorem Inv.frame (i : Inv C Cs B T) (g : Grows T T') (who : B'.who = B.who) (set : B'.set = B.set) (settled : B'.settled = B.settled)
    (released : B'.released = B.released) (jobs : ∀ b J, B.jobs b = some J → B'.jobs b = some J) (handed : B.handed ⊆ B'.handed)
    (given : ∀ b a, (a, b) ∈ B'.handed → ∃ J ∈ B'.jobs b, Sealing T' b a J.order (B'.sealed b a)) (log : Logged C B'.toNotes T') : Inv C Cs B' T' := by
  have m {S y} : B.Holds C S y → B'.Holds C S y := holds_mono jobs handed
  refine ⟨given, fun j l h => ?_, fun j l h => ?_, ?_, ?_, fun l e h => ?_, log, fun n a b x h => ?_⟩
  · rw [who] at h ⊢
    obtain ⟨a, b, c, d⟩ := i.lists j l h
    exact ⟨m a, fun y hy => m (b y hy), fun t ht => (c t ht).imp fun _ k => ⟨g _ _ k.1, k.2⟩, d⟩
  · rw [who] at h; exact (i.steps j l h).imp_right fun k n => m (k n)
  · rw [who]; exact i.answers
  · simp only [Done, who, set, settled]; exact i.commits
  · simp only [Done, who, settled] at h ⊢; exact (i.settled l e h).imp_right fun k t ht => g _ _ (k t ht)
  · rw [set] at h; rw [who, released]
    obtain ⟨l, k, π, v, e, a, b, c, d⟩ := i.shows n a b x h
    exact ⟨l, k, π, v, e, a, b, c, m d⟩
theorem Inv.still (i : Inv C Cs B T) (g : Grows T T') {L} (log : Logged C { B.toNotes with log := L } T') : Inv C Cs { B with log := L } T' :=
  i.frame g rfl rfl rfl rfl (fun _ _ => id) subset_rfl (fun b a h => (i.given b a h).imp fun _ k => ⟨k.1, k.2.mono g⟩) log
theorem Logged.off {M : Notes R} (h : Logged C M T) (e : ∀ z, mark z → T' z = T z) : Logged C M T' := fun n a x c ha => by
  rw [e _ rfl]; exact h n a x c ha
/-- Calls on commitments of one coin keep the table true. -/
theorem Logged.notes {M : Notes R} (h : Logged C M T) (g : Grows T T') {ι : Type} {n a x c} {L : List ι} (all : ∀ t, t ∈ L)
    (val : ∀ t, a t ∈ C → T' (cell (.commit n (a t) (x t))) = some (c t))
    (same : ∀ y, (∀ t, y ≠ cell (.commit n (a t) (x t))) → T' y = T y) : Logged C { M with log := M.log.notes n a x c L } T' := fun n' a' x' c' ha => by
  obtain ⟨s₁, s₂⟩ := notes_spec M.log n a x c L (n', a', c')
  refine ⟨fun k => (s₁ _ k).elim (fun k => g _ _ ((h _ _ _ _ ha).1 k)) fun ⟨t, k, e⟩ => ?_, fun k => s₂ ?_⟩
  · cases k; cases e; exact val t ha
  · by_cases q : ∃ t, cell (R := R) (.commit n' a' x') = cell (.commit n (a t) (x t))
    · obtain ⟨t, q⟩ := q
      cases q
      exact .inr ⟨t, all t, by rw [Option.some.inj (k.symm.trans (val t ha))]⟩
    · exact .inl ((h _ _ _ _ ha).2 (by rw [← same _ fun t c => q ⟨t, c⟩]; exact k))
theorem found_some {M : Notes R} {l : Listing p} {f} (h : M.found C l = some f) (t) (ht : p.keeper (.coin l.coin) t ∈ C) :
    M.log (l.coin, p.keeper (.coin l.coin) t, l.sealed t) = some (f t) := by
  simp only [Notes.found] at h
  split_ifs at h with all
  obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 (all t ht)
  cases h
  simp only [e, Option.getD_some]
theorem found_none {M : Notes R} {l : Listing p} (h : M.found C l = none) :
    ∃ t, p.keeper (.coin l.coin) t ∈ C ∧ M.log (l.coin, p.keeper (.coin l.coin) t, l.sealed t) = none := by
  simp only [Notes.found] at h
  split_ifs at h with all
  push Not at all
  obtain ⟨t, ht, e⟩ := all
  exact ⟨t, ht, by simpa using e⟩
variable {j : p.Holder} {l : Label R} {e : Seeds p}
theorem Sent.mem (s : Sent C Cs B B' j l e) {j' l'} : j' ∈ B'.who l' ↔ j' ∈ B.who l' ∨ l' = l ∧ j' = j := by
  rw [s.who]
  by_cases c : l' = l
  · subst c; simp [or_comm]
  · simp [c]
theorem Sent.done (s : Sent C Cs B B' j l e) {l'} (h : Done Cs B l') : Done Cs B' l' :=
  ⟨fun _ k => s.mem.2 (.inl (h.1 k)), h.2.imp fun _ k => s.mem.2 (.inl k)⟩
theorem Sent.all (s : Sent C Cs B B' j l e) (last : (l.listing.signers \ Cs).erase j ⊆ B.who l) : l.listing.signers \ Cs ⊆ B'.who l := fun x hx => by
  by_cases c : x = j
  exacts [s.mem.2 (.inr ⟨rfl, c⟩), s.mem.2 (.inl (last (mem_erase.2 ⟨c, hx⟩)))]
/-- No message comes on a complete list, so its seeds stay. -/
theorem Sent.stays (s : Sent C Cs B B' j l e) (ok : B.Allows C Cs cap (.send j l)) {l'} (h : Done Cs B l') : B'.settled l' = B.settled l' := by
  rw [s.settled]
  split_ifs with c
  · refine update_of_ne (fun k => ?_) _ _
    subst k
    have := ok.2; rw [c.1] at this
    exact this.2.2.2.2 _ rfl (h.1 ok.1)
  · rfl
theorem name_eq (n : Name) : nameOf n.unpair.1 n.unpair.2 = n := Nat.pair_unpair n
theorem Inv.coin (i : Inv C Cs B T) {S n} (h : B.Holds C S (.coin n)) {t} (ht : p.keeper (.coin n) t ∉ C) : ∃ c : p.Helper → Long,
    T (.inr (.seals n)) = some c ∧ (B.sealed n.unpair.1 (p.keeper (.coin n) t)).2 n.unpair.2 t = c (p.keeper (.coin n) t) := by
  obtain ⟨J, hJ, has, -, all⟩ := h
  obtain ⟨J', hJ', k⟩ := i.given _ _ (all _ ht)
  cases Option.some.inj (hJ.symm.trans hJ')
  have := k.2 n.unpair.2 t has.2
  rw [show nameOf (batch (.coin n)) n.unpair.2 = n from name_eq n] at this
  exact this rfl
theorem Inv.gift (i : Inv C Cs B T) {S n} (h : B.Holds C S (.attempt n)) {t} (ht : p.keeper (.attempt n) t ∉ C) :
    ∃ y : p.Helper → Vec 5 Fq × Wrap R × (Bool → Word), T (.inr (.gifts n)) = some y ∧
      (B.sealed n.unpair.1 (p.keeper (.attempt n) t)).1 n.unpair.2 t = (y (p.keeper (.attempt n) t)).2.2 := by
  obtain ⟨J, hJ, has, -, all⟩ := h
  obtain ⟨J', hJ', k⟩ := i.given _ _ (all _ ht)
  cases Option.some.inj (hJ.symm.trans hJ')
  have := k.1 n.unpair.2 t has.2
  rw [show nameOf (batch (.attempt n)) n.unpair.2 = n from name_eq n] at this
  exact this rfl
theorem Inv.sent (ok' : p.Ok) (i : Inv C Cs B T) (g : Grows T T') (off : ∀ z, mark z → T' z = T z) (s : Sent C Cs B B' j l e)
    (ok : B.Allows C Cs cap (.send j l)) : Inv C Cs B' T' := by
  have m {S y} : B.Holds C S y → B'.Holds C S y := holds_mono (by rw [s.jobs]; exact fun _ _ => id) (by rw [s.handed])
  have held : l ≠ .list l.listing → B.Holds C l.listing.signers (.attempt l.position.attempt) := by
    obtain ⟨-, k⟩ := ok
    cases l with
    | list => exact fun n => (n rfl).elim
    | mask l n π =>
      refine fun _ => (i.lists j l k.1).2.1 _ (List.mem_flatMap.2 ⟨_, ?_, List.mem_cons_self⟩)
      simp only [Label.position, Listing.at, List.getD_eq_getElem _ _ k.2.1]; exact List.getElem_mem _
    | «open» => exact fun _ => (i.steps j _ k.1).2 nofun
    | answer => exact fun _ => (i.steps j _ k.1).2 nofun
    | respond => exact fun _ => let ⟨_, k⟩ := k; (i.steps j _ k).2 nofun
  refine ⟨fun b a h => ?_, fun j' l' h => ?_, fun j' l' h => ?_, fun j' l₁ i₁ π₁ v₁ e₁ l₂ i₂ π₂ v₂ e₂ h₁ h₂ c => ?_, fun n a x h => ?_,
    fun l' e' h => ?_, fun n a x c ha => ?_, fun n a b x h => ?_⟩
  · rw [s.handed] at h
    simp only [s.jobs, Board.sealed, s.given]
    exact (i.given b a h).imp fun _ k => ⟨k.1, k.2.mono g⟩
  · rcases s.mem.1 h with h | ⟨rfl, rfl⟩
    · obtain ⟨a, b, c, d⟩ := i.lists j' l' h
      refine ⟨m a, fun y hy => m (b y hy), fun t ht => (c t ht).imp fun _ k => ⟨g _ _ k.1, k.2⟩, fun l₂ k h₂ => ?_⟩
      rcases s.mem.1 h₂ with h₂ | ⟨rfl, rfl⟩
      exacts [d l₂ k h₂, (ok.2.2.2.2.2 l' k.symm h).elim]
    · obtain ⟨-, a, b, c, d⟩ := ok.2
      refine ⟨m a, fun y hy => m (b y hy), fun t ht => ?_, fun l₂ k h₂ => ?_⟩
      · obtain ⟨y, y₁, y₂⟩ := i.coin a ht
        exact ⟨y, g _ _ y₁, (c t ht).trans y₂⟩
      · rcases s.mem.1 h₂ with h₂ | ⟨h₂, -⟩
        exacts [(d l₂ k h₂).elim, by cases h₂; rfl]
  · rcases s.mem.1 h with h | ⟨rfl, rfl⟩
    exacts [(i.steps j' l' h).imp_right fun k n => m (k n), ⟨ok.1, fun n => m (held n)⟩]
  · rcases s.mem.1 h₁ with h₁ | ⟨k₁, rfl⟩ <;> rcases s.mem.1 h₂ with h₂ | ⟨k₂, k₃⟩
    · exact i.answers _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ c
    · subst k₂ k₃; exact (ok.2.2 _ _ _ _ _ (.inl c.symm) h₁).elim
    · subst k₁; exact (ok.2.2 _ _ _ _ _ (.inl c) h₂).elim
    · cases k₁.trans k₂.symm; exact ⟨rfl, rfl⟩
  · rcases s.set _ h with h | ⟨last, new⟩
    · obtain ⟨a, l', b, c, d⟩ := i.commits n a x h
      exact ⟨a, l', b, s.done c, by rwa [s.stays ok c]⟩
    cases l with
    | list l =>
      obtain ⟨rfl, ha, t, rfl, rfl⟩ := new
      refine ⟨ha, l, rfl, ⟨s.all last, j, s.mem.2 (.inr ⟨rfl, rfl⟩)⟩, fun e' he t' ht => ?_⟩
      rw [ok'.keepers.1 _ ht]
      rw [s.settled] at he
      split_ifs at he
      · simp only [Label.listing, update_self, Option.mem_def, Option.some.injEq] at he; rw [he]
      · exact (ok.2.2.2.2.2 l rfl ((i.settled l e' he).1.1 ok.1)).elim
    | _ => exact new.elim
  · rw [s.settled] at h
    have old (h : B.settled l' = some e') := (i.settled l' e' h).imp s.done fun k t ht => g _ _ (k t ht)
    split_ifs at h with c
    · by_cases k : l' = l.listing
      · subst k
        rw [update_self] at h; cases h
        obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 c.2.2
        obtain ⟨u, hu⟩ := s.mix
        refine ⟨⟨c.1 ▸ s.all c.2.1, j, s.mem.2 (.inr ⟨c.1.symm, rfl⟩)⟩, fun t ht => g _ _ ((i.log _ _ _ _ ht).1 ?_)⟩
        rw [hu, hf, Listing.mix, if_pos ht]
        exact found_some hf t ht
      · exact old (by rwa [update_of_ne k] at h)
    · exact old h
  · rw [s.log, off _ rfl]; exact i.log n a x c ha
  · rcases s.set _ h with h | ⟨last, new⟩
    · obtain ⟨l', k, π, v, e, a, b, c, d⟩ := i.shows n a b x h
      exact ⟨l', k, π, v, e, a, s.released b, fun _ k => s.mem.2 (.inl (c k)), m d⟩
    cases l with
    | answer l k π v y => exact ⟨l, k, π, v, y, new.1.symm, new.2, s.all last, new.1 ▸ m (held nofun)⟩
    | _ => exact new.elim

end OutsideTables.Wire.Gates
