import RobustTables.Proof.Sound.KeepsCalls

/-! # Progress: the facts on states under changes of the desk and of the record of batches -/
noncomputable section
namespace RobustTables.Sound.Keep
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal)
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {F F' : X.Front} {W W' : X.Held} {V V' : Vault p} {s t u : X.State}

theorem later_refl (s : X.State) : Later s s :=
  ⟨fun _ h => h, subset_rfl, fun _ _ h => h, fun _ _ => rfl, fun _ _ h => h, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => h,
    fun _ => subset_rfl, fun _ _ o h => ⟨o, h, rfl, List.prefix_rfl⟩⟩
theorem later_trans (h : Later s t) (h' : Later t u) : Later s u where
  key k e := h'.key k (h.key k e)
  made := h.made.trans h'.made
  names y m e := h'.names y m (h.names y m e)
  points a e := by
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 e
    rw [h'.points a (by simp [h.names _ m hm]), h.points a e]
  desk y m e := h'.desk y m (h.desk y m e)
  nonces a e := (h'.nonces a (h.made e)).trans (h.nonces a e)
  kits a e := (h'.kits a (h.made e)).trans (h.kits a e)
  coins a e := (h'.coins a (h.made e)).trans (h.coins a e)
  shifts x y e := h'.shifts x y (h.shifts x y e)
  called j := (h.called j).trans (h'.called j)
  seen j n o e := by
    obtain ⟨o', e', a, b⟩ := h.seen j n o e
    obtain ⟨o'', e'', a', b'⟩ := h'.seen j n o' e'
    exact ⟨o'', e'', a'.trans a, b.trans b'⟩
theorem ne_none_of {β γ : Type} {f f' : β → Option γ} (h : ∀ y m, f y = some m → f' y = some m) {y} (e : f y ≠ none) : f' y ≠ none := by
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 e
  simp [h y m hm]
theorem laid_mono {D D' : Desk X.R} (h : ∀ y m, D.named y = some m → D'.named y = some m) {l : Listing p} (e : Laid D l) : Laid D' l :=
  ⟨ne_none_of h e.1, fun y hy => ne_none_of h (e.2 y hy)⟩

/-- A change of the desk and the vault. -/
theorem desk_change (i : Sane C key (F, W, V)) (b : Base key W.desk.book V W'.desk.book V')
    (grows : ∀ y m, W.desk.named y = some m → W'.desk.named y = some m) (named : ∀ y m, W'.desk.named y = some m → F.names y = some m)
    (marked : ∀ j y, W'.desk.book.mark j y ≠ none → W.desk.book.mark j y ≠ none ∨ j ∉ C ∧ W'.desk.named none ≠ none ∧ W'.desk.named (some y) ≠ none)
    (spent : ∀ j n, W.desk.book.mark j (.coin n) = some .spent → W'.desk.book.mark j (.coin n) = some .spent)
    (more : ∀ j, W.desk.book.called j ⊆ W'.desk.book.called j)
    (called : ∀ j, ∀ v ∈ W'.desk.book.called j, v ∈ W.desk.book.called j ∨ Laid W'.desk v.list ∧ Within v)
    (lists : ∀ j n o, W'.desk.book.lists j n = some o → W'.seen j n = some o)
    (seen : ∀ j n, W'.seen j n = W.seen j n ∨ ∃ o, W'.seen j n = some o ∧ (o.view.list.coin = n ∧ o.view ∈ W'.desk.book.called j ∧ o.sent = done o.view ∧
      o.chals.length = (o.view.steps.map (·.2)).sum ∧ W'.desk.book.mark j (.coin n) = some .spent) ∧
      ∀ o', W.seen j n = some o' → o.view.list = o'.view.list ∧ o'.chals <+: o.chals) :
    Sane C key (F, W', V') ∧ Later (F, W, V) (F, W', V') := by
  refine ⟨⟨b.keyed i.key, fun y h => b.made (i.named y h), named, i.stage, fun j y h => ?_, fun j v h => ?_, lists, fun j n o h => ?_⟩,
    b.stays, b.made, fun _ _ h => h, fun _ _ => rfl, grows, b.nonces, b.kits, b.coins, b.shifts, more, fun j n o h => ?_⟩
  · rcases marked j y h with h | h
    · have := i.marked j y h
      exact ⟨this.1, ne_none_of grows this.2.1, ne_none_of grows this.2.2⟩
    · exact h
  · rcases called j v h with h | h
    · exact ⟨laid_mono grows (i.called j v h).1, (i.called j v h).2⟩
    · exact h
  · rcases seen j n with e | ⟨o', e, f, -⟩
    · obtain ⟨a, b, c, d, f⟩ := i.seen j n o (e.symm.trans h)
      exact ⟨a, more j b, c, d, spent j n f⟩
    · cases e.symm.trans h; exact f
  · rcases seen j n with e | ⟨o', e, -, f⟩
    exacts [⟨o, e.trans h, rfl, List.prefix_rfl⟩, ⟨o', e, f o h⟩]
theorem small (i : Sane C key (F, W, V)) (b : Base key W.desk.book V W'.desk.book V') (h : Shrinks W.desk.book W'.desk.book)
    (named : W'.desk.named = W.desk.named) (seen : W'.seen = W.seen) : Sane C key (F, W', V') ∧ Later (F, W, V) (F, W', V') :=
  desk_change i b (fun _ _ e => named ▸ e) (fun y m e => i.desk y m (named ▸ e)) (fun j y e => .inl (h.mark j y e)) h.spent (fun j => by rw [h.called])
    (fun j v e => .inl (h.called ▸ e)) (fun j n o e => seen ▸ i.lists j n o (h.lists j n o e)) fun j n => .inl (by rw [seen])
/-- The desk and the record of lists stay. -/
theorem still (i : Sane C key (F, W, V)) (e : W'.toCore = W.toCore) : Sane C key (F, W', V) ∧ Later (F, W, V) (F, W', V) :=
  small i (by rw [e]; exact .of_ext rfl rfl (.refl _)) (by rw [e]; exact .refl _) (by rw [e]) (by rw [e])
theorem sends (i : Sane C key (F, W, V)) (b : Base key W.desk.book V W'.desk.book V') {j n o} (h : Sends W.desk.book W'.desk.book j n o)
    (named : W'.desk.named = W.desk.named) (seen : W'.seen = fun l c => if (j, n) = (l, c) then W'.desk.book.lists l c else W.seen l c)
    (hj : j ∉ C) (laid : Laid W.desk o.view.list) (within : Within o.view) (coin : o.view.list.coin = n) (sent : o.sent = done o.view)
    (len : o.chals.length = (o.view.steps.map (·.2)).sum) (spent : W'.desk.book.mark j (.coin n) = some .spent)
    (old : ∀ o', W.seen j n = some o' → o.view.list = o'.view.list ∧ o'.chals <+: o.chals) : Sane C key (F, W', V') ∧ Later (F, W, V) (F, W', V') := by
  have laid' : Laid W'.desk o.view.list := laid_mono (fun _ _ e => named ▸ e) laid
  refine desk_change i b (fun _ _ e => named ▸ e) (fun y m e => i.desk y m (named ▸ e)) (fun l y e => ?_) h.spent (fun l => ?_) (fun l v e => ?_)
    (fun l c o' e => ?_) fun l c => ?_
  · rcases h.mark l y e with e | ⟨rfl, e⟩
    exacts [.inl e, .inr ⟨hj, laid'.1, laid'.2 y (List.mem_cons_of_mem _ e)⟩]
  · rw [h.called]
    by_cases e : l = j
    · subst e; rw [update_self]; exact Set.subset_insert _ _
    · rw [update_of_ne e]
  · rw [h.called] at e
    by_cases e' : l = j
    · subst e'; rw [update_self] at e
      rcases e with rfl | e
      exacts [.inr ⟨laid', within⟩, .inl e]
    · rw [update_of_ne e'] at e; exact .inl e
  · rw [seen]; dsimp only
    split
    · exact e
    · rename_i ne
      refine i.lists l c o' ?_
      rw [h.lists] at e
      by_cases e' : l = j
      · subst e'; rwa [update_self, update_of_ne (by rintro rfl; exact ne rfl)] at e
      · rwa [update_of_ne e'] at e
  · by_cases e : (j, n) = (l, c)
    · cases e
      refine .inr ⟨o, by simp [seen, h.lists], ⟨coin, by simp [h.called], sent, len, spent⟩, old⟩
    · exact .inl (by rw [seen]; exact if_neg e)

/-- A call of the signers, where a pass on an item comes with the points that were named ahead. -/
theorem call_keeps (i : Sane C key (F, W, V)) {x : Call p} {named} {a B} (h : Path (Vaults key g) (Book.step C C' Q x W.desk.book) V (a, B) V')
    (hx : ∀ j y, x = .hold j y → named = F.at' ∧ F.names none ≠ none ∧ F.names (some y) ≠ none) (e : W'.toCore = (W.toCore.note named B x a).1) :
    Sane C key (F, W', V') ∧ Later (F, W, V) (F, W', V') := by
  obtain ⟨b, f⟩ := step_effect h
  have plain (e₁ : (W.desk.note named B x a) = ({ W.desk with book := B }, none)) (f : Shrinks W.desk.book B) :
      Sane C key (F, W', V') ∧ Later (F, W, V) (F, W', V') := by
    have e₂ : W'.toCore = ⟨{ W.desk with book := B }, W.seen⟩ := by rw [e]; simp [Core.note, e₁]
    exact small i (by rw [e₂]; exact b) (by rw [e₂]; exact f) (by rw [e₂]) (by rw [e₂])
  cases x with
  | hold j y =>
    obtain ⟨rfl, k₁, k₂⟩ := hx j y rfl
    obtain ⟨f₁, f₂, f₃, f₄⟩ := f
    have e₁ : W'.desk.book = B := by rw [e]; rfl
    have e₂ : W'.desk.named = fun k => if B.mark j y ≠ none ∧ (k = none ∨ k = some y) then some ((W.desk.named k).getD (F.at' k)) else W.desk.named k := by
      rw [e]; rfl
    have e₃ : W'.seen = W.seen := by rw [e]; funext l c; simp [Core.note, Desk.note]
    refine desk_change i (e₁ ▸ b) (fun z m hz => ?_) (fun z m hz => ?_) (fun l z hz => ?_) (e₁ ▸ f₄) (fun l => by rw [e₁, f₂])
      (fun l v hv => .inl (by rwa [e₁, f₂] at hv)) (fun l n o ho => e₃ ▸ i.lists l n o (by rwa [e₁, f₁] at ho)) fun l n => .inl (by rw [e₃])
    · rw [e₂]; dsimp only; split <;> simp [hz]
    · rw [e₂] at hz; dsimp only at hz
      split at hz
      · rename_i c
        cases hw : W.desk.named z with
        | some w => rw [hw] at hz; exact hz ▸ i.desk z w hw
        | none =>
          rw [hw] at hz
          have : F.names z ≠ none := by rcases c.2 with rfl | rfl <;> assumption
          obtain ⟨w, hw'⟩ := Option.ne_none_iff_exists'.1 this
          rw [← hz, hw']; simp [Front.at', hw']
      · exact i.desk z m hz
    · rw [e₁] at hz
      rcases f₃ l z hz with h' | ⟨rfl, rfl, h'⟩
      · exact .inl h'
      · exact .inr ⟨h', by simp [e₂, hz], by simp [e₂, hz]⟩
  | list j l =>
    cases a with
    | none => exact plain rfl f
    | some a =>
      obtain ⟨free, len, f, spent⟩ := f
      have e₁ : W'.desk.book = B := by rw [e]; rfl
      have m (y hy) := i.marked j y (by rw [free y hy]; simp)
      have m₀ := m _ List.mem_cons_self
      have f' := f; rw [← e₁] at f'
      refine sends i (e₁ ▸ b) f' (by rw [e]; rfl) (by rw [e₁, e]; funext l c; simp [Core.note, Desk.note, listOf]) m₀.1
        ⟨m₀.2.1, fun y hy => (m y hy).2.2⟩ ⟨Nat.zero_le _, len⟩ rfl rfl rfl (e₁ ▸ spent) fun o' ho => ?_
      have := (i.seen j _ o' ho).2.2.2.2
      rw [free _ List.mem_cons_self] at this; cases this
  | step j n toss reply more =>
    cases a with
    | none => exact plain rfl f
    | some a =>
      obtain ⟨o, ts, chals, ho, len, le, f⟩ := f
      have e₁ : W'.desk.book = B := by rw [e]; rfl
      have so := i.lists j n o ho
      obtain ⟨coin, cl, -, cnt, spent⟩ := i.seen j n o so
      have f' := f; rw [← e₁] at f'
      refine sends i (e₁ ▸ b) f' (by rw [e]; rfl) (by rw [e₁, e]; funext l c; simp [Core.note, Desk.note, listOf, f.lists])
        (i.marked j _ (by rw [spent]; simp)).1 (i.called j _ cl).1 ⟨?_, (i.called j _ cl).2.2⟩ coin ?_ ?_ (e₁ ▸ f.spent j n spent) fun o' ho' => ?_
      · simpa [← cnt] using le
      · simp [done, cnt]
      · simp [cnt, len]
      · cases so.symm.trans ho'; exact ⟨rfl, List.prefix_append _ _⟩
  | _ => exact plain rfl f

/-- A change of the record of batches. -/
theorem front_change (i : Sane C key (F, W, V)) (grows : ∀ y m, F.names y = some m → F'.names y = some m)
    (made : ∀ y, F'.names (some y) ≠ none → F.names (some y) ≠ none ∨ y ∈ W.desk.book.made)
    (points : ∀ a, F.names (some (.attempt a)) ≠ none → F'.points a = F.points a)
    (stage : ∀ j b, F'.stage j b ∈ [Firm.Stage.locked, .ready, .passed] → F.stage j b ∈ [Firm.Stage.locked, .ready, .passed] ∨
      F.names none ≠ none ∧ ∀ y ∈ X.items b, F.names (some y) ≠ none) : Sane C key (F', W, V) ∧ Later (F, W, V) (F', W, V) := by
  refine ⟨⟨i.key, fun y h => (made y h).elim (i.named y) id, fun y m h => grows y m (i.desk y m h), fun j b h => ?_, i.marked, i.called, i.lists, i.seen⟩,
    { later_refl (F, W, V) with names := grows, points := points }⟩
  have := (stage j b h).elim (i.stage j b) id
  exact ⟨ne_none_of grows this.1, fun y hy => ne_none_of grows (this.2 y hy)⟩
theorem front_stage (i : Sane C key (F, W, V)) (names : F'.names = F.names) (points : F'.points = F.points)
    (stage : ∀ j b, F'.stage j b ∈ [Firm.Stage.locked, .ready, .passed] → F.stage j b ∈ [Firm.Stage.locked, .ready, .passed] ∨
      F.names none ≠ none ∧ ∀ y ∈ X.items b, F.names (some y) ≠ none) : Sane C key (F', W, V) ∧ Later (F, W, V) (F', W, V) :=
  front_change i (fun _ _ e => names ▸ e) (fun _ e => .inl (names ▸ e)) (fun _ _ => by rw [points]) stage
theorem stage_move {j l : p.Party} {b c : Name} {x : Firm.Stage} {P : Firm.Stage → Prop} (h : P ((F.move j b x).stage l c)) : P (F.stage l c) ∨ l = j ∧ c = b ∧ P x := by
  by_cases e : l = j
  · subst e
    by_cases e' : c = b
    · subst e'; exact .inr ⟨rfl, rfl, by simpa only [Front.move, update_self] using h⟩
    · exact .inl (by simpa only [Front.move, update_self, update_of_ne e'] using h)
  · exact .inl (by simpa only [Front.move, update_of_ne e] using h)
theorem note_keeps (i : Sane C key (F, W, V)) {made : Set Item} (hm : made ⊆ W.desk.book.made) (x : X.Move) :
    Sane C key (F.note made x, W, V) ∧ Later (F, W, V) (F.note made x, W, V) := by
  have same := And.intro i (later_refl (F, W, V))
  unfold Front.note
  split
  · split
    · rename_i y m n c
      refine front_change i (fun z w hz => ?_) (fun z hz => ?_) (fun a ha => ?_) fun _ _ h => .inl h
      · dsimp only; rwa [update_of_ne (by rintro rfl; simp [c.1] at hz)]
      · by_cases e : some z = y
        · exact .inr (hm (c.2 z e.symm))
        · dsimp only at hz; rw [update_of_ne e] at hz; exact .inl hz
      · exact if_neg (by rintro rfl; exact ha c.1)
    · exact same
  · split
    exacts [same, front_stage i rfl rfl fun _ _ h => .inl h]
  · split
    · rename_i c
      refine front_stage i rfl rfl fun l b h => ?_
      rcases stage_move (P := (· ∈ [Firm.Stage.locked, .ready, .passed])) h with h | ⟨rfl, rfl, -⟩
      exacts [.inl h, .inl (by simp [c.1])]
    · exact same
  · split
    · rename_i c
      refine front_stage i rfl rfl fun l b h => ?_
      rcases stage_move (P := (· ∈ [Firm.Stage.locked, .ready, .passed])) h with h | ⟨rfl, rfl, -⟩
      exacts [.inl h, .inl (by simp [c.1])]
    · exact same
  · refine front_stage i rfl rfl fun l b h => ?_
    rcases stage_move (P := (· ∈ [Firm.Stage.locked, .ready, .passed])) h with h | ⟨-, -, h⟩
    exacts [.inl h, by simp at h]
  · rename_i j _
    refine front_stage i rfl rfl fun l b h => .inl ?_
    by_cases e : l = j
    · subst e
      simp only [update_self] at h
      split at h <;> simp at h
    · simpa only [update_of_ne e] using h
  · exact same

end RobustTables.Sound.Keep
