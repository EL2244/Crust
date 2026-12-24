import RobustTables.Proof.Sound.KeepsBook

/-! # Progress: the steps of the book, call by call -/
noncomputable section
namespace RobustTables.Sound.Keep
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal)
variable {p : Profile} {X : Firm p} {C F : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {B B' : Book p} {V V' V'' : Vault p} {α : Type}

theorem act_list {k j l a} (h : Path (Vaults key g) (B.act C F Q k (.list j l)) V (a, B') V') : Base key B V B' V' ∧ Effect C B B' (.list j l) a := by
  simp only [Book.act] at h
  split at h
  · rename_i c
    obtain ⟨-, -, -, -, len, -, coin, items, -⟩ := c
    have s (B'' : Book p) (e₁ : B''.mark = (B.setMarks j fun y => if y = .coin l.coin then some .spent else if y ∈ l.items then some (.listed l.coin) else B.mark j y).mark)
        (e₂ : B''.lists = update B.lists j (update (B.lists j) l.coin (some { view := { list := l } })))
        (e₃ : B''.called = update B.called j (insert { list := l } (B.called j))) (r) : Effect C B B'' (.list j l) (some r) := by
      refine ⟨List.forall_mem_cons.2 ⟨coin, items⟩, len, ⟨e₂, e₃, fun i y hy => ?_, fun i m hm => ?_⟩, by simp [e₁, Book.setMarks]⟩ <;> rw [e₁] at * <;> by_cases e : i = j
      · subst e
        simp only [Book.setMarks, update_self] at hy
        split_ifs at hy with c₁ c₂
        exacts [.inl (by simp [c₁, coin]), .inr ⟨rfl, c₂⟩, .inl hy]
      · exact .inl (by simpa only [Book.setMarks, update_of_ne e] using hy)
      · subst e
        simp only [Book.setMarks, update_self, if_neg (not_coin_mem_items l m), hm, ite_self]
      · simpa only [Book.setMarks, update_of_ne e] using hm
    split at h
    · obtain ⟨κ, h1, e⟩ := path_map.1 h
      cases e; rw [path_blank rfl h1]
      exact ⟨.of_ext rfl rfl (.refl _), by apply s <;> rfl⟩
    · obtain ⟨e, rfl⟩ := h; cases e
      exact ⟨.of_ext rfl rfl (.refl _), by apply s <;> rfl⟩
  · obtain ⟨e, rfl⟩ := h; cases e
    exact ⟨.of_ext rfl rfl (.refl _), Shrinks.refl _⟩

theorem act_step {k j n toss reply more a} (h : Path (Vaults key g) (B.act C F Q k (.step j n toss reply more)) V (a, B') V') :
    Base key B V B' V' ∧ Effect C B B' (.step j n toss reply more) a := by
  simp only [Book.act] at h
  cases ho : B.lists j n with
  | none => rw [ho] at h; obtain ⟨e, rfl⟩ := h; cases e; exact ⟨.of_ext rfl rfl (.refl _), Shrinks.refl _⟩
  | some o =>
    rw [ho] at h
    simp only [Option.elim_some] at h
    generalize (if o.view.steps = [] then toss else o.view.toss) = ts at h
    split at h
    · rename_i c
      obtain ⟨picks, u, h1, h⟩ := path_bind.1 h
      obtain ⟨e1, f1⟩ := path_mapM (I := fun _ t => Ext V t) (P := fun _ _ => True) (fun _ _ _ _ _ i h => ⟨i.trans (path_pick h), trivial⟩) h1 (.refl _)
      have len : picks.length = more := by rw [← f1.length_eq, List.length_range']
      split at h
      · obtain ⟨e, rfl⟩ := h; cases e; exact ⟨.of_ext rfl rfl e1, shrinks_leave ..⟩
      · rename_i c'
        have s (B'' : Book p) (e₁ : B''.mark = (B.setMarks j fun y => if ∃ x ∈ (o.view.list.positions.drop o.chals.length).take more, y = .kit x.kit then
              some (.masked n) else B.mark j y).mark) (o' : Open p)
            (ho' : o' = ⟨⟨o.view.list, ts, o.view.steps ++ [(reply, more)]⟩, o.chals ++ picks.filterMap id, o.chals.length⟩)
            (e₂ : B''.lists = update B.lists j (update (B.lists j) n (some o'))) (e₃ : B''.called = update B.called j (insert o'.view (B.called j))) (r) :
            Effect C B B'' (.step j n toss reply more) (some r) := by
          subst ho'
          refine ⟨o, _, _, ho, (length_filterMap_id c').trans len, c.2.1, e₂, e₃, fun i y hy => ?_, fun i m hm => ?_⟩ <;> rw [e₁] at * <;> by_cases e : i = j
          · subst e
            simp only [Book.setMarks, update_self] at hy
            split_ifs at hy with c₁
            · obtain ⟨x, hx, rfl⟩ := c₁
              exact .inr ⟨rfl, List.mem_flatMap.2 ⟨x, List.mem_of_mem_drop (List.mem_of_mem_take hx), by simp⟩⟩
            · exact .inl hy
          · exact .inl (by simpa only [Book.setMarks, update_of_ne e] using hy)
          · subst e
            simp only [Book.setMarks, update_self]
            rw [if_neg (by simp)]; exact hm
          · simpa only [Book.setMarks, update_of_ne e] using hm
        generalize Book.records _ n = rec at h
        rcases rec with _ | rec
        · obtain ⟨e, rfl⟩ := h; cases e; exact ⟨.of_ext rfl rfl e1, by apply s _ _ _ rfl <;> rfl⟩
        · rw [Option.elim_some] at h
          split at h
          · obtain ⟨D, w, h2, e, rfl⟩ := path_bind.1 h
            cases e
            have e2 := (path_mapM (I := fun _ t => t = u) (P := fun _ _ => True) (f := fun x : Position × Chal => (vault (.mask x.1.attempt x.1.kit x.2) : Code p Fp))
              (fun x _ _ _ _ i h => ⟨(path_blank (z := .mask x.1.attempt x.1.kit x.2) rfl h).trans i, trivial⟩) h2 rfl).1
            exact ⟨.of_ext rfl rfl (e2 ▸ e1), by apply s _ _ _ rfl <;> rfl⟩
          · obtain ⟨e, rfl⟩ := h; cases e; exact ⟨.of_ext rfl rfl e1, by apply s _ _ _ rfl <;> rfl⟩
    · obtain ⟨e, rfl⟩ := h; cases e; exact ⟨.of_ext rfl rfl (.refl _), Shrinks.refl _⟩

theorem act_effect {k} {x : Call p} {a} (h : Path (Vaults key g) (B.act C F Q k x) V (a, B') V') : Base key B V B' V' ∧ Effect C B B' x a := by
  have still : Base key B V B V := .of_ext rfl rfl (.refl _)
  cases x with
  | list j l => exact act_list h
  | step j n toss reply more => exact act_step h
  | key => obtain ⟨e, rfl⟩ := h; cases e; exact ⟨still, Shrinks.refl _⟩
  | nonce c known =>
    simp only [Book.act] at h
    split at h
    · obtain ⟨e, rfl⟩ := h; cases e; exact ⟨still, Shrinks.refl _⟩
    · rename_i new
      obtain ⟨r, h1, e⟩ := path_map.1 h
      cases e
      have := path_vault h1
      rw [if_pos (show Stays (.nonce c known) = true from rfl)] at this
      simp only [Vault.answer, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at this
      obtain ⟨_, -, _, -, _, -, e⟩ := this
      cases e
      exact ⟨⟨fun _ h => h, id, Set.subset_insert _ _, fun b hb => update_of_ne (by rintro rfl; exact new hb) _ _, fun _ _ => rfl, fun _ _ => rfl,
        fun _ _ h => h⟩, .of_eq rfl rfl rfl⟩
  | kit c known =>
    simp only [Book.act] at h
    split at h
    · obtain ⟨e, rfl⟩ := h; cases e; exact ⟨still, Shrinks.refl _⟩
    · rename_i new
      obtain ⟨r, h1, e⟩ := path_map.1 h
      cases e
      have := path_vault h1
      rw [if_pos (show Stays (.kit c known) = true from rfl)] at this
      simp only [Vault.answer, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at this
      obtain ⟨_, -, _, -, _, -, _, -, e⟩ := this
      cases e
      exact ⟨⟨fun _ h => h, id, Set.subset_insert _ _, fun _ _ => rfl, fun b hb => update_of_ne (by rintro rfl; exact new hb) _ _, fun _ _ => rfl,
        fun _ _ h => h⟩, .of_eq rfl rfl rfl⟩
  | coin c =>
    simp only [Book.act] at h
    split at h
    · obtain ⟨e, rfl⟩ := h; cases e; exact ⟨still, Shrinks.refl _⟩
    · rename_i new
      obtain ⟨r, h1, e⟩ := path_map.1 h
      cases e
      have := path_vault h1
      rw [if_pos (show Stays (.coin c) = true from rfl)] at this
      simp only [Vault.answer, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at this
      obtain ⟨_, -, e⟩ := this
      cases e
      exact ⟨⟨fun _ h => h, id, Set.subset_insert _ _, fun _ _ => rfl, fun _ _ => rfl, fun b hb => update_of_ne (by rintro rfl; exact new hb) _ _,
        fun _ _ h => h⟩, .of_eq rfl rfl rfl⟩
  | commit c split =>
    simp only [Book.act] at h
    split at h
    · obtain ⟨r, h1, e⟩ := path_map.1 h
      cases e; rw [path_blank rfl h1]; exact ⟨.of_ext rfl rfl (.refl _), .of_eq rfl rfl rfl⟩
    · obtain ⟨e, rfl⟩ := h; cases e; exact ⟨still, Shrinks.refl _⟩
  | plus κ l i => obtain ⟨r, h1, e⟩ := path_map.1 h; cases e; exact ⟨.of_ext rfl rfl (path_plus h1), Shrinks.refl _⟩
  | hold j y =>
    obtain ⟨e, rfl⟩ := h; cases e
    split
    · rename_i c
      refine ⟨.of_ext rfl rfl (.refl _), rfl, rfl, fun l z hz => ?_, fun l m hm => ?_⟩ <;> by_cases e : l = j
      · subst e
        by_cases e' : z = y
        · exact .inr ⟨rfl, e', (mem_sdiff.1 c.1).2⟩
        · exact .inl (by simpa only [Book.setMarks, update_self, update_of_ne e'] using hz)
      · exact .inl (by simpa only [Book.setMarks, update_of_ne e] using hz)
      · subst e
        simp only [Book.setMarks, update_self]
        rw [update_of_ne (by rintro rfl; simp [c.2.2] at hm)]; exact hm
      · simpa only [Book.setMarks, update_of_ne e] using hm
    · exact ⟨still, rfl, rfl, fun _ _ h => .inl h, fun _ _ h => h⟩
  | take j c w =>
    obtain ⟨e, rfl⟩ := h; cases e
    split
    · rename_i c'
      have := shrinks_set B j (update (B.mark j) (.attempt c) (some .free)) (fun y hy => by
        by_cases e : y = .attempt c
        · simp [e, c'.1]
        · rwa [update_of_ne e] at hy) fun n hn => by rwa [update_of_ne (by simp)]
      exact ⟨.of_ext rfl rfl (.refl _), this.1, this.2, this.3, this.4⟩
    · exact ⟨still, Shrinks.refl _⟩
  | ask n =>
    simp only [Book.act] at h
    generalize B.records n = rec at h
    rcases rec with _ | rec
    · obtain ⟨e, rfl⟩ := h; cases e; exact ⟨still, Shrinks.refl _⟩
    · rw [Option.elim_some] at h
      split at h
      · split at h
        · obtain ⟨r, h1, e⟩ := path_map.1 h
          cases e; rw [path_blank rfl h1]; exact ⟨.of_ext rfl rfl (.refl _), .of_eq rfl rfl rfl⟩
        · obtain ⟨e, rfl⟩ := h; cases e; exact ⟨still, Shrinks.refl _⟩
      · obtain ⟨e, rfl⟩ := h; cases e; exact ⟨still, Shrinks.refl _⟩
  | reclaim j n i =>
    obtain ⟨e, rfl⟩ := h; cases e
    split
    · split
      exacts [⟨.of_ext rfl rfl (.refl _), shrinks_leave ..⟩, ⟨still, Shrinks.refl _⟩]
    · exact ⟨still, Shrinks.refl _⟩
  | close j n => obtain ⟨e, rfl⟩ := h; cases e; exact ⟨.of_ext rfl rfl (.refl _), shrinks_leave ..⟩
  | spend j y =>
    obtain ⟨e, rfl⟩ := h; cases e
    split
    · exact ⟨.of_ext rfl rfl (.refl _), shrinks_leave ..⟩
    · exact ⟨.of_ext rfl rfl (.refl _), shrinks_leave ..⟩
    · rename_i m _ _ c
      refine ⟨.of_ext rfl rfl (.refl _), shrinks_set B j _ (fun z hz => ?_) fun n hn => ?_⟩
      · by_cases e : z = y
        · simp [e, c]
        · rwa [update_of_ne e] at hz
      · by_cases e : Item.coin n = y
        · subst e; exact update_self ..
        · rwa [update_of_ne e]
    · exact ⟨still, Shrinks.refl _⟩
  | restart j =>
    obtain ⟨e, rfl⟩ := h; cases e
    have := shrinks_set B j (fun y => (B.mark j y).map fun _ => .spent) (fun y hy => by simpa using hy) fun n hn => by simp [hn]
    refine ⟨.of_ext rfl rfl (.refl _), this.1, this.2, fun l n o ho => ?_, rfl⟩
    by_cases e : l = j
    · subst e; simp at ho
    · simpa only [update_of_ne e] using ho
theorem effect_refuse (x : Call p) : Effect C B B x x.refuse := by
  cases x <;> first | exact Shrinks.refl _ | exact ⟨rfl, rfl, fun _ _ h => .inl h, fun _ _ h => h⟩
/-- One step of the book. -/
theorem step_effect {x : Call p} {a} (h : Path (Vaults key g) (Book.step C F Q x B) V (a, B') V') : Base key B V B' V' ∧ Effect C B B' x a := by
  unfold Book.step at h
  split at h
  · exact act_effect h
  · rename_i hk
    split at h
    · split at h
      · obtain ⟨e, rfl⟩ := h; cases e; exact ⟨.of_ext rfl rfl (.refl _), Shrinks.refl _⟩
      · obtain ⟨r, h1, e⟩ := path_map.1 h
        cases e
        have := path_vault h1
        rw [if_pos (show Stays (p := p) .key = true from rfl)] at this
        cases (PMF.mem_support_pure_iff _ _).1 this
        refine ⟨⟨fun k h => by simp [hk] at h, fun _ k h => ?_, subset_rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => h⟩, .of_eq rfl rfl rfl⟩
        dsimp only at h
        split at h
        exacts [(Option.some.inj h).symm, by cases h]
    · obtain ⟨e, rfl⟩ := h; cases e; exact ⟨.of_ext rfl rfl (.refl _), effect_refuse _⟩

end RobustTables.Sound.Keep
