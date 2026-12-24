import Model.PB.Inv
namespace E2E.PB
open Lean.Grind MM Fields Classical Skel Skel.Dist

attribute [local irreducible] Par.send Par.out Par.conv Par.test Par.Form Par.Own Par.outK

@[simp] theorem upd_self {α β : Type} [DecidableEq α] (g : α → β) (a : α) (b : β) : E2E.upd g a b a = b := by simp [E2E.upd]
theorem upd_ne {α β : Type} [DecidableEq α] (g : α → β) {a x : α} (b : β) (h : x ≠ a) : E2E.upd g a b x = g x := by
  simp [E2E.upd, h]
@[simp] theorem upd2_self {β : Type} (g : Nat → Id → β) (n i) (b : β) : upd2 g n i b n i = b := by simp [upd2]
theorem upd2_ne {β : Type} (g : Nat → Id → β) {n i n' i'} (b : β) (h : ¬ (n' = n ∧ i' = i)) : upd2 g n i b n' i' = g n' i' := by
  unfold upd2
  by_cases c : n' = n
  · subst c; rw [upd_self, upd_ne _ _ fun e => h ⟨rfl, e⟩]
  · rw [upd_ne _ _ c]

variable {R : Par} {ω : Om} {t t' : RunSt} {x : RunIn}

theorem stop_ge (R : Par) (i : Id) : 4 ≤ R.stop i := by unfold Par.stop; split <;> (try split) <;> omega
theorem not_pk (h : R.kind = .reshare) : ¬ R.pk := fun c => by rw [c.1] at h; cases h
theorem stop_pk (h : R.pk) {i : Id} (hi : i ∈ R.S) : R.stop i = 17 := by
  unfold Par.stop Par.k
  rw [if_neg fun c => not_pk c h, if_neg fun c => c.2 hi, if_pos h]
theorem keeps_side (ok : R.Ok) {i : Id} (hp : i ∈ R.places) (hk : R.keeps i) : i ∈ (if R.kind = .reshare then R.N else R.S) := by
  unfold Par.places at hp
  by_cases r : R.kind = .reshare
  · rw [if_pos r]; exact (List.mem_append.1 hp).resolve_left (hk.1.resolve_left fun z => z r)
  · rw [if_neg r]
    by_cases p : R.pk
    · exact Classical.byContradiction fun z => hk.2 ⟨p, z⟩
    · rwa [ok.N_nil r p, List.append_nil] at hp
theorem lst_one {i : Id} (hi : i ∈ R.places) (hs : ¬ (R.pk ∧ i ∉ R.S)) :
    ∃ rcv len, R.lst 1 = some ⟨some .dealt, R.places, rcv, len⟩ ∧ i ∈ rcv := by
  unfold Par.lst
  by_cases p : R.pk
  · exact ⟨R.S, _, by rw [if_pos p]; rfl, Classical.byContradiction fun z => hs ⟨p, z⟩⟩
  · exact ⟨R.places, _, by rw [if_neg p, if_pos rfl], hi⟩
theorem lst_nine (p : R.pk) : R.lst 9 = some ⟨some .held, R.places, R.S, fun _ => (0, 0)⟩ := by
  unfold Par.lst; rw [if_pos p]; rfl
theorem mem_hon {l : List Id} {j : Id} : j ∈ R.hon l ↔ j ∈ l ∧ R.C j = false := by simp [Par.hon]
theorem hon_S_sub {j : Id} (h : j ∈ R.hon R.S) : j ∈ R.hon R.places :=
  mem_hon.2 ⟨List.mem_append_left _ (mem_hon.1 h).1, (mem_hon.1 h).2⟩
def IsPass (o : RunOut) : Prop := ∃ a cs f, o = .pass a cs f

theorem emit_join (J i tr) : (R.emit ω t J i tr).2.join = t.join := by unfold Par.emit; simp only []; split <;> rfl
theorem emit_tr (J i tr) : (R.emit ω t J i tr).2.tr = E2E.upd t.tr i tr := by unfold Par.emit; simp only []; split <;> rfl
theorem newTags_mem {J i tr m g} (h : g ∈ R.newTags J i tr m) : g.i = i ∧ g.cs = tr.map (·.com) := by
  unfold Par.newTags at h
  split at h
  · split at h
    · obtain ⟨j, _, rfl⟩ := List.mem_map.1 h; exact ⟨rfl, rfl⟩
    · cases h
  · cases h
theorem emit_tags {J i tr g} (h : g ∈ (R.emit ω t J i tr).2.tags) : g ∈ t.tags ∨ (g.i = i ∧ g.cs = tr.map (·.com)) := by
  unfold Par.emit at h; simp only [] at h
  split at h
  · exact .inl h
  · rcases List.mem_append.1 h with h | h
    · exact .inr (newTags_mem h)
    · exact .inl h
theorem emit_pass {J i tr o cs f} (h : (R.emit ω t J i tr).1 = .pass o cs f) : tr.length = R.stop i ∧ R.keeps i ∧
    cs = tr.map (·.com) ∧ o = R.out (view R.C ω i J) i tr ∧ f = R.conv (view R.C ω i J) i o := by
  unfold Par.emit at h; simp only [] at h
  split at h
  · rename_i c; cases h; exact ⟨c.1, c.2, rfl, rfl, rfl⟩
  · cases h
theorem emit_isPass {J i tr} (h : tr.length = R.stop i ∧ R.keeps i) : IsPass (R.emit ω t J i tr).1 := by
  unfold Par.emit; simp only []; rw [if_pos h]; exact ⟨_, _, _, rfl⟩

theorem step_cases (R : Par) (ω : Om) (t : RunSt) (x : RunIn) :
    ((R.step ω t x).2.join = t.join ∧ (R.step ω t x).2.tr = t.tr ∧ (R.step ω t x).2.tags = t.tags ∧ ¬ IsPass (R.step ω t x).1 ∧
      ∀ i J, x = .join i J → ¬ (i ∈ R.places ∧ R.C i = false ∧ t.join i = none)) ∨
    (∃ i J, x = .join i J ∧ i ∈ R.places ∧ R.C i = false ∧ t.join i = none ∧
      R.step ω t x = R.emit ω { t with join := E2E.upd t.join i (some J) } J i []) ∨
    ∃ i y J, x = .reply i y ∧ t.join i = some J ∧ (t.tr i).length < R.stop i ∧ R.falseTags t.tags J i (t.tr i) y = [] ∧
      R.step ω t x = R.emit ω t J i (t.tr i ++ [y]) := by
  have np : ∀ {o : RunOut}, (∀ a cs f, o ≠ .pass a cs f) → ¬ IsPass o := fun h ⟨a, cs, f, e⟩ => h a cs f e
  cases x with
  | join i J =>
    by_cases c : i ∈ R.places ∧ R.C i = false ∧ (t.join i).isNone
    · exact .inr (.inl ⟨i, J, rfl, c.1, c.2.1, Option.isNone_iff_eq_none.1 c.2.2, by simp only [Par.step, if_pos c]⟩)
    · refine .inl ?_
      simp only [Par.step, if_neg c]
      refine ⟨trivial, trivial, trivial, np (by intro _ _ _ e; cases e), ?_⟩
      intro i' J' e z; cases e; exact c ⟨z.1, z.2.1, by rw [z.2.2]; rfl⟩
  | fin i =>
    refine .inl ?_
    simp only [Par.step]
    split
    · exact ⟨rfl, rfl, rfl, np (by intro _ _ _ e; cases e), by intro _ _ e; cases e⟩
    · split <;> exact ⟨rfl, rfl, rfl, np (by intro _ _ _ e; cases e), by intro _ _ e; cases e⟩
  | peek i J =>
    refine .inl ?_
    simp only [Par.step]
    split <;> exact ⟨rfl, rfl, rfl, np (by intro _ _ _ e; cases e), by intro _ _ e; cases e⟩
  | reply i y =>
    simp only [Par.step]
    split
    · exact .inl ⟨rfl, rfl, rfl, np (by intro _ _ _ e; cases e), by intro _ _ e; cases e⟩
    · rename_i J hJ
      split
      · exact .inl ⟨rfl, rfl, rfl, np (by intro _ _ _ e; cases e), by intro _ _ e; cases e⟩
      · rename_i c1
        split
        · exact .inl ⟨rfl, rfl, rfl, np (by intro _ _ _ e; cases e), by intro _ _ e; cases e⟩
        · split
          · refine .inl ⟨rfl, rfl, rfl, np ?_, by intro _ _ e; cases e⟩
            intro _ _ _ e; simp only [] at e; split at e <;> cases e
          · rename_i c3
            split
            · exact .inr (.inr ⟨i, y, J, rfl, hJ, by have := fun z => c1 (.inr z); omega, c3, rfl⟩)
            · exact .inl ⟨rfl, rfl, rfl, np (by intro _ _ _ e; cases e), by intro _ _ e; cases e⟩

theorem step_join_cases (R : Par) (ω : Om) (t : RunSt) (x : RunIn) : ((R.step ω t x).2.join = t.join ∧
      ∀ i J, x = .join i J → ¬ (i ∈ R.places ∧ R.C i = false ∧ t.join i = none)) ∨
    ∃ i J, x = .join i J ∧ i ∈ R.places ∧ R.C i = false ∧ t.join i = none ∧ (R.step ω t x).2.join = E2E.upd t.join i (some J) := by
  rcases step_cases R ω t x with c | ⟨i, J, c1, c2, c3, c4, c5⟩ | ⟨i, y, J, c1, _, _, _, c5⟩
  · exact .inl ⟨c.1, c.2.2.2.2⟩
  · exact .inr ⟨i, J, c1, c2, c3, c4, by rw [c5, emit_join]⟩
  · exact .inl ⟨by rw [c5, emit_join], by intro _ _ e; rw [c1] at e; cases e⟩
theorem step_join_some {j J} (h : t.join j = some J) : (R.step ω t x).2.join j = some J := by
  rcases step_join_cases R ω t x with c | ⟨i, J', _, _, _, c4, c5⟩
  · rw [c.1, h]
  · rw [c5, upd_ne _ _ (fun e => by rw [e, c4] at h; cases h), h]
theorem step_join_eq {j} (h : (t.join j).isSome) : (R.step ω t x).2.join j = t.join j := by
  obtain ⟨J, e⟩ := Option.isSome_iff_exists.1 h
  rw [step_join_some e, e]
theorem step_tr (ok : EngOk R t) (j : Id) : (R.step ω t x).2.tr j = t.tr j ∨ ∃ y, x = .reply j y ∧ (t.join j).isSome ∧
    (t.tr j).length < R.stop j ∧ (R.step ω t x).2.tr j = t.tr j ++ [y] := by
  rcases step_cases R ω t x with c | ⟨i, J, _, _, _, c4, c5⟩ | ⟨i, y, J, c1, c2, c3, _, c5⟩
  · exact .inl (by rw [c.2.1])
  · refine .inl ?_
    rw [c5, emit_tr]
    by_cases e : j = i
    · subst e; rw [upd_self, ok.fresh j c4]
    · rw [upd_ne _ _ e]
  · by_cases e : j = i
    · subst e; exact .inr ⟨y, c1, by rw [c2]; rfl, c3, by rw [c5, emit_tr, upd_self]⟩
    · exact .inl (by rw [c5, emit_tr, upd_ne _ _ e])
theorem step_tr_prefix (ok : EngOk R t) (j : Id) : t.tr j <+: (R.step ω t x).2.tr j := by
  rcases step_tr (ω := ω) (x := x) ok j with e | ⟨y, _, _, _, e⟩ <;> rw [e]
  · exact List.prefix_refl _
  · exact List.prefix_append _ _
theorem step_head (ok : EngOk R t) {j : Id} (h : t.tr j ≠ []) :
    ((R.step ω t x).2.tr j).headD .nil = (t.tr j).headD .nil := by
  obtain ⟨l, e⟩ := step_tr_prefix (ω := ω) (x := x) ok j
  rw [← e]; cases c : t.tr j with
  | nil => exact absurd c h
  | cons _ _ => rfl
theorem step_pass {o cs f} (h : (R.step ω t x).1 = .pass o cs f) : ∃ i y J, x = .reply i y ∧ t.join i = some J ∧
    (R.step ω t x).2.join = t.join ∧ (R.step ω t x).2.tr = E2E.upd t.tr i (t.tr i ++ [y]) ∧ (t.tr i).length + 1 = R.stop i ∧
    R.keeps i ∧ cs = (t.tr i ++ [y]).map (·.com) ∧ o = R.out (view R.C ω i J) i (t.tr i ++ [y]) ∧
    f = R.conv (view R.C ω i J) i o := by
  rcases step_cases R ω t x with c | ⟨i, J, _, _, _, _, c5⟩ | ⟨i, y, J, c1, c2, _, _, c5⟩
  · exact absurd ⟨_, _, _, h⟩ c.2.2.2.1
  · rw [c5] at h; have := (emit_pass h).1; have := stop_ge R i; simp at *; omega
  · rw [c5] at h ⊢
    obtain ⟨d1, d2, d3, d4⟩ := emit_pass h
    exact ⟨i, y, J, c1, c2, emit_join _ _ _, emit_tr _ _ _, by simpa using d1, d2, d3, d4⟩
theorem step_nopass (ok : EngOk R t) (h : ¬ IsPass (R.step ω t x).1) {j} (hk : R.keeps j)
    (hl : ((R.step ω t x).2.tr j).length = R.stop j) : (R.step ω t x).2.tr j = t.tr j := by
  rcases step_cases R ω t x with c | ⟨i, J, _, _, _, c4, c5⟩ | ⟨i, y, J, c1, c2, c3, _, c5⟩
  · rw [c.2.1]
  · rcases step_tr (ω := ω) (x := x) ok j with e | ⟨y, e, _⟩
    · exact e
    · subst_vars; contradiction
  · rw [c5] at h hl ⊢
    rw [emit_tr] at hl ⊢
    by_cases e : j = i
    · subst e; rw [upd_self] at hl; exact absurd (emit_isPass ⟨hl, hk⟩) h
    · rw [upd_ne _ _ e]
theorem echo_all (ok : EngOk R t) {i y J nm rcv len} (hJ : t.join i = some J)
    (hl : R.lst (t.tr i).length = some ⟨some nm, R.places, rcv, len⟩) (hi : i ∈ rcv)
    (hf : R.falseTags t.tags J i (t.tr i) y = []) :
    ∀ j ∈ R.hon R.places, (t.join j).isSome ∧ (t.tr i).length ≤ (t.tr j).length := by
  intro j hj
  obtain ⟨hp, hc⟩ := mem_hon.1 hj
  by_cases e : j = i
  · subst e; exact ⟨by rw [hJ]; rfl, Nat.le_refl _⟩
  · unfold Par.falseTags at hf
    rw [hl] at hf
    simp only [hi, if_true] at hf
    have := List.filter_eq_nil_iff.1 hf j hp
    simp only [decide_eq_true_eq] at this
    obtain ⟨_, v | ⟨_, v⟩⟩ : R.Valid t.tags J i (t.tr i) y nm j := Classical.byContradiction fun z => this ⟨e, z⟩
    · rw [hc] at v; cases v
    · have := ok.tags _ v
      simp only [List.length_map] at this
      exact this
theorem dealt_all (ok : EngOk R t) {i y J} (hJ : t.join i = some J) (hs : ¬ (R.pk ∧ i ∉ R.S)) (h1 : (t.tr i).length = 1)
    (hf : R.falseTags t.tags J i (t.tr i) y = []) : ∀ j ∈ R.hon R.places, (t.join j).isSome ∧ t.tr j ≠ [] := by
  intro j hj
  obtain ⟨rcv, len, a, b⟩ := lst_one (ok.joined i (by rw [hJ]; rfl)).1 hs
  have := echo_all ok hJ (h1 ▸ a) b hf j hj
  exact ⟨this.1, fun z => by rw [z, h1] at this; exact absurd this.2 (by simp)⟩
theorem dealt_link (ok : EngOk R t) {i y J} (hJ : t.join i = some J) (hs : i ∈ R.S) (h1 : (t.tr i).length = 1)
    (hf : R.falseTags t.tags J i (t.tr i) y = []) : ∀ j ∈ R.hon R.S, j ≠ i → J.link j = true := by
  intro j hj e
  obtain ⟨rcv, len, a, b⟩ := lst_one (ok.joined i (by rw [hJ]; rfl)).1 fun z => z.2 hs
  obtain ⟨hp, hc⟩ := mem_hon.1 (hon_S_sub hj)
  unfold Par.falseTags at hf
  rw [h1, a] at hf
  simp only [b, if_true] at hf
  have := List.filter_eq_nil_iff.1 hf j hp
  simp only [decide_eq_true_eq] at this
  obtain ⟨_, v | ⟨v, _⟩⟩ : R.Valid t.tags J i (t.tr i) y .dealt j := Classical.byContradiction fun z => this ⟨e, z⟩
  · rw [hc] at v; cases v
  · exact v
theorem step_ok (ok : EngOk R t) : EngOk R (R.step ω t x).2 := by
  have mono : ∀ j, (t.join j).isSome → ((R.step ω t x).2.join j).isSome := fun j h => by rw [step_join_eq h]; exact h
  have len : ∀ j, (t.tr j).length ≤ ((R.step ω t x).2.tr j).length := fun j => (step_tr_prefix ok j).length_le
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun g hg => ?_, fun i => ?_, fun i hs hi j hj => ?_,
    fun i hs J hJ kb hi => ?_, fun p i hs hi j hj => ?_⟩
  · have h0 : t.join i = none := by
      cases e : t.join i with
      | none => rfl
      | some J => rw [step_join_some e] at hi; cases hi
    rcases step_tr (ω := ω) (x := x) ok i with e | ⟨y, _, e, _⟩
    · rw [e, ok.fresh i h0]
    · rw [h0] at e; cases e
  · rcases step_join_cases R ω t x with c | ⟨i', J', _, c2, c3, _, c5⟩
    · exact ok.joined i (c.1 ▸ hi)
    · by_cases e : i = i'
      · subst e; exact ⟨c2, c3⟩
      · rw [c5, upd_ne _ _ e] at hi; exact ok.joined i hi
  · have old : g ∈ t.tags → _ := fun h => And.intro (mono _ (ok.tags g h).1) (Nat.le_trans (ok.tags g h).2 (len _))
    rcases step_cases R ω t x with c | ⟨i, J, _, _, _, _, c5⟩ | ⟨i, y, J, _, c2, _, _, c5⟩
    · exact old (c.2.2.1 ▸ hg)
    · rcases emit_tags (c5 ▸ hg) with h | ⟨h1, h2⟩
      · exact old h
      · rw [c5, emit_join, h1, h2]; simp
    · rcases emit_tags (c5 ▸ hg) with h | ⟨h1, h2⟩
      · exact old h
      · rw [c5, emit_join, emit_tr, h1, h2, c2]; simp
  · rcases step_tr (ω := ω) (x := x) ok i with e | ⟨y, _, _, c, e⟩ <;> rw [e]
    · exact ok.len i
    · simp; omega
  · have fin : (t.join j).isSome ∧ t.tr j ≠ [] → ((R.step ω t x).2.join j).isSome ∧ (R.step ω t x).2.tr j ≠ [] := fun h =>
      ⟨mono j h.1, fun z => h.2 (List.eq_nil_of_length_eq_zero (by have := len j; rw [z] at this; simpa using this))⟩
    by_cases c2 : 2 ≤ (t.tr i).length
    · exact fin (ok.all i hs c2 j hj)
    · rcases step_cases R ω t x with c | ⟨i', J, e, _⟩ | ⟨i', y, J, c1, d2, _, d4, c5⟩
      · rw [c.2.1] at hi; exact absurd hi c2
      · rcases step_tr (ω := ω) (x := x) ok i with z | ⟨y, z, _⟩
        · rw [z] at hi; exact absurd hi c2
        · rw [e] at z; cases z
      · rcases step_tr (ω := ω) (x := x) ok i with z | ⟨y', z, _, _, z'⟩
        · rw [z] at hi; exact absurd hi c2
        · rw [c1] at z; cases z
          rw [z'] at hi
          exact fin (dealt_all ok d2 hs (by simp at hi; omega) d4 j hj)
  · by_cases c2 : 2 ≤ (t.tr i).length
    · cases e : t.join i with
      | none => rw [ok.fresh i e] at c2; cases c2
      | some J0 => rw [step_join_some e] at hJ; cases hJ; exact ok.link i hs _ e kb c2
    · rcases step_cases R ω t x with c | ⟨i', J', e, _⟩ | ⟨i', y, J', c1, d2, _, d4, c5⟩
      · rw [c.2.1] at hi; exact absurd hi c2
      · rcases step_tr (ω := ω) (x := x) ok i with z | ⟨y, z, _⟩
        · rw [z] at hi; exact absurd hi c2
        · rw [e] at z; cases z
      · rcases step_tr (ω := ω) (x := x) ok i with z | ⟨y', z, _, _, z'⟩
        · rw [z] at hi; exact absurd hi c2
        · rw [c1] at z; cases z
          rw [z'] at hi
          rw [step_join_some d2] at hJ; cases hJ
          exact dealt_link ok d2 hs (by simp at hi; omega) d4
  · refine Nat.le_trans ?_ (len j)
    by_cases c2 : 10 ≤ (t.tr i).length
    · exact ok.held p i hs c2 j hj
    · rcases step_cases R ω t x with c | ⟨i', J, e, _⟩ | ⟨i', y, J, c1, d2, _, d4, c5⟩
      · rw [c.2.1] at hi; exact absurd hi c2
      · rcases step_tr (ω := ω) (x := x) ok i with z | ⟨y, z, _⟩
        · rw [z] at hi; exact absurd hi c2
        · rw [e] at z; cases z
      · rcases step_tr (ω := ω) (x := x) ok i with z | ⟨y', z, _, _, z'⟩
        · rw [z] at hi; exact absurd hi c2
        · rw [c1] at z; cases z
          rw [z'] at hi
          have l9 : (t.tr i).length = 9 := by simp at hi; omega
          exact l9 ▸ (echo_all ok d2 (l9 ▸ lst_nine p) hs d4 j hj).2
theorem engOk_init (R : Par) : EngOk R .init :=
  ⟨fun _ _ => rfl, fun _ h => (by cases h), fun _ h => (by cases h), fun _ => Nat.zero_le _, fun _ _ h => (by cases h),
   fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
theorem pass_all (ok : EngOk R t) (h : IsPass (R.step ω t x).1) : ∀ j ∈ R.hon R.places, (t.join j).isSome ∧ t.tr j ≠ [] := by
  obtain ⟨o, cs, f, h⟩ := h
  obtain ⟨i, _, _, _, _, _, _, c, kp, _⟩ := step_pass h
  exact ok.all i kp.2 (by have := stop_ge R i; omega)
theorem EngOk.full (ok : EngOk R t) {i : Id} (kp : R.keeps i) (c : (t.tr i).length = R.stop i) :
    ∀ j ∈ R.hon R.places, R.pk → 5 ≤ (t.tr j).length := fun j hj p => by
  have hs : i ∈ R.S := Classical.byContradiction fun z => kp.2 ⟨p, z⟩
  have := ok.held p i hs (by rw [c, stop_pk p hs]; omega) j hj
  omega
theorem step_getD (ok : EngOk R t) {j : Id} {r : Nat} (h : r < (t.tr j).length) :
    ((R.step ω t x).2.tr j).getD r .nil = (t.tr j).getD r .nil := by
  obtain ⟨l, e⟩ := step_tr_prefix (ω := ω) (x := x) ok j
  rw [← e, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

end E2E.PB
