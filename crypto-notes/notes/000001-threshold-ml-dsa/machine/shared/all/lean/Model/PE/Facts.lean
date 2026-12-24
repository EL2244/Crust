import Model.PE.Defs
set_option linter.unusedSectionVars false
namespace E2E.PE
open Lean.Grind MM MM.Pg Fields Classical
attribute [local irreducible] keygen keygenShape Par.send Par.out Par.conv Par.test Par.Form view

theorem upd_eq {α β : Type} [DecidableEq α] (g : α → β) (a : α) (b : β) : E2E.upd g a b a = b := by simp [E2E.upd]
theorem upd_ne' {α β : Type} [DecidableEq α] (g : α → β) {a x : α} (b : β) (h : x ≠ a) : E2E.upd g a b x = g x := by
  simp [E2E.upd, h]

variable {R : Par} {ω : Om} {t : RunSt}

inductive Case (R : Par) (ω : Om) (t : RunSt) : RunIn → RunOut × RunSt → Prop
  | idle (x) : Case R ω t x (.quiet, t)
  | join (i J) : i ∈ R.places → R.C i = false → t.join i = none →
      Case R ω t (.join i J) (R.emit ω { t with join := E2E.upd t.join i (some J) } J i [])
  | drop (i y o) : (o = .quiet ∨ ∃ j, o = .complaint j) → Case R ω t (.reply i y) (o, { t with dead := E2E.upd t.dead i true })
  | take (i y J) : t.join i = some J → t.dead i = false → (t.tr i).length < R.stop i → R.Form i (t.tr i).length y →
      R.Own ω J i (t.tr i) y → R.falseTags t.tags J i (t.tr i) y = [] → R.test ((t.tr i).map (·.com)) y.com →
      Case R ω t (.reply i y) (R.emit ω t J i (t.tr i ++ [y]))
  | show (i J) : t.join i = some J → (t.tr i).length < R.k + 6 →
      Case R ω t (.fin i) (.disclose (view R.C ω i J).early, { t with dead := E2E.upd t.dead i true })
  | peek (i J) : i ∈ R.places → R.C i = false → Case R ω t (.peek i J) (.msg (R.send (view R.C ω i J) .nil i []), t)
theorem step_case (R : Par) (ω : Om) (t : RunSt) (x : RunIn) : Case R ω t x (R.step ω t x) := by
  cases x with
  | peek i J =>
    simp only [Par.step]; split
    · rename_i h; exact .peek i J h.1 h.2
    · exact .idle _
  | join i J =>
    simp only [Par.step]; split
    · rename_i h; exact .join i J h.1 h.2.1 (Option.isNone_iff_eq_none.1 h.2.2)
    · exact .idle _
  | fin i =>
    simp only [Par.step]; split
    · exact .idle _
    · split
      · rename_i J e h; exact .show i J e h.2.2
      · exact .idle _
  | reply i y =>
    simp only [Par.step]; split
    · exact .idle _
    · rename_i J e
      split
      · exact .idle _
      · rename_i h1
        split
        · exact .drop i y _ (.inl rfl)
        · rename_i h2
          split
          · refine .drop i y _ ?_; split
            · exact .inr ⟨_, rfl⟩
            · exact .inl rfl
          · rename_i h3
            split
            · rename_i h4
              have h2' := Classical.not_not.1 h2
              exact .take i y J e (by grind) (by omega) h2'.1 h2'.2 h3 h4
            · exact .drop i y _ (.inl rfl)

theorem emit_join (s : RunSt) (J i tr) : (R.emit ω s J i tr).2.join = s.join := by unfold Par.emit; split <;> rfl
theorem emit_dead (s : RunSt) (J i tr) : (R.emit ω s J i tr).2.dead = s.dead := by unfold Par.emit; split <;> rfl
theorem emit_tr (s : RunSt) (J i tr) : (R.emit ω s J i tr).2.tr = E2E.upd s.tr i tr := by unfold Par.emit; split <;> rfl
theorem emit_tags (s : RunSt) (J i tr) : (R.emit ω s J i tr).2.tags = s.tags ∨
    (R.emit ω s J i tr).2.tags = R.newTags J i tr (R.send (view R.C ω i J) J.key i tr) ++ s.tags := by
  unfold Par.emit; split
  · exact .inl rfl
  · exact .inr rfl

structure Le (t t' : RunSt) : Prop where
  join : ∀ i J, t.join i = some J → t'.join i = some J
  tr : ∀ i, t.tr i <+: t'.tr i
  dead : ∀ i, t.dead i = true → (t.join i).isSome → t'.dead i = true ∧ t'.tr i = t.tr i
  tags : t.tags ⊆ t'.tags
theorem Le.refl (t : RunSt) : Le t t := ⟨fun _ _ h => h, fun _ => List.prefix_rfl, fun _ h _ => ⟨h, rfl⟩, fun _ h => h⟩
theorem Le.trans {a b c : RunSt} (h : Le a b) (h' : Le b c) : Le a c :=
  ⟨fun i J x => h'.join i J (h.join i J x), fun i => (h.tr i).trans (h'.tr i), fun i x y => by
    obtain ⟨J, e⟩ := Option.isSome_iff_exists.1 y
    have a := h.dead i x y; have b := h'.dead i a.1 (by rw [h.join i J e]; rfl)
    exact ⟨b.1, b.2.trans a.2⟩, fun _ x => h'.tags (h.tags x)⟩

theorem falseTags_mono {tags tags' : List Tag} (hs : tags ⊆ tags') {J i tr x} (h : R.falseTags tags J i tr x = []) :
    R.falseTags tags' J i tr x = [] := by
  unfold Par.falseTags at h ⊢; split
  · rename_i e; simp only [e] at h
    split
    · rename_i c; simp only [c, if_true, List.filter_eq_nil_iff] at h ⊢
      intro j hj z
      simp only [decide_eq_true_eq] at z
      exact h j hj (decide_eq_true ⟨z.1, fun v => z.2 ⟨v.1, v.2.imp id fun w => ⟨w.1, hs w.2⟩⟩⟩)
    · rfl
  · rfl

structure Inv (R : Par) (ω : Om) (t : RunSt) : Prop where
  nil : ∀ i, t.join i = none → t.tr i = []
  hon : ∀ i J, t.join i = some J → i ∈ R.places ∧ R.C i = false
  len : ∀ i, (t.tr i).length ≤ R.stop i
  took : ∀ i J r y, t.join i = some J → (t.tr i)[r]? = some y → R.Form i r y ∧ R.Own ω J i ((t.tr i).take r) y ∧
    R.falseTags t.tags J i ((t.tr i).take r) y = [] ∧ R.test (((t.tr i).take r).map (·.com)) y.com
  tag : ∀ g ∈ t.tags, ∃ J r, t.join g.i = some J ∧ r ≤ (t.tr g.i).length ∧ g.cs = ((t.tr g.i).take r).map (·.com) ∧
    J.link g.j = true ∧ g.x = (R.send (view R.C ω g.i J) J.key g.i ((t.tr g.i).take r)).ent ∧
    ∃ L, R.lst r = some L ∧ L.nm = some g.nm

theorem newTags_spec {J i tr m} {g : Tag} (h : g ∈ R.newTags J i tr m) : g.i = i ∧ g.cs = tr.map (·.com) ∧ J.link g.j = true ∧
    g.x = m.ent ∧ ∃ L, R.lst tr.length = some L ∧ L.nm = some g.nm := by
  unfold Par.newTags at h; split at h
  · rename_i e; split at h
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
      have := (List.mem_filter.1 hj).2
      simp only [decide_eq_true_eq] at this
      exact ⟨rfl, rfl, this.2, rfl, _, e, rfl⟩
    · cases h
  · cases h

theorem step_le (h : Inv R ω t) (ω' : Om) (x : RunIn) : Le t (R.step ω' t x).2 := by
  have c := step_case R ω' t x
  generalize R.step ω' t x = r at c
  have tg : ∀ (s : RunSt) J i tr, s.tags ⊆ (R.emit ω' s J i tr).2.tags := fun s J i tr g hg => by
    rcases emit_tags (R := R) (ω := ω') s J i tr with e | e <;> rw [e] <;> simp [hg]
  have dd : ∀ i, Le t { t with dead := E2E.upd t.dead i true } := fun i =>
    ⟨fun _ _ h => h, fun _ => List.prefix_rfl, fun j x _ => ⟨by simp only [E2E.upd]; split <;> simp [x], rfl⟩, fun _ h => h⟩
  cases c with
  | idle => exact .refl t
  | peek => exact .refl t
  | drop i => exact dd i
  | «show» i => exact dd i
  | join i J _ _ e =>
    refine ⟨fun j J' x => ?_, fun j => ?_, fun j x y => ?_, tg { t with join := E2E.upd t.join i (some J) } _ _ _⟩
    · rw [emit_join]; simp only; rw [upd_ne' _ _ (by rintro rfl; rw [e] at x; cases x), x]
    · rw [emit_tr]; simp only [E2E.upd]; split
      · rename_i z; rw [z, h.nil i e]; exact List.prefix_rfl
      · exact List.prefix_rfl
    · rw [emit_dead, emit_tr]; exact ⟨x, upd_ne' _ _ (by rintro rfl; rw [e] at y; cases y)⟩
  | take i y J e hd =>
    refine ⟨fun j J' x => by rw [emit_join]; exact x, fun j => ?_, fun j x _ => ?_, tg _ _ _ _⟩
    · rw [emit_tr]; simp only [E2E.upd]; split
      · rename_i z; rw [z]; exact List.prefix_append _ _
      · exact List.prefix_rfl
    · rw [emit_dead, emit_tr]; exact ⟨x, upd_ne' _ _ (by rintro rfl; rw [hd] at x; cases x)⟩

theorem take_prefix {α : Type} {l m : List α} (h : l <+: m) {r : Nat} (hr : r ≤ l.length) : m.take r = l.take r := by
  obtain ⟨u, rfl⟩ := h; rw [List.take_append_of_le_length hr]

theorem Inv.step (h : Inv R ω t) (x : RunIn) : Inv R ω (R.step ω t x).2 := by
  have le := step_le h ω x
  have c := step_case R ω t x
  generalize R.step ω t x = r at c le
  have oldT : ∀ g ∈ t.tags, ∃ J k, r.2.join g.i = some J ∧ k ≤ (r.2.tr g.i).length ∧ g.cs = ((r.2.tr g.i).take k).map (·.com) ∧
      J.link g.j = true ∧ g.x = (R.send (view R.C ω g.i J) J.key g.i ((r.2.tr g.i).take k)).ent ∧
      ∃ L, R.lst k = some L ∧ L.nm = some g.nm := fun g hg => by
    obtain ⟨J, k, a1, a2, a3, a4, a5, a6⟩ := h.tag g hg
    have := (le.tr g.i).length_le
    exact ⟨J, k, le.join _ _ a1, by omega, by rw [take_prefix (le.tr _) a2]; exact a3, a4,
      by rw [take_prefix (le.tr _) a2]; exact a5, a6⟩
  have oldR : ∀ i J k y, t.join i = some J → (t.tr i)[k]? = some y → R.Form i k y ∧ R.Own ω J i ((r.2.tr i).take k) y ∧
      R.falseTags r.2.tags J i ((r.2.tr i).take k) y = [] ∧ R.test (((r.2.tr i).take k).map (·.com)) y.com := fun i J k y e hy => by
    obtain ⟨a1, a2, a3, a4⟩ := h.took i J k y e hy
    rw [take_prefix (le.tr i) (Nat.le_of_lt (List.getElem?_eq_some_iff.1 hy).1)]
    exact ⟨a1, a2, falseTags_mono le.tags a3, a4⟩
  have newT : ∀ (s : RunSt) J i tr, r = R.emit ω s J i tr → s.tags = t.tags → s.join i = some J → ∀ g ∈ r.2.tags,
      ∃ J k, r.2.join g.i = some J ∧ k ≤ (r.2.tr g.i).length ∧ g.cs = ((r.2.tr g.i).take k).map (·.com) ∧
      J.link g.j = true ∧ g.x = (R.send (view R.C ω g.i J) J.key g.i ((r.2.tr g.i).take k)).ent ∧
      ∃ L, R.lst k = some L ∧ L.nm = some g.nm := fun s J i tr e e1 e2 g hg => by
    rcases emit_tags (R := R) (ω := ω) s J i tr with z | z <;> rw [e, z, e1] at hg
    · exact oldT g hg
    · rcases List.mem_append.1 hg with hg | hg
      · obtain ⟨b1, b2, b3, b4, b5⟩ := newTags_spec hg
        refine ⟨J, tr.length, by rw [e, emit_join, b1, e2], ?_⟩
        rw [e, emit_tr, b1, upd_eq, List.take_length]
        exact ⟨Nat.le_refl _, b2, b3, b4, b5⟩
      · exact oldT g hg
  cases c with
  | idle => exact h
  | peek => exact h
  | drop => exact ⟨h.nil, h.hon, h.len, h.took, h.tag⟩
  | «show» => exact ⟨h.nil, h.hon, h.len, h.took, h.tag⟩
  | join i J p1 p2 e =>
    refine ⟨fun j x => ?_, fun j J' x => ?_, fun j => ?_, fun j J' k y x hy => ?_, newT _ J i [] rfl rfl (upd_eq _ _ _)⟩
    · rw [emit_join] at x; rw [emit_tr]; simp only [E2E.upd] at x ⊢; split
      · rfl
      · rename_i z; rw [if_neg z] at x; exact h.nil j x
    · rw [emit_join] at x; simp only [E2E.upd] at x; split at x
      · rename_i z; rw [z]; exact ⟨p1, p2⟩
      · exact h.hon j J' x
    · rw [emit_tr]; simp only [E2E.upd]; split
      · exact Nat.zero_le _
      · exact h.len j
    · rw [emit_join] at x; have hy' := hy; rw [emit_tr] at hy'; simp only [E2E.upd] at x hy'
      by_cases z : j = i
      · rw [if_pos z] at hy'; cases hy'
      · rw [if_neg z] at x hy'; exact oldR j J' k y x hy'
  | take i y J e hd hl f1 f2 f3 f4 =>
    refine ⟨fun j x => ?_, fun j J' x => h.hon j J' (by rwa [emit_join] at x), fun j => ?_, fun j J' k z x hy => ?_,
      newT _ J i _ rfl rfl e⟩
    · rw [emit_join] at x; rw [emit_tr, upd_ne' _ _ (by rintro rfl; rw [e] at x; cases x)]; exact h.nil j x
    · rw [emit_tr]; simp only [E2E.upd]; split
      · rename_i z; rw [z, List.length_append]; exact hl
      · exact h.len j
    · rw [emit_join] at x; have hy' := hy; rw [emit_tr] at hy'; simp only [E2E.upd] at hy'
      by_cases w : j = i
      · subst w; rw [if_pos rfl] at hy'
        by_cases hk : k < (t.tr j).length
        · rw [List.getElem?_append_left hk] at hy'; exact oldR j J' k z x hy'
        · have hk' : k = (t.tr j).length := by have := (List.getElem?_eq_some_iff.1 hy').1; simp at this; omega
          subst hk'; simp only [List.getElem?_concat_length, Option.some.injEq] at hy'; subst hy'
          rw [e] at x; cases x
          rw [take_prefix (le.tr j) (Nat.le_refl _), List.take_length]
          exact ⟨f1, f2, falseTags_mono le.tags f3, f4⟩
      · rw [if_neg w] at hy'; exact oldR j J' k z x hy'

theorem inv_st (R : Par) (ω : Om) (h : Skel.Hist RunIn RunOut) : Inv R ω ((mach R).st ω h) := by
  induction h with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ x => (nomatch x), fun _ => Nat.zero_le _, fun _ _ _ _ x => (nomatch x), fun _ x => (nomatch x)⟩
  | cons x h ih => exact ih.step x.1
theorem st_le (R : Par) (ω : Om) (l h : Skel.Hist RunIn RunOut) : Le ((mach R).st ω h) ((mach R).st ω (l ++ h)) := by
  induction l with
  | nil => exact .refl _
  | cons x l ih => exact ih.trans (step_le (inv_st R ω (l ++ h)) ω x.1)

theorem disclose_frozen {x : RunIn} {v : View} (e : (R.step ω t x).1 = .disclose v) {u : RunSt} (le : Le (R.step ω t x).2 u) :
    ∃ i J, x = .fin i ∧ t.join i = some J ∧ u.tr i = t.tr i ∧ (t.tr i).length < R.k + 6 := by
  have c := step_case R ω t x
  generalize R.step ω t x = r at c le e
  cases c with
  | «show» i J a b => exact ⟨i, J, rfl, a, (le.dead i (upd_eq _ _ _) (by simp [a])).2, b⟩
  | idle => cases e
  | peek => cases e
  | drop _ _ _ z => rcases z with rfl | ⟨_, rfl⟩ <;> cases e
  | join => unfold Par.emit at e; split at e <;> cases e
  | take => unfold Par.emit at e; split at e <;> cases e

theorem step_len (R : Par) (ω : Om) (t : RunSt) (x : RunIn) (j : Id) :
    ((R.step ω t x).2.tr j).length ≤ (t.tr j).length + 1 := by
  have c := step_case R ω t x
  generalize R.step ω t x = r at c
  cases c with
  | idle => exact Nat.le_succ _
  | peek => exact Nat.le_succ _
  | drop => exact Nat.le_succ _
  | «show» => exact Nat.le_succ _
  | join i => rw [emit_tr]; simp only [E2E.upd]; split; simp; exact Nat.le_succ _
  | take i => rw [emit_tr]; simp only [E2E.upd]; split; (rename_i z; simp [z]); exact Nat.le_succ _

end E2E.PE
