import Model.Ideal
import Model.Fun
namespace E2E.PR
open Lean.Grind MM Fields Classical
attribute [local irreducible] Par.send Par.out Par.test Par.Form view

theorem upd_self {α β : Type} [DecidableEq α] (g : α → β) (a : α) (b : β) : upd g a b a = b := by simp [upd]
theorem upd_ne {α β : Type} [DecidableEq α] (g : α → β) {a x : α} (b : β) (h : x ≠ a) : upd g a b x = g x := by simp [upd, h]

structure Acc (R : Par) (ω : Om) (tags : List Tag) (J : Join) (i : Id) (tr : List Reply) (x : Reply) : Prop where
  form : R.Form i tr.length x
  own : R.Own ω J i tr x
  auth : R.falseTags tags J i tr x = []
  test : R.test (tr.map (·.com)) x.com

inductive Case (R : Par) (ω : Om) (s : RunSt) : RunIn → RunOut × RunSt → Prop
  | idle (x) : Case R ω s x (.quiet, s)
  | drop (i x) : Case R ω s (.reply i x) (.quiet, { s with dead := upd s.dead i true })
  | join (i J) : i ∈ R.places → R.C i = false → s.join i = none →
      Case R ω s (.join i J) (R.emit ω { s with join := upd s.join i (some J) } J i [])
  | acc (i x J) : s.join i = some J → (s.tr i).length < R.stop i → Acc R ω s.tags J i (s.tr i) x →
      Case R ω s (.reply i x) (R.emit ω s J i (s.tr i ++ [x]))
  | peek (i J) : i ∈ R.places → R.C i = false → Case R ω s (.peek i J) (.msg (R.send (view R.C ω i J) .nil i []), s)

variable {R : Par} {ω : Om}

theorem step_case (hk : R.kind = .reshare) (s : RunSt) (x : RunIn) : Case R ω s x (R.step ω s x) := by
  have hb : ¬ R.kind = .batch := by rw [hk]; decide
  cases x with
  | join i J =>
    simp only [Par.step]; split
    · rename_i h; exact .join i J h.1 h.2.1 (by simpa using h.2.2)
    · exact .idle _
  | peek i J =>
    simp only [Par.step]; split
    · rename_i h; exact .peek i J h.1 h.2
    · exact .idle _
  | fin i =>
    simp only [Par.step]; split
    · exact .idle _
    · rw [if_neg (fun h => hb h.1)]; exact .idle _
  | reply i x =>
    simp only [Par.step]; split
    · exact .idle _
    · rename_i J hJ
      split
      · exact .idle _
      · rename_i h1
        split
        · exact .drop i x
        · rename_i h2
          have h2 := Classical.not_not.1 h2
          split
          · exact .drop i x
          · rename_i h3
            split
            · rename_i h4; exact .acc i x J hJ (Nat.lt_of_not_le fun c => h1 (.inr c)) ⟨h2.1, h2.2, h3, h4⟩
            · exact .drop i x

theorem emit_join (s : RunSt) (J i tr) : (R.emit ω s J i tr).2.join = s.join := by unfold Par.emit; dsimp only; split <;> rfl
theorem emit_tr (s : RunSt) (J i tr) : (R.emit ω s J i tr).2.tr = upd s.tr i tr := by unfold Par.emit; dsimp only; split <;> rfl
theorem emit_tags (s : RunSt) (J i tr) {g : Tag} (h : g ∈ (R.emit ω s J i tr).2.tags) :
    g ∈ s.tags ∨ g ∈ R.newTags J i tr (R.send (view R.C ω i J) J.key i tr) := by
  unfold Par.emit at h; dsimp only at h; split at h
  · exact .inl h
  · exact (List.mem_append.1 h).symm
theorem emit_sub (s : RunSt) (J i tr) : s.tags ⊆ (R.emit ω s J i tr).2.tags := by
  unfold Par.emit; dsimp only; split
  · exact fun _ h => h
  · exact List.subset_append_right _ _

theorem newTags_spec {J : Join} {i : Id} {tr : List Reply} {m : Msg} {g : Tag} (h : g ∈ R.newTags J i tr m) :
    g.i = i ∧ J.link g.j = true ∧ g.cs = tr.map (·.com) ∧ g.x = m.ent := by
  unfold Par.newTags at h; split at h
  · split at h
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
      have := (List.mem_filter.1 hj).2
      simp only [decide_eq_true_eq] at this
      exact ⟨rfl, this.2, rfl, rfl⟩
    · cases h
  · cases h

theorem falseTags_mono {tags tags' : List Tag} (hs : tags ⊆ tags') {J i tr x} (h : R.falseTags tags J i tr x = []) :
    R.falseTags tags' J i tr x = [] := by
  unfold Par.falseTags at h ⊢; split
  · rename_i nm snd rcv ln e
    rw [e] at h; dsimp only at h
    split
    · rename_i hi
      rw [if_pos hi, List.filter_eq_nil_iff] at h
      rw [List.filter_eq_nil_iff]
      intro j hj hn
      simp only [decide_eq_true_eq] at hn
      refine h j hj (decide_eq_true ⟨hn.1, fun hv => hn.2 ⟨hv.1, hv.2.imp id fun c => ⟨c.1, hs c.2⟩⟩⟩)
    · rfl
  · rfl
theorem Acc.mono {tags tags' : List Tag} (hs : tags ⊆ tags') {J i tr x} (h : Acc R ω tags J i tr x) : Acc R ω tags' J i tr x :=
  ⟨h.form, h.own, falseTags_mono hs h.auth, h.test⟩
theorem Acc.tag {tags : List Tag} {J i tr x} (h : Acc R ω tags J i tr x) {nm snd rcv ln}
    (e : R.lst tr.length = some ⟨some nm, snd, rcv, ln⟩) (hi : i ∈ rcv) {j : Id} (hj : j ∈ snd) (hne : j ≠ i) (hc : R.C j = false) :
    J.link j = true ∧ (⟨nm, j, i, tr.map (·.com), x.com.ents j⟩ : Tag) ∈ tags := by
  have ha := h.auth
  unfold Par.falseTags at ha; rw [e] at ha; dsimp only at ha
  rw [if_pos hi, List.filter_eq_nil_iff] at ha
  have hv : R.Valid tags J i tr x nm j := Classical.byContradiction fun hn => ha j hj (decide_eq_true ⟨hne, hn⟩)
  rcases hv.2 with c | c
  · rw [hc] at c; cases c
  · exact c

structure Inv (R : Par) (ω : Om) (t : RunSt) : Prop where
  jn : ∀ i J, t.join i = some J → i ∈ R.places ∧ R.C i = false
  nj : ∀ i, t.join i = none → t.tr i = []
  len : ∀ i, (t.tr i).length ≤ R.stop i
  tg : ∀ g ∈ t.tags, ∃ J tr rest, t.join g.i = some J ∧ J.link g.j = true ∧ t.tr g.i = tr ++ rest ∧ g.cs = tr.map (·.com) ∧
    g.x = (R.send (view R.C ω g.i J) J.key g.i tr).ent
  acc : ∀ i J tr x rest, t.join i = some J → t.tr i = tr ++ x :: rest → Acc R ω t.tags J i tr x

structure Grows (t T : RunSt) : Prop where
  jn : ∀ i J, t.join i = some J → T.join i = some J
  tr : ∀ i, ∃ rest, T.tr i = t.tr i ++ rest
theorem Grows.refl (t : RunSt) : Grows t t := ⟨fun _ _ h => h, fun _ => ⟨[], by simp⟩⟩
theorem Grows.trans {a b c : RunSt} (h : Grows a b) (h' : Grows b c) : Grows a c :=
  ⟨fun i J e => h'.jn i J (h.jn i J e), fun i => by
    obtain ⟨r, e⟩ := h.tr i; obtain ⟨r', e'⟩ := h'.tr i; exact ⟨r ++ r', by rw [e', e, List.append_assoc]⟩⟩
theorem Grows.len {t T : RunSt} (h : Grows t T) (i : Id) : (t.tr i).length ≤ (T.tr i).length := by
  obtain ⟨r, e⟩ := h.tr i; rw [e, List.length_append]; omega

theorem inv_init : Inv R ω .init :=
  ⟨fun _ _ h => (nomatch h), fun _ _ => rfl, fun _ => Nat.zero_le _, fun _ h => (nomatch h),
   fun _ _ _ _ _ h => (nomatch h)⟩

theorem Case.ext {s x r} (h : Case R ω s x r) (hI : Inv R ω s) : Grows s r.2 := by
  cases h with
  | idle => exact .refl _
  | peek => exact .refl _
  | drop => exact ⟨fun _ _ h => h, fun _ => ⟨[], by simp⟩⟩
  | join i J _ _ hn =>
    refine ⟨fun j J' e => ?_, fun j => ?_⟩
    · rw [emit_join]; show upd s.join i (some J) j = _
      rw [upd_ne _ _ (fun c => by subst c; rw [hn] at e; cases e), e]
    · rw [emit_tr]; by_cases c : j = i
      · subst c; rw [upd_self, hI.nj _ hn]; exact ⟨[], rfl⟩
      · rw [upd_ne _ _ c]; exact ⟨[], by simp⟩
  | acc i x J =>
    refine ⟨fun j J' e => by rw [emit_join]; exact e, fun j => ?_⟩
    rw [emit_tr]; by_cases c : j = i
    · subst c; rw [upd_self]; exact ⟨[x], rfl⟩
    · rw [upd_ne _ _ c]; exact ⟨[], by simp⟩

theorem emit_tg {s s' : RunSt} (hI : Inv R ω s) {J i tr} (ht : s'.tags = s.tags) (hJ : s'.join i = some J)
    (hE : Grows s (R.emit ω s' J i tr).2) : ∀ g ∈ (R.emit ω s' J i tr).2.tags, ∃ J' tr' rest,
      (R.emit ω s' J i tr).2.join g.i = some J' ∧ J'.link g.j = true ∧ (R.emit ω s' J i tr).2.tr g.i = tr' ++ rest ∧
      g.cs = tr'.map (·.com) ∧ g.x = (R.send (view R.C ω g.i J') J'.key g.i tr').ent := by
  intro g hg
  rcases emit_tags _ _ _ _ hg with h | h
  · obtain ⟨J', tr', rest, a, b, c, d, e⟩ := hI.tg g (ht ▸ h)
    obtain ⟨r, hr⟩ := hE.tr g.i
    exact ⟨J', tr', rest ++ r, hE.jn _ _ a, b, by rw [hr, c, List.append_assoc], d, e⟩
  · obtain ⟨a, b, c, d⟩ := newTags_spec h
    exact ⟨J, tr, [], by rw [emit_join, a, hJ], b, by rw [emit_tr, a, upd_self]; simp, c, by rw [d, a]⟩

theorem Case.inv {s x r} (h : Case R ω s x r) (hI : Inv R ω s) : Inv R ω r.2 := by
  have hE := h.ext hI
  cases h with
  | idle => exact hI
  | peek => exact hI
  | drop => exact ⟨hI.jn, hI.nj, hI.len, hI.tg, hI.acc⟩
  | join i J h1 h2 hn =>
    refine ⟨fun j J' e => ?_, fun j e => ?_, fun j => ?_, emit_tg hI rfl (upd_self _ _ _) hE, fun j J' tr y rest e e' => ?_⟩
    · rw [emit_join] at e; by_cases c : j = i
      · subst c; exact ⟨h1, h2⟩
      · exact hI.jn j J' (by rw [← e]; exact (upd_ne _ _ c).symm)
    · rw [emit_join] at e; rw [emit_tr]; by_cases c : j = i
      · subst c; exact upd_self _ _ _
      · rw [upd_ne _ _ c]; exact hI.nj j (by rw [← e]; exact (upd_ne _ _ c).symm)
    · rw [emit_tr]; by_cases c : j = i
      · subst c; rw [upd_self]; exact Nat.zero_le _
      · rw [upd_ne _ _ c]; exact hI.len j
    · rw [emit_join] at e; rw [emit_tr] at e'; by_cases c : j = i
      · subst c; rw [upd_self] at e'; simp at e'
      · rw [upd_ne _ _ c] at e'
        exact (hI.acc j J' tr y rest (by rw [← e]; exact (upd_ne _ _ c).symm) e').mono
          (emit_sub { s with join := upd s.join i (some J) } _ _ _)
  | acc i x J hJ hl ha =>
    refine ⟨fun j J' e => hI.jn j J' (by rwa [emit_join] at e), fun j e => ?_, fun j => ?_, emit_tg hI rfl hJ hE,
      fun j J' tr y rest e e' => ?_⟩
    · rw [emit_join] at e; rw [emit_tr, upd_ne _ _ (fun c => by subst c; rw [hJ] at e; cases e)]; exact hI.nj j e
    · rw [emit_tr]; by_cases c : j = i
      · subst c; rw [upd_self, List.length_append]; exact hl
      · rw [upd_ne _ _ c]; exact hI.len j
    · rw [emit_join] at e; rw [emit_tr] at e'; by_cases c : j = i
      · subst c; rw [upd_self] at e'
        rw [hJ] at e; cases e
        rcases List.eq_nil_or_concat rest with rfl | ⟨rest', z, rfl⟩
        · obtain ⟨e1, e2⟩ := List.append_inj' e' rfl
          cases e2; rw [← e1]; exact ha.mono (emit_sub _ _ _ _)
        · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at e'
          exact (hI.acc j J tr y rest' hJ (List.append_inj' e' rfl).1).mono (emit_sub _ _ _ _)
      · rw [upd_ne _ _ c] at e'; exact (hI.acc j J' tr y rest e e').mono (emit_sub _ _ _ _)

theorem Inv.peer {t : RunSt} (hI : Inv R ω t) {i J tr x rest} (hJ : t.join i = some J) (ht : t.tr i = tr ++ x :: rest)
    {nm snd rcv ln} (e : R.lst tr.length = some ⟨some nm, snd, rcv, ln⟩) (hi : i ∈ rcv) {j : Id} (hj : j ∈ snd)
    (hc : R.C j = false) : ∃ J' tr' rest', t.join j = some J' ∧ t.tr j = tr' ++ rest' ∧ tr'.map (·.com) = tr.map (·.com) ∧
      x.com.ents j = (R.send (view R.C ω j J') J'.key j tr').ent ∧ (j ≠ i → J.link j = true ∧ J'.link i = true) := by
  have ha := hI.acc i J tr x rest hJ ht
  by_cases c : j = i
  · subst c; exact ⟨J, tr, x :: rest, hJ, ht, rfl, ha.own _ e hj, fun h => absurd rfl h⟩
  · obtain ⟨h1, h2⟩ := ha.tag e hi hj c hc
    obtain ⟨J', tr', rest', a, b, c', d, e'⟩ := hI.tg _ h2
    exact ⟨J', tr', rest', a, c', d.symm, e', fun _ => ⟨h1, b⟩⟩

theorem cut {α : Type} (l : List α) {n : Nat} (h : n < l.length) : ∃ tr x rest, l = tr ++ x :: rest ∧ tr.length = n :=
  ⟨l.take n, l[n], l.drop (n + 1), by rw [← List.drop_eq_getElem_cons h, List.take_append_drop], by simp; omega⟩

end E2E.PR
