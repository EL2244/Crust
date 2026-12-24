import Moulin.Proof.Majority.Roster.FlatPlan
noncomputable section
namespace MoulinUnaided.Whole.Marking
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
variable {G : Setup} {β γ : Type} {gs : Gates G} {s : Bool} {r r' k : ℕ} {g : Passed G}

section
variable {l : List β} {side : β → Bool} {f : β → Option γ}
theorem length_filterMap_side (h : ∀ a ∈ l, (f a).isSome ↔ side a = s) : (l.filterMap f).length = (l.map side).count s := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h1 := h a (by simp); have h2 := ih fun b hb => h b (by simp [hb])
    cases e : f a <;> simp_all
theorem split_at {c : ℕ} {a : β} (e : l[c]? = some a) : ∃ l₁ l₂, l = l₁ ++ a :: l₂ ∧ l₁.length = c := by
  obtain ⟨hc, rfl⟩ := List.getElem?_eq_some_iff.1 e
  exact ⟨l.take c, l.drop (c + 1), by simp, by simp; omega⟩
theorem rank_split (l₁ l₂ : List Bool) (s : Bool) : rank (l₁ ++ s :: l₂) l₁.length = l₁.count s := by simp [rank]
theorem getElem?_rank (h : ∀ a ∈ l, (f a).isSome ↔ side a = s) {c : ℕ} {a : β} (e : l[c]? = some a) (ha : side a = s) :
    (l.filterMap f)[rank (l.map side) c]? = f a := by
  obtain ⟨l₁, l₂, rfl, rfl⟩ := split_at e
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 ((h a (by simp)).2 ha)
  have := rank_split (l₁.map side) (l₂.map side) (side a)
  rw [List.length_map] at this
  rw [List.map_append, List.map_cons, this, ha, ← length_filterMap_side fun b hb => h b (by simp [hb])]
  simp [hb]
theorem set_rank (h : ∀ a ∈ l, (f a).isSome ↔ side a = s) {c : ℕ} {a b : β} {b' : γ} (e : l[c]? = some a) (ha : side a = s)
    (hb : f b = some b') : (l.set c b).filterMap f = (l.filterMap f).set (rank (l.map side) c) b' := by
  obtain ⟨l₁, l₂, rfl, rfl⟩ := split_at e
  obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.1 ((h a (by simp)).2 ha)
  have := rank_split (l₁.map side) (l₂.map side) (side a)
  rw [List.length_map] at this
  rw [List.map_append, List.map_cons, this, ha, ← length_filterMap_side fun b hb => h b (by simp [hb])]
  simp [hb, ha']
theorem set_other {c : ℕ} {a b : β} (e : l[c]? = some a) (ha : f a = none) (hb : f b = none) : (l.set c b).filterMap f = l.filterMap f := by
  obtain ⟨l₁, l₂, rfl, rfl⟩ := split_at e
  simp [ha, hb]
theorem rank_past {l : List Bool} {c : ℕ} (h : l.length ≤ c) : rank l c = l.count false := by
  simp [rank, List.take_of_length_le h, List.getElem?_eq_none h]
end

theorem Gates.count_eq : gs.count s = (gs.map (·.side)).count s := by
  simp only [Gates.count, List.count, List.countP_map, Function.comp_def]; congr
theorem Gates.side_of (e : gs[r]? = some g) : gs.side r = g.side := by simp [Gates.side, e]
theorem Gates.side_past (h : gs.length ≤ r) : gs.side r = false := by simp [Gates.side, List.getElem?_eq_none h]
theorem Gates.rank_past (h : gs.length ≤ r) : gs.rank r = gs.count false := by
  rw [Gates.rank, Marking.rank_past (by simpa using h), Gates.count_eq]
theorem Gates.pick_iff : gs.pick s r = some r' ↔ r < gs.length ∧ gs.side r = s ∧ r' = gs.rank r := by
  by_cases h : r < gs.length
  · simp [Gates.pick, Gates.side, h, Option.filter_some, eq_comm]
  · simp [Gates.pick, h]
theorem Gates.pick_isSome : (gs.pick s r).isSome ↔ r < gs.length ∧ gs.side r = s := by
  simp [Option.isSome_iff_exists, Gates.pick_iff]
theorem Gates.pick_side (h : r < gs.length) : gs.pick (gs.side r) r = some (gs.rank r) := Gates.pick_iff.2 ⟨h, rfl, rfl⟩
theorem Gates.pick_other (h : gs.side r ≠ s) : gs.pick s r = none := by
  rw [← Option.not_isSome_iff_eq_none, Gates.pick_isSome]; exact fun e => h e.2
theorem Gates.getElem?_pick {l : List β} (hl : l.length = gs.length) (f : β × ℕ → γ) (h : gs.pick s r = some r') :
    (l.zipIdx.filterMap fun y => (gs.pick s y.2).map fun _ => f y)[r']? = l[r]?.map fun a => f (a, r) := by
  obtain ⟨h1, h2, rfl⟩ := Gates.pick_iff.1 h
  have e : l.zipIdx.map (fun y => gs.side y.2) = gs.map (·.side) :=
    List.ext_getElem (by simp [hl]) fun i a b => by simp at a b ⊢; simp [Gates.side, b]
  have := getElem?_rank (l := l.zipIdx) (side := fun y => gs.side y.2) (f := fun y => (gs.pick s y.2).map fun _ => f y) (s := s)
    (fun a ha => by have := List.snd_lt_of_mem_zipIdx ha; simp [Gates.pick_isSome]; omega) (c := r) (a := (l[r], r))
    (by simp [hl, h1]) h2
  rw [e] at this
  rw [Gates.rank, this, h, List.getElem?_eq_getElem (hl ▸ h1)]; rfl
theorem Gates.length_pick {l : List β} (hl : l.length = gs.length) (f : β × ℕ → γ) :
    (l.zipIdx.filterMap fun y => (gs.pick s y.2).map fun _ => f y).length = gs.count s := by
  have e : l.zipIdx.map (fun y => gs.side y.2) = gs.map (·.side) :=
    List.ext_getElem (by simp [hl]) fun i a b => by simp at a b ⊢; simp [Gates.side, b]
  rw [length_filterMap_side (side := fun y => gs.side y.2) (s := s)
    (fun a ha => by have := List.snd_lt_of_mem_zipIdx ha; simp [Gates.pick_isSome]; omega), e, Gates.count_eq]
theorem Gates.pick_read (h : gs.pick s r = some r') : (gs.zipIdx.filterMap fun y => (gs.pick s y.2).map fun _ => y.2)[r']? = some r := by
  rw [Gates.getElem?_pick rfl (·.2) h, List.getElem?_eq_getElem (Gates.pick_iff.1 h).1]; rfl
theorem Gates.pick_lt (h : gs.pick s r = some r') : r' < gs.count s :=
  Gates.length_pick (s := s) (l := gs) rfl (·.2) ▸ (List.getElem?_eq_some_iff.1 (Gates.pick_read h)).1
theorem Gates.pick_inj {r₁ r₂ : ℕ} (h₁ : gs.pick s r₁ = some k) (h₂ : gs.pick s r₂ = some k) : r₁ = r₂ :=
  Option.some.inj ((Gates.pick_read h₁).symm.trans (Gates.pick_read h₂))
theorem Gates.side_append (h : r < gs.length) : Gates.side (gs ++ [g]) r = gs.side r := by simp [Gates.side, List.getElem?_append_left, h]
theorem Gates.rank_append (h : r < gs.length) : Gates.rank (gs ++ [g]) r = gs.rank r := by
  simp [Gates.rank, Marking.rank, h, List.take_append_of_le_length, h.le]
theorem Gates.pick_append (h : r < gs.length) : Gates.pick (gs ++ [g]) s r = gs.pick s r := by
  simp [Gates.pick, List.getElem?_append_left h, Gates.rank_append h]
theorem Gates.rank_last : Gates.rank (gs ++ [g]) gs.length = gs.count g.side := by
  simp [Gates.rank, Marking.rank, Gates.count_eq]
theorem Gates.pick_last : Gates.pick (gs ++ [g]) s gs.length = if g.side = s then some (gs.count s) else none := by
  split_ifs with h <;> simp [Gates.pick, h, Gates.rank_last, Option.filter_some]
theorem Gates.count_append : Gates.count (gs ++ [g]) s = gs.count s + if g.side = s then 1 else 0 := by
  simp [Gates.count, List.countP_cons]
theorem Gates.record_append {y : StoredShare} (h : y.run < gs.length) : Gates.record (gs ++ [g]) y = gs.record y := by
  simp [Gates.record, List.getElem?_append_left h, Gates.rank_append h]
theorem Gates.Wrote.lt {y : StoredShare} (h : gs.Wrote y) : y.run < gs.length :=
  let ⟨_, e, _⟩ := h; (List.getElem?_eq_some_iff.1 e).1
theorem Gates.Wrote.append {y : StoredShare} (h : gs.Wrote y) : Gates.Wrote (gs ++ [g]) y :=
  let ⟨a, e, k⟩ := h; ⟨a, by rw [Option.mem_def, List.getElem?_append_left h.lt]; exact e, k⟩
theorem Gates.record_of {y : StoredShare} (e : gs[y.run]? = some g) (h : g.key = y.of) : (gs.record y).of = g.own := by
  simp [Gates.record, e, h]
theorem Gates.record_inj {y y' : StoredShare} (h : (gs.pick s y.run).isSome) (h' : (gs.pick s y'.run).isSome) (e : gs.record y = gs.record y') :
    y = y' := by
  obtain ⟨a, b⟩ := Gates.pick_isSome.1 h
  obtain ⟨a', b'⟩ := Gates.pick_isSome.1 h'
  have e₁ : y.run = y'.run := Gates.pick_inj (Gates.pick_iff.2 ⟨a, b, rfl⟩) (Gates.pick_iff.2 ⟨a', b', congrArg StoredShare.run e⟩)
  cases y; cases y'
  simp only [Gates.record, StoredShare.mk.injEq] at e e₁ a ⊢
  subst e₁
  simp only [List.getElem?_eq_getElem a, Option.elim] at e
  refine ⟨rfl, ?_, e.2.2⟩
  have := e.2.1
  split_ifs at this <;> omega
theorem recOf_invFun (y : StoredShare) : recOf (invFun recOf y) = y := invFun_eq ((exists_surjective_nat StoredShare).choose_spec y)
theorem recOf_number (m : Marks G) (no : ℕ) : recOf (m.number no) = m.gs.record (recOf no) := recOf_invFun _
end MoulinUnaided.Whole.Marking
