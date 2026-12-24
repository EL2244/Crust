import MoulinTables.Proof.Two.Wire.Locks.Steps

/-! # Views: counts of positions, the view before, and prefixes -/
noncomputable section
namespace MoulinTables.Two.Wire.Locks
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} {R : Rings p} {u v w : View p} {i k n : ℕ}

@[simp] theorem before_list (v : View p) : (before v).list = v.list := by unfold before; split_ifs <;> rfl
@[simp] theorem before_steps (v : View p) : (before v).steps = v.steps.dropLast := by
  unfold before; split_ifs with h
  · rcases e : v.steps with _ | ⟨a, _ | _⟩ <;> simp_all
  · rfl
theorem before_toss (h : (before v).steps ≠ []) : (before v).toss = v.toss := by
  unfold before at h ⊢; split_ifs at h ⊢
  · exact absurd rfl h
  · rfl
@[simp] theorem sum_before (v : View p) : (before v).steps.sum = sent v := by simp [sent]
theorem sent_le (v : View p) : sent v ≤ v.steps.sum := List.Sublist.sum_le_sum (List.dropLast_sublist _) fun _ _ => Nat.zero_le _
theorem steps_of_sum (h : 0 < v.steps.sum) : v.steps ≠ [] := fun e => by simp [e] at h
theorem labelOf_step (h : v.steps ≠ []) : labelOf v = .step v := if_neg h
theorem length_before (h : v.steps ≠ []) : (before v).steps.length < v.steps.length := by
  have := List.length_pos_iff.2 h
  simp only [before_steps, List.length_dropLast]; omega

/-- `w` is an earlier view on the way to `v`, or `v` itself. -/
structure Ext (w v : View p) : Prop where (list : w.list = v.list) (toss : w.toss = v.toss) (steps : w.steps <+: v.steps) (ne : w.steps ≠ [])
theorem Ext.refl (h : v.steps ≠ []) : Ext v v := ⟨rfl, rfl, List.prefix_rfl, h⟩
theorem Ext.ne' (a : Ext w v) : v.steps ≠ [] := fun z => a.ne (List.prefix_nil.1 (z ▸ a.steps))
theorem Ext.trans (a : Ext u w) (b : Ext w v) : Ext u v := ⟨a.list.trans b.list, a.toss.trans b.toss, a.steps.trans b.steps, a.ne⟩
theorem Ext.before (h : (before v).steps ≠ []) : Ext (before v) v := ⟨before_list v, before_toss h, before_steps v ▸ List.dropLast_prefix _, h⟩
theorem view_ext (a : w.list = v.list) (b : w.toss = v.toss) (c : w.steps = v.steps) : w = v := by cases w; cases v; simp_all
theorem Ext.cases (a : Ext w v) : w = v ∨ Ext w (Wire.before v) := by
  by_cases e : w.steps = v.steps
  · exact .inl (view_ext a.list a.toss e)
  have pre : w.steps <+: v.steps.dropLast := by
    obtain ⟨t, ht⟩ := a.steps
    have : t ≠ [] := fun z => e (by simpa [z] using ht)
    exact ⟨t.dropLast, by rw [← ht, List.dropLast_append_of_ne_nil this]⟩
  have ne : (Wire.before v).steps ≠ [] := fun z => a.ne (List.prefix_nil.1 (by rw [before_steps] at z; exact z ▸ pre))
  exact .inr ⟨a.list.trans (before_list v).symm, a.toss.trans (before_toss ne).symm, before_steps v ▸ pre, a.ne⟩
theorem Ext.attemptAt (a : Ext w v) (i : ℕ) : attemptAt w i = attemptAt v i := by simp only [Wire.attemptAt, a.list]
theorem Ext.sum_le (a : Ext w v) : w.steps.sum ≤ v.steps.sum := List.Sublist.sum_le_sum a.steps.sublist fun _ _ => Nat.zero_le _
/-- Induction along the views before. -/
theorem views_ind {P : View p → Prop} (h : ∀ v, (v.steps ≠ [] → P (before v)) → P v) (v : View p) : P v := by
  induction e : v.steps.length using Nat.strong_induction_on generalizing v with
  | _ n ih => exact h v fun z => ih _ (e ▸ length_before z) _ rfl
/-- Each position of a view was released on the way. -/
theorem exists_released (h : k < v.steps.sum) : ∃ w, Ext w v ∧ Released w k := by
  induction v using views_ind with
  | h v ih =>
    have ne : v.steps ≠ [] := steps_of_sum (by omega)
    by_cases s : sent v ≤ k
    · exact ⟨v, .refl ne, s, h⟩
    · obtain ⟨w, a, r⟩ := ih ne (by rw [sum_before]; omega)
      exact ⟨w, a.trans (.before a.ne'), r⟩
/-- The first view on the way. -/
theorem exists_first (h : v.steps ≠ []) : ∃ w, Ext w v ∧ w.steps.length = 1 := by
  induction v using views_ind with
  | h v ih =>
    by_cases z : (before v).steps = []
    · refine ⟨v, .refl h, ?_⟩
      have := congrArg List.length z; have := List.length_pos_iff.2 h
      simp only [before_steps, List.length_dropLast, List.length_nil] at *; omega
    · obtain ⟨w, a, r⟩ := ih h z; exact ⟨w, a.trans (.before z), r⟩
theorem ext_same (e : Ext v w ∨ Ext w v) (r : Released v i) (r' : Released w i) : v = w := by
  have key {u w : View p} (e : Ext u w) (r : Released u i) (r' : Released w i) : u = w := e.cases.elim id fun c => by
    have := c.sum_le; rw [sum_before] at this; exact absurd r.2 (by have := r'.1; omega)
  exact e.elim (fun e => key e r r') fun e => (key e r' r).symm
theorem attempt_mem (h : i < v.list.positions.length) : ∃ x ∈ v.list.positions, x.attempt = attemptAt v i :=
  ⟨v.list.positions[i], List.getElem_mem h, by simp [attemptAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]⟩
/-- The attempts of a list are distinct. -/
theorem attempt_inj (nd : (v.list.positions.map (·.attempt)).Nodup) (hi : i < v.list.positions.length) (hk : k < v.list.positions.length)
    (e : attemptAt v i = attemptAt v k) : i = k := by
  simp only [attemptAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hk, Option.getD_some] at e
  exact (List.Nodup.getElem_inj_iff nd (hi := by simpa using hi) (hj := by simpa using hk)).1 (by simpa using e)
/-- There is exactly one member apart. -/
theorem exists_apart {C' S : Finset p.Party} (hf : #C' = p.f) (hS : p.f + 1 ≤ #S) : ∃ g, Apart C' S g := by
  have ne : (S \ C').Nonempty := card_pos.1 (by have := le_card_sdiff C' S; omega)
  exact ⟨(S \ C').min' ne, min'_mem _ ne, fun l hl => min'_le _ l hl⟩
theorem apart_unique {C' S : Finset p.Party} {g g' : p.Party} (h : Apart C' S g) (h' : Apart C' S g') : g = g' := le_antisymm (h.2 _ h'.1) (h'.2 _ h.1)
theorem star_eq {C' : Finset p.Party} {a : Name} {g : p.Party} (h : Apart C' (R.garblers a) g) (d : p.Party) : star R C' a d = g := by
  rw [star, dif_pos ⟨g, h⟩]; exact apart_unique (Exists.choose_spec (⟨g, h⟩ : ∃ g, Apart C' (R.garblers a) g)) h
theorem filter_apart {C' S : Finset p.Party} {g : p.Party} (h : Apart C' S g) : {g ∈ S | Apart C' S g} = {g} :=
  eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨(mem_sdiff.1 h.1).1, h⟩, fun _ e => apart_unique (mem_filter.1 e).2 h⟩

end MoulinTables.Two.Wire.Locks
