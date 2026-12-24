import MoulinTables.Proof.Wire.Locks.Defs

/-! # Views: counts of positions, the view before, and prefixes -/
noncomputable section
namespace MoulinTables.Wire.Locks
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} {R : Rings p} {u v w : View p} {i k n : ℕ}

/-- The number of masked positions. -/
def total (v : View p) : ℕ := (v.steps.map (·.2)).sum
@[simp] theorem before_list (v : View p) : (before v).list = v.list := by unfold before; split_ifs <;> rfl
@[simp] theorem before_steps (v : View p) : (before v).steps = v.steps.dropLast := by
  unfold before; split_ifs with h
  · rcases e : v.steps with _ | ⟨a, _ | _⟩ <;> simp_all
  · rfl
theorem before_toss (h : (before v).steps ≠ []) : (before v).toss = v.toss := by
  unfold before at h ⊢; split_ifs at h ⊢
  · exact absurd rfl h
  · rfl
@[simp] theorem total_before (v : View p) : total (before v) = done v := by simp [total, done]
@[simp] theorem done_before (v : View p) : done (before v) = sent v := by simp [done, sent]
@[simp] theorem position_before (v : View p) (i : ℕ) : position (before v) i = position v i := by simp [position]
theorem released_iff : Released v i ↔ Masked (before v) i := by
  rw [Released, Masked, done_before]; exact and_congr_right fun _ => by rw [← total_before]; rfl
theorem sum_dropLast_le (l : List (List Fp × ℕ)) : (l.dropLast.map (·.2)).sum ≤ (l.map (·.2)).sum :=
  List.Sublist.sum_le_sum ((List.dropLast_sublist l).map _) fun _ _ => Nat.zero_le _
theorem done_le_total (v : View p) : done v ≤ total v := sum_dropLast_le _
theorem sent_le_done (v : View p) : sent v ≤ done v := sum_dropLast_le _
theorem steps_of_total (h : 0 < total v) : v.steps ≠ [] := fun e => by simp [total, e] at h
theorem labelOf_step (h : v.steps ≠ []) : labelOf v = .step v := if_neg h
theorem labelOf_before (h : 0 < done v) : labelOf (before v) = .step (before v) := labelOf_step (steps_of_total (by simpa using h))
theorem length_before (h : v.steps ≠ []) : (before v).steps.length < v.steps.length := by
  have := List.length_pos_iff.2 h
  simp only [before_steps, List.length_dropLast]; omega

/-- `w` is an earlier view on the way to `v`, or `v` itself. -/
structure Ext (w v : View p) : Prop where (list : w.list = v.list) (toss : w.toss = v.toss) (steps : w.steps <+: v.steps) (ne : w.steps ≠ [])
theorem Ext.refl (h : v.steps ≠ []) : Ext v v := ⟨rfl, rfl, List.prefix_rfl, h⟩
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
theorem Ext.position (a : Ext w v) (i : ℕ) : position w i = position v i := by simp only [Wire.position, a.list]
theorem Ext.kitOf (a : Ext w v) (i : ℕ) : kitOf w i = kitOf v i := by simp only [Locks.kitOf, a.position]
theorem Ext.reported (a : Ext w v) (h : k < (w.steps.flatMap (·.1)).length) : reported w k = reported v k := by
  obtain ⟨t, ht⟩ := a.steps
  simp only [Wire.reported, ← ht, List.flatMap_append, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem Ext.total_le (a : Ext w v) : total w ≤ total v := List.Sublist.sum_le_sum (a.steps.sublist.map _) fun _ _ => Nat.zero_le _
/-- Induction along the views before. -/
theorem views_ind {P : View p → Prop} (h : ∀ v, (v.steps ≠ [] → P (before v)) → P v) (v : View p) : P v := by
  induction e : v.steps.length using Nat.strong_induction_on generalizing v with
  | _ n ih => exact h v fun z => ih _ (e ▸ length_before z) _ rfl
theorem Ext.done_le (a : Ext w v) : done w ≤ done v := by
  rcases a.cases with rfl | b
  · rfl
  · exact (done_le_total w).trans (b.total_le.trans_eq (total_before v))
/-- Each position before `done v` was released on the way. -/
theorem exists_released (h : k < done v) : ∃ w, Ext w v ∧ Released w k := by
  induction v using views_ind with
  | h v ih =>
    have ne : v.steps ≠ [] := steps_of_total (by have := done_le_total v; omega)
    by_cases s : sent v ≤ k
    · exact ⟨v, .refl ne, s, h⟩
    · obtain ⟨w, a, r⟩ := ih ne (by rw [done_before]; omega)
      exact ⟨w, a.trans (.before (steps_of_total (by rw [total_before]; omega))), r⟩
theorem starts_append (s : ℕ) (l : List ℕ) (m : ℕ) : starts s (l ++ [m]) = starts s l ++ if m = 0 then [] else [s + l.sum] := by
  induction l generalizing s with
  | nil => simp [starts]
  | cons a l ih => simp [starts, ih, add_assoc]
theorem firsts_eq (v : View p) : firsts v = firsts (before v) ++ if sent v < done v then [sent v] else [] := by
  rcases List.eq_nil_or_concat v.steps.dropLast with e | ⟨l, a, e⟩
  · simp [firsts, sent, done, e, starts]
  · have s : sent v = (l.map (·.2)).sum := by simp [sent, e]
    have d : done v = (l.map (·.2)).sum + a.2 := by simp [done, e]
    rw [s, d, firsts, firsts, before_steps, e, List.concat_eq_append, List.dropLast_concat, List.map_append, List.map_singleton, starts_append]
    by_cases z : a.2 = 0 <;> simp [z, Nat.pos_iff_ne_zero]
/-- The first positions of groups are those of the views on the way that release. -/
theorem mem_firsts : n ∈ firsts v ↔ ∃ w, Ext w v ∧ sent w < done w ∧ sent w = n := by
  induction v using views_ind with
  | h v ih =>
    by_cases ne : v.steps = []
    · simp only [firsts, ne, List.dropLast_nil, List.map_nil, starts, List.not_mem_nil, false_iff]
      exact fun ⟨w, a, _⟩ => a.ne (List.prefix_nil.1 (ne ▸ a.steps))
    rw [firsts_eq, List.mem_append, ih ne]
    refine ⟨fun h => h.elim (fun ⟨w, a, b⟩ => ⟨w, a.trans (.before fun z => a.ne (List.prefix_nil.1 (z ▸ a.steps))), b⟩) fun h => ?_,
      fun ⟨w, a, b, c⟩ => a.cases.elim (fun e => .inr ?_) fun a => .inl ⟨w, a, b, c⟩⟩
    · split_ifs at h with z
      · exact ⟨v, .refl ne, z, (List.mem_singleton.1 h).symm⟩
      · cases h
    · subst e; simp [b, c.symm]
/-- Two prefixes that release one position are equal. -/
theorem Ext.same (a : Ext u v) (b : Ext w v) (r : Released u k) (r' : Released w k) : u = w := by
  have key {u w : View p} (e : Ext u w) (r : Released u k) (r' : Released w k) : u = w := e.cases.elim id fun c => by
    have := c.done_le; rw [done_before] at this; exact absurd r.2 (by have := r'.1; omega)
  rcases List.prefix_or_prefix_of_prefix a.steps b.steps with h | h
  · exact key ⟨a.list.trans b.list.symm, a.toss.trans b.toss.symm, h, a.ne⟩ r r'
  · exact (key ⟨b.list.trans a.list.symm, b.toss.trans a.toss.symm, h, b.ne⟩ r' r).symm
/-- The kits of a list are distinct. -/
theorem kit_inj (nd : v.list.items.Nodup) (hi : i < v.list.positions.length) (hk : k < v.list.positions.length)
    (e : (position v i).kit = (position v k).kit) : i = k := by
  have : (v.list.positions.map (·.kit)).Nodup := by
    rw [Listing.items] at nd
    generalize v.list.positions = l at nd
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons, List.mem_flatMap, List.map_cons, List.mem_map] at nd ⊢
      exact ⟨fun ⟨y, hy, e⟩ => nd.2.1 ⟨y, hy, by simp [e]⟩, ih nd.2.2⟩
  simp only [position, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hk, Option.getD_some] at e
  exact (List.Nodup.getElem_inj_iff this (hi := by simpa using hi) (hj := by simpa using hk)).1 (by simpa using e)

end MoulinTables.Wire.Locks
