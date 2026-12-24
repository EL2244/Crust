import Refine.NunatakCores.Proof.Pool.Base
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust nunatak_cores Refine.SeedEngine Classical

namespace Pool
variable {φ : Type} (ρ : pool.Flight → φ)

@[simp] theorem items_length (p : pool.Pool) : (memory ρ p).items.length = p.items.val.length := by simp [memory]
@[simp] theorem attempts_length (p : pool.Pool) : (memory ρ p).attempts.length = p.attempts.val.length := by simp [memory]
theorem item_at (p : pool.Pool) {i : ℕ} (h : i < p.items.val.length) : (memory ρ p).items[i]? = some (kept p.items.val[i]) := by
  simp [memory, List.getElem?_eq_getElem h]
theorem attempt_at (p : pool.Pool) {i : ℕ} (h : i < p.attempts.val.length) :
    (memory ρ p).attempts[i]? = some (opened ρ p.attempts.val[i]) := by simp [memory, List.getElem?_eq_getElem h]
theorem find_lt {m : Memory φ} {x i} (h : m.find x = some i) : i < m.items.length := by
  have := List.mem_of_getLast? h
  simp only [List.mem_filter, List.mem_range] at this
  exact this.1
theorem attempt_lt {m : Memory φ} {s k i} (h : m.attempt s k = some i) : i < m.attempts.length :=
  (List.findIdx?_eq_some_iff_getElem.1 h).1

theorem find_spec (p : pool.Pool) (x : items.Name) : pool.Pool.find p x ⦃ r => r.map (·.val) = (memory ρ p).find (nameId x) ⦄ := by
  unfold pool.Pool.find pool.Pool.find_loop
  refine index_loop _ (fun k (o : Option Usize) => o.map (·.val) =
    ((List.range k).filter fun i => ∃ h ∈ (memory ρ p).items[i]?, h.id = nameId x).getLast?) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e ho
    have hi : i.val < p.items.val.length := by simpa using hi
    simp only [pool.Pool.find_loop.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hi, name_eq, List.range_succ, List.filter_append]
    by_cases c : nameId p.items.val[i.val].«name» = nameId x
    · simp [c, item_at ρ p hi, kept]
    · simp [c, item_at ρ p hi, kept, ho]
  · intro it it' o e ho
    simp only [pool.Pool.find_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact ⟨_, rfl, by simpa [Memory.find] using ho⟩

theorem attempt_spec (p : pool.Pool) (start : Slice U8) (k : Usize) (hs : start.val.length ≤ 64) :
    pool.Pool.attempt p start k ⦃ r => r.map (·.val) = (memory ρ p).attempt (bytes start.val) k.val ⦄ := by
  unfold pool.Pool.attempt pool.Pool.attempt_loop
  refine index_loop _ (fun n (o : Option Usize) => o.map (·.val) =
    ((memory ρ p).attempts.take n).findIdx? fun a => a.key.2 = k.val ∧ bytes start.val <+: a.key.1) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e ho
    have hi : i.val < p.attempts.val.length := by simpa using hi
    have hi' : i.val < (memory ρ p).attempts.length := by simpa using hi
    have ea : (memory ρ p).attempts[i.val] = opened ρ p.attempts.val[i.val] := by simp [memory]
    have hl : ((memory ρ p).attempts.take i.val).length = i.val := by simp; omega
    simp only [pool.Pool.attempt_loop.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hi, List.take_succ_eq_append_getElem hi', List.findIdx?_append,
      ← ho, ea, hl, core.option.Option.is_none]
    cases o with
    | some j => simp
    | none =>
      simp only [Option.isNone_none, if_true, Option.map_none, Option.none_or]
      by_cases c : p.attempts.val[i.val].k = k
      · rw [if_pos c, Array.index_SliceIndexRangeToUsizeSlice]
        obtain ⟨s, es, h1, -⟩ := spec_imp_exists (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨Slice.len start⟩
          p.attempts.val[i.val].batch.to_slice (by simpa using hs))
        have h2 : s.val = start.val ↔ bytes start.val <+: bytes p.attempts.val[i.val].batch.val := by
          rw [List.prefix_iff_eq_take, ← bytes_take, bytes_inj, h1, eq_comm]; simp [List.slice]
        simp only [es, bind_tc_ok, slice_eq]
        by_cases d : s.val = start.val
        · simp [d, h2.1 d, c, opened]
        · simp [d, mt h2.2 d, opened]
      · have : ¬ p.attempts.val[i.val].k.val = k.val := fun h => c (by scalar_tac)
        simp [c, this, opened]
  · intro it it' o e ho
    simp only [pool.Pool.attempt_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact ⟨_, rfl, by rw [ho, Memory.attempt, List.take_of_length_le (by simp)]⟩

/-- One turn of a loop that frees the items in the state s. -/
theorem free_turn (s : pool.State) (v0 v : alloc.vec.Vec pool.Held) (i : Usize) (hi : i.val < v0.val.length)
    (h : v.val.map kept = (v0.val.map kept).mapIdx fun j x => if j < i.val then Kept.freed (stand s) x else x) :
    ∃ hv : i.val < v.val.length, ∀ w : alloc.vec.Vec pool.Held,
      (stand v.val[i.val].state = stand s ∧ w = v.set i { v.val[i.val] with state := .Free } ∨ ¬ stand v.val[i.val].state = stand s ∧ w = v) →
      w.val.map kept = (v0.val.map kept).mapIdx fun j x => if j < i.val + 1 then Kept.freed (stand s) x else x := by
  have hl : v.val.length = v0.val.length := by simpa using congrArg List.length h
  have hv : i.val < v.val.length := by omega
  refine ⟨hv, fun w hw => ?_⟩
  have e : w.val.map kept = (v.val.map kept).set i.val (Kept.freed (stand s) (kept v.val[i.val])) := by
    rcases hw with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · rw [alloc.vec.Vec.set_val_eq, List.map_set, Kept.freed, if_pos (show (kept _).state = _ from c)]; rfl
    · rw [Kept.freed, if_neg (show ¬ (kept _).state = _ from c), ← List.map_set, List.set_getElem_self]
  have ai : kept v.val[i.val] = kept v0.val[i.val] := by
    have := List.getElem_of_eq h (i := i.val) (by simpa using hv)
    rw [List.getElem_map] at this
    simpa using this
  rw [e, ai, h]
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  by_cases c : i.val = j
  · subst c; simp
  · have e' : j < i.val + 1 ↔ j < i.val := by omega
    rw [List.getElem_set_ne c, List.getElem_mapIdx, List.getElem_mapIdx]; simp only [e']
theorem free_end (s : Stand) (l : List Kept) : (l.mapIdx fun j x => if j < l.length then Kept.freed s x else x) = l.map (Kept.freed s) :=
  List.ext_getElem (by simp) fun j h1 h2 => by simp at h1; simp [h1]

theorem close_loop_spec (v : alloc.vec.Vec pool.Held) (gone : pool.Open) :
    pool.Pool.close_loop ⟨0#usize, alloc.vec.Vec.len v⟩ v gone ⦃ r =>
      r.val.map kept = (v.val.map kept).map (Kept.freed (.bound (bytes gone.batch.val, gone.k.val))) ⦄ := by
  unfold pool.Pool.close_loop
  refine index_loop _ (fun k (w : alloc.vec.Vec pool.Held) => w.val.map kept =
    (v.val.map kept).mapIdx fun j x => if j < k then Kept.freed (stand (.Bound gone.batch gone.k)) x else x) _ _ _ _ (by simp)
    (List.ext_getElem (by simp) (by simp)) ?_ ?_
  · intro i it it' w hi e hw
    obtain ⟨hv, h⟩ := free_turn _ v w i (by simpa using hi) hw
    simp only [pool.Pool.close_loop.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hv, index_mut_eq _ _ hv, state_eq]
    by_cases c : stand w.val[i.val].state = stand (.Bound gone.batch gone.k)
    · simp only [c, decide_true, if_true, spec_ok]; exact ⟨_, rfl, h _ (.inl ⟨c, rfl⟩)⟩
    · simp only [c, decide_false, Bool.false_eq_true, if_false, spec_ok]; exact ⟨_, rfl, h _ (.inr ⟨c, rfl⟩)⟩
  · intro it it' w e hw
    simp only [pool.Pool.close_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact ⟨_, rfl, by rw [hw, ← free_end]; simp [stand]⟩

theorem close_spec (p : pool.Pool) (i : Usize) (hi : i.val < p.attempts.val.length) :
    pool.Pool.close p i ⦃ r => memory ρ r = (memory ρ p).close i.val ⦄ := by
  unfold pool.Pool.close
  obtain ⟨w, e, hw⟩ := swap_eq Global p.attempts i hi
  obtain ⟨v, ev, hv⟩ := spec_imp_exists (close_loop_spec p.items p.attempts.val[i.val])
  simp only [e, bind_tc_ok, uncurry_apply_pair, ev, spec_ok, Memory.close, attempt_at ρ p hi, Option.elim]
  simp only [memory, hv, hw, out_map, opened]

theorem close_holder_spec (p : pool.Pool) (s : pool.State) :
    pool.Pool.close_holder p s ⦃ r => memory ρ r = (memory ρ p).closeHolder (stand s) ⦄ := by
  unfold pool.Pool.close_holder
  cases s with
  | Free => simp [stand, Memory.closeHolder]
  | Locked => simp [stand, Memory.closeHolder]
  | Bound b k =>
    obtain ⟨o, eo, ho⟩ := spec_imp_exists (attempt_spec ρ p b.to_slice k (by simp))
    simp only [lift, bind_tc_ok, eo, stand, Memory.closeHolder]
    rw [to_slice_val] at ho
    rw [← ho]
    cases o with
    | none => simp
    | some i => exact close_spec ρ p i (by simpa using attempt_lt ho.symm)

theorem erase_eq (p : pool.Pool) (w : alloc.vec.Vec pool.Held) (i : ℕ) (hw : w.val = out p.items.val i) :
    memory ρ { p with items := w } = (memory ρ p).erase i := by simp only [memory, Memory.erase, hw, out_map]
theorem put_eq (p : pool.Pool) (i : Usize) (hi : i.val < p.items.val.length) (s : pool.State) :
    memory ρ { p with items := p.items.set i { p.items.val[i.val] with state := s } } = (memory ρ p).put i.val (stand s) := by
  simp only [memory, Memory.put, alloc.vec.Vec.set_val_eq, List.map_set]
  congr 1
  rw [List.modify_eq_set_getElem? , List.getElem?_map, List.getElem?_eq_getElem hi]
  rfl

theorem drop_item_spec (p : pool.Pool) (i : Usize) (hi : i.val < p.items.val.length) :
    pool.Pool.drop_item p i ⦃ r => memory ρ r = (memory ρ p).drop i.val ⦄ := by
  unfold pool.Pool.drop_item
  obtain ⟨w, e, hw⟩ := swap_eq Global p.items i hi
  simp only [e, bind_tc_ok, uncurry_apply_pair, Memory.drop, item_at ρ p hi, Option.elim, ← erase_eq ρ p w _ hw]
  exact close_holder_spec ρ _ _

theorem clear_spec (p : pool.Pool) : pool.Pool.clear p ⦃ r => memory ρ r = ⟨[], []⟩ ⦄ := by
  simp [pool.Pool.clear, alloc.vec.Vec.clear, memory]

theorem spend_spec (p : pool.Pool) (i part : Usize) (hi : i.val < p.attempts.val.length)
    (hp : ∀ a ∈ (memory ρ p).attempts[i.val]?, part.val < a.names.length) : pool.Pool.spend p i part ⦃ r p' =>
      Matches (fun h x => (kept h, memory ρ p') = x) r (orElse .Used ((memory ρ p).spend i.val part.val)) ∧ (r = .Err .Used → p' = p) ⦄ := by
  have hp : part.val < p.attempts.val[i.val].names.val.length := by simpa [opened] using hp _ (attempt_at ρ p hi)
  unfold pool.Pool.spend
  obtain ⟨o, eo, ho⟩ := spec_imp_exists (find_spec ρ p p.attempts.val[i.val].names.val[part.val])
  have en : (opened ρ p.attempts.val[i.val]).names[part.val]? = some (nameId p.attempts.val[i.val].names.val[part.val]) := by
    simp [opened, List.getElem?_eq_getElem hp]
  simp only [index_eq _ _ hi, index_eq _ _ hp, bind_tc_ok, eo, Memory.spend, attempt_at ρ p hi, en, Option.bind_eq_bind, Option.bind_some, ← ho]
  cases o with
  | none => simp [orElse, Matches]
  | some j =>
    have hj : j.val < p.items.val.length := by simpa using find_lt ho.symm
    obtain ⟨w, e, hw⟩ := swap_eq Global p.items j hj
    simp only [index_eq _ _ hj, bind_tc_ok, state_eq, e, Option.map_some, Option.bind_some, item_at ρ p hj]
    by_cases c : stand p.items.val[j.val].state = .bound (opened ρ p.attempts.val[i.val]).key
    · have c' : stand p.items.val[j.val].state = stand (.Bound p.attempts.val[i.val].batch p.attempts.val[i.val].k) := c
      rw [if_pos (show (kept _).state = _ from c)]
      simp [c', orElse, Matches, erase_eq ρ p w _ hw]
    · have c' : ¬ stand p.items.val[j.val].state = stand (.Bound p.attempts.val[i.val].batch p.attempts.val[i.val].k) := c
      simp [c', kept, c, orElse, Matches]
end Pool

end Refine.NunatakCores
