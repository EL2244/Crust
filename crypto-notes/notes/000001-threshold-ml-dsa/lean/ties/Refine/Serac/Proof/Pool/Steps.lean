import Refine.Serac.Proof.Rules.Base
import Refine.NunatakCores.Proof.Pool.Base
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust serac Refine.SeedEngine Classical
open Refine.NunatakCores (Ident Stand out)
open Refine.NunatakCores.Pool (index_eq index_mut_eq slice_index_eq swap_eq push_eq out_map out_length succ_eq bytes_eq)

namespace Pool
theorem nameId_inj {a b : order.Name} : nameId a = nameId b ↔ a = b := by
  obtain ⟨a, i⟩ := a; obtain ⟨b, j⟩ := b
  simp only [nameId, Prod.mk.injEq, bytes_eq, order.Name.mk.injEq, UScalar.eq_equiv]
theorem stand_inj {a b : pool.State} : stand a = stand b ↔ a = b := by
  cases a <;> cases b <;> simp only [stand, reduceCtorEq, Stand.bound.injEq, Prod.mk.injEq, bytes_eq, pool.State.Bound.injEq, UScalar.eq_equiv]
theorem name_eq (a b : order.Name) : order.Name.Insts.CoreCmpPartialEqName.eq a b = ok (decide (nameId a = nameId b)) := by
  obtain ⟨a, i⟩ := a; obtain ⟨b, j⟩ := b
  simp only [order.Name.Insts.CoreCmpPartialEqName.eq, array_eq, bind_tc_ok, nameId_inj, order.Name.mk.injEq]
  by_cases h : a = b <;> simp [h]
theorem state_eq (a b : pool.State) : pool.State.Insts.CoreCmpPartialEqState.eq a b = ok (decide (stand a = stand b)) := by
  rw [show decide (stand a = stand b) = decide (a = b) from decide_eq_decide.2 stand_inj]
  cases a <;> cases b <;> simp [pool.State.Insts.CoreCmpPartialEqState.eq, read_discriminant, pool.State.read_discriminant, array_eq]
  rename_i a i b j
  by_cases h : a = b <;> simp [h, lift]
theorem state_ne (a b : pool.State) : core.cmp.PartialEq.ne.trait_default pool.State.Insts.CoreCmpPartialEqState a b =
    ok (!decide (stand a = stand b)) := ne_of_eq _ (state_eq a b)
theorem holds_eq (L : view.Limits) (r : U64) : view.Limits.holds L r = ok true := rfl
theorem sets_ok : ∃ r, rule.SETS = ok r := by
  unfold rule.SETS; exact (spec_imp_exists (U64.ShiftLeft_IScalar_spec _ _ (by simp) (by simp))).imp fun _ h => h.1
theorem stage_ok : ∃ r, rule.STAGE = ok r := by
  unfold rule.STAGE; exact (spec_imp_exists (U64.ShiftLeft_IScalar_spec _ _ (by simp) (by simp))).imp fun _ h => h.1
theorem lock_ok : ∃ r, rule.LOCK = ok r := by
  unfold rule.LOCK; exact (spec_imp_exists (U64.ShiftLeft_IScalar_spec _ _ (by simp) (by simp))).imp fun _ h => h.1
theorem drop_ok : ∃ r, rule.DROP_AT_FAIL = ok r := by
  unfold rule.DROP_AT_FAIL; exact (spec_imp_exists (U64.ShiftLeft_IScalar_spec _ _ (by simp) (by simp))).imp fun _ h => h.1
theorem void_ok : ∃ r, rule.VOID = ok r := by
  unfold rule.VOID; exact (spec_imp_exists (U64.ShiftLeft_IScalar_spec _ _ (by simp) (by simp))).imp fun _ h => h.1
/-- The first eight bytes of a digest, and their test against a string. -/
theorem head_eq (a : Array U8 64#usize) (start : Slice U8) : ∃ s, core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeToUsizeSlice U8)) a ⟨8#usize⟩ = ok s ∧ (s.val = start.val ↔ (bytes a.val).take 8 = bytes start.val) := by
  obtain ⟨s, es, h1, -⟩ := spec_imp_exists (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨8#usize⟩ a.to_slice (by simp))
  refine ⟨s, by rw [Array.index_SliceIndexRangeToUsizeSlice]; exact es, ?_⟩
  rw [← bytes_take, bytes_inj, h1]; simp [List.slice]
theorem whole_iff (k : Usize) : k = pool.WHOLE ↔ k.val = 65535 := by unfold pool.WHOLE; scalar_tac

variable {φ : Type} (ρ : pool.Flight → φ)

@[simp] theorem items_length (p : pool.Pool) : (memory ρ p).items.length = p.items.val.length := by simp [memory]
@[simp] theorem attempts_length (p : pool.Pool) : (memory ρ p).attempts.length = p.attempts.val.length := by simp [memory]
theorem item_at (p : pool.Pool) {i : ℕ} (h : i < p.items.val.length) : (memory ρ p).items[i]? = some (keptOf p.items.val[i]) := by
  simp [memory, List.getElem?_eq_getElem h]
theorem attempt_at (p : pool.Pool) {i : ℕ} (h : i < p.attempts.val.length) :
    (memory ρ p).attempts[i]? = some (openedOf ρ p.attempts.val[i]) := by simp [memory, List.getElem?_eq_getElem h]
@[simp] theorem kits_length (p : pool.Pool) : (memory ρ p).kits.length = p.kits.val.length := by simp [memory]
@[simp] theorem pools_length (p : pool.Pool) : (memory ρ p).pools.length = p.pools.val.length := by simp [memory]
theorem kit_at (p : pool.Pool) {i : ℕ} (h : i < p.kits.val.length) :
    (memory ρ p).kits[i]? = some (nameId p.kits.val[i].1, p.kits.val[i].2) := by simp [memory, List.getElem?_eq_getElem h]
theorem pool_at (p : pool.Pool) {i : ℕ} (h : i < p.pools.val.length) : (memory ρ p).pools[i]? =
    some (bytes p.pools.val[i].1.val, p.pools.val[i].2.1.val, p.pools.val[i].2.2) := by simp [memory, List.getElem?_eq_getElem h]
theorem find_lt {m : Memory φ} {x i} (h : m.find x = some i) : i < m.items.length := lastOf_lt h
theorem pool_lt {m : Memory φ} {x i} (h : m.pool x = some i) : i < m.pools.length := lastOf_lt h
theorem kit_lt {m : Memory φ} {s k i} (h : m.kit s k = some i) : i < m.kits.length := (List.findIdx?_eq_some_iff_getElem.1 h).1
theorem attempt_lt {m : Memory φ} {s k i} (h : m.attempt s k = some i) : i < m.attempts.length :=
  (List.findIdx?_eq_some_iff_getElem.1 h).1

theorem find_spec (p : pool.Pool) (x : order.Name) : pool.Pool.find p x ⦃ r => r.map (·.val) = (memory ρ p).find (nameId x) ⦄ := by
  unfold pool.Pool.find pool.Pool.find_loop
  refine index_loop _ (fun k (o : Option Usize) => o.map (·.val) =
    ((List.range k).filter fun i => ∃ h ∈ (memory ρ p).items[i]?, h.id = nameId x).getLast?) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e ho
    have hi : i.val < p.items.val.length := by simpa using hi
    simp only [pool.Pool.find_loop.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hi, name_eq, List.range_succ, List.filter_append]
    by_cases c : nameId p.items.val[i.val].«name» = nameId x
    · simp [c, item_at ρ p hi, keptOf]
    · simp [c, item_at ρ p hi, keptOf, ho]
  · intro it it' o e ho
    simp only [pool.Pool.find_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact ⟨_, rfl, by simpa [Memory.find, lastOf] using ho⟩

theorem pool_spec (p : pool.Pool) (g : Array U8 64#usize) : pool.Pool.pool p g ⦃ r => r.map (·.val) = (memory ρ p).pool (bytes g.val) ⦄ := by
  unfold pool.Pool.pool pool.Pool.pool_loop
  refine index_loop _ (fun k (o : Option Usize) => o.map (·.val) =
    ((List.range k).filter fun i => ∃ h ∈ (memory ρ p).pools[i]?, h.1 = bytes g.val).getLast?) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e ho
    have hi : i.val < p.pools.val.length := by simpa using hi
    have ei := pool_at ρ p hi
    simp only [pool.Pool.pool_loop.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hi, List.range_succ, List.filter_append]
    generalize p.pools.val[i.val] = y at ei
    obtain ⟨a, b, c⟩ := y
    simp only [uncurry_apply_pair, array_eq, bind_tc_ok]
    by_cases c : a = g
    · simp [c, ei]
    · have d : ¬ a.val = g.val := fun h => c (Aeneas.Std.Array.ext _ _ h)
      simp [c, d, ei, ho]
  · intro it it' o e ho
    simp only [pool.Pool.pool_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact ⟨_, rfl, by simpa [Memory.pool, lastOf] using ho⟩

theorem kit_spec (p : pool.Pool) (start : Slice U8) (k : Usize) :
    pool.Pool.kit p start k ⦃ r => r.map (·.val) = (memory ρ p).kit (bytes start.val) k.val ⦄ := by
  unfold pool.Pool.kit pool.Pool.kit_loop
  refine index_loop _ (fun n (o : Option Usize) => o.map (·.val) =
    ((memory ρ p).kits.take n).findIdx? fun x => x.1.2 = k.val ∧ x.1.1.take 8 = bytes start.val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e ho
    have hi : i.val < p.kits.val.length := by simpa using hi
    have hi' : i.val < (memory ρ p).kits.length := by simpa using hi
    have ea : (memory ρ p).kits[i.val] = (nameId p.kits.val[i.val].1, p.kits.val[i.val].2) := by simp [memory]
    have hl : ((memory ρ p).kits.take i.val).length = i.val := by simp; omega
    simp only [pool.Pool.kit_loop.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hi, List.take_succ_eq_append_getElem hi',
      List.findIdx?_append, ← ho, ea, hl, core.option.Option.is_none]
    generalize p.kits.val[i.val] = y
    obtain ⟨n, κ⟩ := y
    cases o with
    | some j => simp
    | none =>
      obtain ⟨s, es, h2⟩ := head_eq n.batch start
      simp only [Option.isNone_none, if_true, Option.map_none, Option.none_or, uncurry_apply_pair, es, bind_tc_ok, slice_eq]
      by_cases c : n.index = k
      · by_cases d : s.val = start.val
        · simp [d, h2.1 d, c, nameId]
        · simp [d, mt h2.2 d, c, nameId]
      · have : ¬ n.index.val = k.val := fun h => c (by scalar_tac)
        simp [c, this, nameId]
  · intro it it' o e ho
    simp only [pool.Pool.kit_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact ⟨_, rfl, by rw [ho, Memory.kit, List.take_of_length_le (by simp)]⟩

theorem attempt_spec (p : pool.Pool) (start : Slice U8) (k : Usize) (hs : start.val.length ≤ 64) :
    pool.Pool.attempt p start k ⦃ r => r.map (·.val) = (memory ρ p).attempt (bytes start.val) k.val ⦄ := by
  unfold pool.Pool.attempt pool.Pool.attempt_loop
  refine index_loop _ (fun n (o : Option Usize) => o.map (·.val) =
    ((memory ρ p).attempts.take n).findIdx? fun a => a.key.2 = k.val ∧ bytes start.val <+: a.key.1) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e ho
    have hi : i.val < p.attempts.val.length := by simpa using hi
    have hi' : i.val < (memory ρ p).attempts.length := by simpa using hi
    have ea : (memory ρ p).attempts[i.val] = openedOf ρ p.attempts.val[i.val] := by simp [memory]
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
        · simp [d, h2.1 d, c, openedOf]
        · simp [d, mt h2.2 d, openedOf]
      · have : ¬ p.attempts.val[i.val].k.val = k.val := fun h => c (by scalar_tac)
        simp [c, this, openedOf]
  · intro it it' o e ho
    simp only [pool.Pool.attempt_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact ⟨_, rfl, by rw [ho, Memory.attempt, List.take_of_length_le (by simp)]⟩

/-- One turn of a loop that frees the items in the state s. -/
theorem free_turn (s : pool.State) (v0 v : alloc.vec.Vec pool.Held) (i : Usize) (hi : i.val < v0.val.length)
    (h : v.val.map keptOf = (v0.val.map keptOf).mapIdx fun j x => if j < i.val then Kept.freed (stand s) x else x) :
    ∃ hv : i.val < v.val.length, ∀ w : alloc.vec.Vec pool.Held,
      (stand v.val[i.val].state = stand s ∧ w = v.set i { v.val[i.val] with state := .Free } ∨ ¬ stand v.val[i.val].state = stand s ∧ w = v) →
      w.val.map keptOf = (v0.val.map keptOf).mapIdx fun j x => if j < i.val + 1 then Kept.freed (stand s) x else x := by
  have hl : v.val.length = v0.val.length := by simpa using congrArg List.length h
  have hv : i.val < v.val.length := by omega
  refine ⟨hv, fun w hw => ?_⟩
  have e : w.val.map keptOf = (v.val.map keptOf).set i.val (Kept.freed (stand s) (keptOf v.val[i.val])) := by
    rcases hw with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · rw [alloc.vec.Vec.set_val_eq, List.map_set, Kept.freed, if_pos (show (keptOf _).state = _ from c)]; rfl
    · rw [Kept.freed, if_neg (show ¬ (keptOf _).state = _ from c), ← List.map_set, List.set_getElem_self]
  have ai : keptOf v.val[i.val] = keptOf v0.val[i.val] := by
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
      r.val.map keptOf = (v.val.map keptOf).map (Kept.freed (.bound (bytes gone.batch.val, gone.k.val))) ⦄ := by
  unfold pool.Pool.close_loop
  refine index_loop _ (fun k (w : alloc.vec.Vec pool.Held) => w.val.map keptOf =
    (v.val.map keptOf).mapIdx fun j x => if j < k then Kept.freed (stand (.Bound gone.batch gone.k)) x else x) _ _ _ _ (by simp)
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
  simp only [memory, hv, hw, out_map, openedOf]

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

theorem bound_spec (p : pool.Pool) (i part : Usize) (hi : i.val < p.attempts.val.length)
    (hp : ∀ a ∈ (memory ρ p).attempts[i.val]?, part.val < a.names.length) : pool.Pool.bound p i part ⦃ r =>
      Matches (fun j x => j.val = x) r (orElse .Used ((memory ρ p).bound i.val part.val)) ⦄ := by
  have hp : part.val < p.attempts.val[i.val].names.val.length := by simpa [openedOf] using hp _ (attempt_at ρ p hi)
  unfold pool.Pool.bound
  obtain ⟨o, eo, ho⟩ := spec_imp_exists (find_spec ρ p p.attempts.val[i.val].names.val[part.val])
  have en : (openedOf ρ p.attempts.val[i.val]).names[part.val]? = some (nameId p.attempts.val[i.val].names.val[part.val]) := by
    simp [openedOf, List.getElem?_eq_getElem hp]
  simp only [index_eq _ _ hi, index_eq _ _ hp, bind_tc_ok, eo, Memory.bound, attempt_at ρ p hi, en, Option.bind_eq_bind, Option.bind_some, ← ho]
  cases o with
  | none => simp [orElse, Matches]
  | some j =>
    have hj : j.val < p.items.val.length := by simpa using find_lt ho.symm
    simp only [index_eq _ _ hj, bind_tc_ok, state_eq, Option.map_some, Option.filter_some, item_at ρ p hj]
    by_cases c : stand p.items.val[j.val].state = .bound (openedOf ρ p.attempts.val[i.val]).key
    · have c' : stand p.items.val[j.val].state = stand (.Bound p.attempts.val[i.val].batch p.attempts.val[i.val].k) := c
      rw [if_pos (decide_eq_true c'), if_pos (decide_eq_true ⟨_, rfl, c⟩)]
      simp [orElse, Matches]
    · have c' : ¬ stand p.items.val[j.val].state = stand (.Bound p.attempts.val[i.val].batch p.attempts.val[i.val].k) := c
      simp [c', keptOf, c, orElse, Matches]
end Pool

end Refine.Serac.Proof
