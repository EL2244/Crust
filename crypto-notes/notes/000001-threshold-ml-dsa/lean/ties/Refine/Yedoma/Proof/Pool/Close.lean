import Refine.Yedoma.Proof.Pool.Finds
/-! # An attempt closes, and the form of the loops that take items out -/
namespace Refine.Yedoma.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust yedoma Classical Pool
variable {α : Type}

/-- release on the first k items. -/
noncomputable def releaseTo (p : State → Prop) (k : ℕ) (l : List (Held α)) : List (Held α) :=
  l.mapIdx fun j x => if j < k ∧ p x.state then { x with state := .free } else x
theorem releaseTo_zero (p : State → Prop) (l : List (Held α)) : releaseTo p 0 l = l := by
  refine List.ext_getElem? fun j => ?_
  simp [releaseTo]
theorem releaseTo_all (p : State → Prop) (l : List (Held α)) : releaseTo p l.length l = release p l := by
  refine List.ext_getElem (by simp [releaseTo, release]) fun j h _ => ?_
  simp only [releaseTo, List.length_mapIdx] at h
  simp [releaseTo, release, h]
theorem releaseTo_at (p : State → Prop) (l : List (Held α)) (k : ℕ) : (releaseTo p k l)[k]? = l[k]? := by simp [releaseTo]
theorem releaseTo_succ (p : State → Prop) {l : List (Held α)} {k : ℕ} {x : Held α} (h : l[k]? = some x) :
    releaseTo p (k + 1) l = if p x.state then (releaseTo p k l).set k { x with state := .free } else releaseTo p k l := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 h
  refine List.ext_getElem (by split <;> simp [releaseTo]) fun j h _ => ?_
  by_cases e : j = k
  · subst e; split <;> simp_all [releaseTo]
  · have : j ≤ k ↔ j < k := by omega
    split <;> simp [releaseTo, this, Ne.symm e]

/-- The loop that frees the parts in the state s. -/
theorem free_loop (s : pool.State) (body : Span × alloc.vec.Vec (pool.Held items.Part) → Result (ControlFlow _ _))
    (hb : ∀ it v, body (it, v) = do
      let (o, iter1) ← nextOf it
      match o with
      | none => ok (done v)
      | some i =>
        let h ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (pool.Held items.Part)) v i
        let b ← pool.State.Insts.CoreCmpPartialEqState.eq h.state s
        if b then
          let (h1, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (pool.Held items.Part)) v i
          ok (cont (iter1, back { h1 with state := pool.State.Free }))
        else ok (cont (iter1, v))) (v : alloc.vec.Vec (pool.Held items.Part)) :
    loop body (⟨0#usize, v.len⟩, v) ⦃ r => r.val.map (Held.of Part.of) = release (· = State.of s) (v.val.map (.of .of)) ⦄ := by
  refine index_loop _ (fun k w => w.val.map (Held.of Part.of) = releaseTo (· = State.of s) k (v.val.map (.of .of))) _ _ _ _ (by simp)
    (releaseTo_zero ..).symm ?_ ?_
  · intro i it it' w hi e h
    have hi : i.val < v.val.length := by simpa using hi
    have hw : i.val < w.val.length := by have := congrArg List.length h; simp [releaseTo] at this; omega
    have at' : (v.val.map (Held.of Part.of))[i.val]? = some (Held.of Part.of w.val[i.val]) := by
      rw [← releaseTo_at (· = State.of s), ← h]; simp [hw]
    simp only [hb, e, bind_tc_ok, releaseTo_succ _ at']
    step as ⟨a, ha⟩
    obtain rfl : a = w.val[i.val] := by simp [ha]
    rw [state_eq, bind_tc_ok]
    by_cases c : State.of w.val[i.val].state = State.of s
    · simp only [c, decide_true, if_true]
      step as ⟨a, back, ha, hback⟩
      obtain rfl : a = w.val[i.val] := by simp [ha]
      simp [hback, Held.of, c, ← h, List.map_set]
    · simp [c, Held.of, h]
  · intro it it' w e h
    simp only [hb, e, bind_tc_ok]
    simpa [← releaseTo_all] using h

theorem unbind_spec (x : pool.Pool) (a : items.Name) :
    pool.Pool.unbind x a ⦃ r => Pool.of r = { Pool.of x with parts := release (· = .bound (.of a)) (Pool.of x).parts } ⦄ := by
  unfold pool.Pool.unbind pool.Pool.unbind_loop
  refine spec_bind (free_loop (.Bound a) _ (fun _ _ => rfl) _) fun v hv => ?_
  simp [Pool.of, hv]
theorem free_locked_spec (x : pool.Pool) :
    pool.Pool.free_locked x ⦃ r => Pool.of r = { Pool.of x with parts := release (· = .locked) (Pool.of x).parts } ⦄ := by
  unfold pool.Pool.free_locked pool.Pool.free_locked_loop
  refine spec_bind (free_loop .Locked _ (fun _ _ => rfl) _) fun v hv => ?_
  simp [Pool.of, hv]

theorem close_spec (x : pool.Pool) (i : Usize) (h : i.val < x.attempts.val.length) : pool.Pool.close x i ⦃ r =>
    Pool.of r = (Pool.of x).closed (swapOut (Pool.of x).attempts i.val) [Attempt.of x.attempts.val[i.val]] ⦄ := by
  unfold pool.Pool.close
  step with swap_remove_spec as ⟨g, v, hg, hv⟩
  refine spec_mono (unbind_spec _ _) fun r hr => ?_
  rw [hr]
  simp [Pool.of, closed, hv, swapOut_map, hg, Attempt.of]

theorem close_holder_spec (x : pool.Pool) (s : pool.State) :
    pool.Pool.close_holder x s ⦃ r => Pool.of r = (Pool.of x).unhook (.of s) ⦄ := by
  unfold pool.Pool.close_holder
  rw [state_eq, bind_tc_ok]
  cases s with
  | Bound a =>
    simp only [State.of, reduceCtorEq, decide_false, Bool.or_false, pool.Pool.close_named, unhook]
    step with pool_attempt_spec as ⟨o, ho⟩
    cases o with
    | none => simp [place_none ho]
    | some i =>
      have e := place_some ho rfl
      have hi : i.val < x.attempts.val.length := by simpa [Pool.of] using lastWith_lt e
      refine spec_mono (close_spec _ _ hi) fun r hr => ?_
      rw [hr, e]; simp [Pool.of, hi]
  | _ => simp [State.of, unhook, Pool.of]

theorem unhook_length (P : Pool) (s : State) : (P.unhook s).parts.length = P.parts.length := by
  cases s <;> simp only [unhook]
  cases P.attempt _ <;> simp [closed, release]

/-- A loop that looks at place i of a list with len x items, and takes the item out or goes on. F k i is what is left to do. -/
theorem sweep_loop {T : Type} (body : pool.Pool × Usize → Result (ControlFlow (pool.Pool × Usize) T)) (len : pool.Pool → ℕ)
    (F : ℕ → ℕ → Pool → Pool) (out : T → Pool) (x : pool.Pool)
    (hs : ∀ x (i : Usize) k, len x = i.val + (k + 1) →
      body (x, i) ⦃ r => ∃ x' i', r = cont (x', i') ∧ len x' = i'.val + k ∧ F k i'.val (.of x') = F (k + 1) i.val (.of x) ⦄)
    (hd : ∀ x (i : Usize), len x = i.val → body (x, i) ⦃ r => ∃ y, r = done y ∧ out y = F 0 i.val (.of x) ⦄) :
    loop body (x, 0#usize) ⦃ y => out y = F (len x) 0 (.of x) ⦄ := by
  refine loop.spec_decr_nat (fun s => len s.1 - s.2.val)
    (fun s => s.2.val ≤ len s.1 ∧ F (len s.1 - s.2.val) s.2.val (.of s.1) = F (len x) 0 (.of x)) _ _ _ ?_ ⟨by simp, by simp⟩
  rintro ⟨y, i⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  rcases Nat.eq_or_lt_of_le h1 with e | e
  · refine spec_mono (hd y i e.symm) ?_
    rintro _ ⟨z, rfl, hz⟩
    rw [← e, Nat.sub_self] at h2
    exact hz.trans h2
  · refine spec_mono (hs y i (len y - i.val - 1) (by omega)) ?_
    rintro _ ⟨y', i', rfl, h3, h4⟩
    refine ⟨⟨by dsimp only; omega, ?_⟩, by dsimp only; omega⟩
    dsimp only
    rw [show len y' - i'.val = len y - i.val - 1 by omega, h4, show len y - i.val - 1 + 1 = len y - i.val by omega, h2]
end Refine.Yedoma.Proof
