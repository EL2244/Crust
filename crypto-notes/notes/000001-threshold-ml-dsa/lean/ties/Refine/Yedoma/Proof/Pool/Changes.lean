import Refine.Yedoma.Proof.Pool.Close
/-! # The calls that close, drop, lock and fail -/
namespace Refine.Yedoma.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust yedoma Classical Pool
variable {α : Type}

/-- The three lists and the flag broken that a loop gives back. -/
abbrev Four := alloc.vec.Vec (pool.Held items.Part) × alloc.vec.Vec (pool.Held items.Gate) × alloc.vec.Vec pool.Attempt × Bool
def Four.pool (y : Four) : Pool := .of ⟨y.1, y.2.1, y.2.2.1, y.2.2.2⟩
theorem okay {a : α} {p : α → Prop} (h : p a) : (ok a : Result α) ⦃ p ⦄ := (spec_ok a).2 h
theorem thin_out {p : α → Prop} {l : List α} {i : ℕ} {x : α} (k : ℕ) (e : l[i]? = some x) (h : p x) :
    thin p (k + 1) i l = ((thin p k i (swapOut l i)).1, x :: (thin p k i (swapOut l i)).2) := by simp [thin, e, h]
theorem thin_on {p : α → Prop} {l : List α} {i : ℕ} {x : α} (k : ℕ) (e : l[i]? = some x) (h : ¬ p x) :
    thin p (k + 1) i l = thin p k (i + 1) l := by simp [thin, e, h]
theorem map_at {β : Type} (f : α → β) {l : List α} {i : ℕ} (h : i < l.length) : (l.map f)[i]? = some (f l[i]) := by simp [h]

/-! ## Attempts -/
noncomputable def shutFrom (gone : Attempt → Prop) (k i : ℕ) (P : Pool) : Pool :=
  P.closed (thin gone k i P.attempts).1 (thin gone k i P.attempts).2
theorem shutFrom_zero (gone i) (P : Pool) : shutFrom gone 0 i P = P := by simp [shutFrom, thin, closed, release]
theorem shutFrom_out {gone} {P : Pool} {i : ℕ} {x} (k) (e : P.attempts[i]? = some x) (h : gone x) :
    shutFrom gone k i (P.closed (swapOut P.attempts i) [x]) = shutFrom gone (k + 1) i P := by
  simp only [shutFrom, thin_out k e h, closed, release, List.map_map]
  refine pool_ext (List.map_congr_left fun y _ => ?_) rfl rfl (by simp [Bool.or_assoc])
  by_cases c : y.state = .bound x.name <;> simp [c]
/-- A loop that closes the attempts that a test marks. -/
theorem shut_loop (gone : Attempt → Prop) (test : pool.Attempt → Result Bool) (ht : ∀ a, test a ⦃ b => (b = true ↔ gone (.of a)) ⦄)
    (body : pool.Pool × Usize → Result (ControlFlow (pool.Pool × Usize) Four))
    (hb : ∀ x i, body (x, i) = if i < alloc.vec.Vec.len x.attempts then do
        let a ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Attempt) x.attempts i
        let b ← test a
        if b then do
          let y ← pool.Pool.close x i
          ok (cont (y, i))
        else do
          let j ← i + 1#usize
          ok (cont (x, j))
      else ok (done (x.parts, x.gates, x.attempts, x.broken))) (x : pool.Pool) :
    loop body (x, 0#usize) ⦃ y => y.pool = (Pool.of x).shut gone ⦄ := by
  refine spec_mono (sweep_loop body (·.attempts.val.length) (shutFrom gone) Four.pool x ?_ ?_) fun y h => by
    simpa [shutFrom, shut, without, of_attempts] using h
  · intro x i k h
    have hi : i.val < x.attempts.val.length := by omega
    rw [hb, if_pos (by scalar_tac)]
    step as ⟨a, ha⟩
    obtain rfl : a = x.attempts.val[i.val] := by simp [ha]
    step with ht as ⟨b, hb⟩
    split
    · step with close_spec as ⟨r, hr⟩
      refine ⟨_, _, rfl, ?_, hr ▸ shutFrom_out k (map_at _ hi) (hb.1 ‹_›)⟩
      have := congrArg (·.attempts.length) hr
      simp only [of_attempts, closed, List.length_map, swapOut_size (show i.val < (x.attempts.val.map Attempt.of).length by simpa)] at this
      omega
    · step as ⟨j, hj⟩
      refine ⟨_, _, rfl, by omega, ?_⟩
      rw [hj, shutFrom, shutFrom, of_attempts, thin_on k (map_at _ hi) (mt hb.2 ‹_›)]
  · intro x i h
    rw [hb, if_neg (by scalar_tac), shutFrom_zero]
    exact okay ⟨_, rfl, rfl⟩

/-! ## Parts -/
/-- A loop that takes out the parts in the state s. -/
theorem parts_loop (s : pool.State) (body : pool.Pool × Usize → Result (ControlFlow (pool.Pool × Usize) Four))
    (hb : ∀ x i, body (x, i) = if i < alloc.vec.Vec.len x.parts then do
        let h ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) x.parts i
        if State.of h.state = State.of s then do
          let (_, v) ← alloc.vec.Vec.swap_remove Global x.parts i
          ok (cont ({ x with parts := v }, i))
        else do
          let j ← i + 1#usize
          ok (cont (x, j))
      else ok (done (x.parts, x.gates, x.attempts, x.broken))) (x : pool.Pool) :
    loop body (x, 0#usize) ⦃ y => y.pool = { Pool.of x with parts := (without (·.state = .of s) (Pool.of x).parts).1 } ⦄ := by
  refine spec_mono (sweep_loop body (·.parts.val.length) (fun k i P => { P with parts := (thin (·.state = .of s) k i P.parts).1 })
    Four.pool x ?_ ?_) fun y h => by simpa [without, of_parts] using h
  · intro x i k h
    have hi : i.val < x.parts.val.length := by omega
    rw [hb, if_pos (by scalar_tac)]
    step as ⟨a, ha⟩
    obtain rfl : a = x.parts.val[i.val] := by simp [ha]
    split
    · step with swap_remove_spec as ⟨g, v, hg, hv⟩
      refine ⟨_, _, rfl, by simp only [hv, swapOut_size hi]; omega, ?_⟩
      simp only [of_parts, thin_out (p := (·.state = .of s)) k (map_at (Held.of Part.of) hi) ‹_›, hv, swapOut_map]; rfl
    · step as ⟨j, hj⟩
      refine ⟨_, _, rfl, by omega, ?_⟩
      simp only [of_parts, thin_on (p := (·.state = .of s)) k (map_at (Held.of Part.of) hi) ‹_›, hj]
  · intro x i h
    rw [hb, if_neg (by scalar_tac)]
    exact okay ⟨_, rfl, rfl⟩

theorem pool_fail_spec (x : pool.Pool) (l : rule.Limits) : pool.Pool.fail x l ⦃ r => Pool.of r = (Pool.of x).fail ⦄ := by
  unfold pool.Pool.fail pool.Pool.fail_loop
  refine spec_bind (parts_loop .Locked _ (fun x i => ?_) x) fun ⟨_, _, _, _⟩ h => okay h
  obtain ⟨r, e, -⟩ := spec_imp_exists (show rule.DROP_AT_FAIL ⦃ _ => True ⦄ by unfold rule.DROP_AT_FAIL; step*)
  simp only [pool.Pool.fail_loop.body, state_ne, bind_tc_ok, e, rule.Limits.holds, if_true]
  split
  · congr 1; funext h
    by_cases c : State.of h.state = .locked <;> simp [c]
  · rfl

theorem drop_parts_spec (x : pool.Pool) (short : Slice U8) (h10 : 10 ≤ short.val.length) :
    pool.Pool.drop_parts x short ⦃ r => Pool.of r = dropParts (bytes short.val) (Pool.of x).parts.length 0 (.of x) ⦄ := by
  unfold pool.Pool.drop_parts pool.Pool.drop_parts_loop
  refine spec_bind (sweep_loop _ (·.parts.val.length) (dropParts (bytes short.val)) Four.pool x ?_ ?_) fun ⟨_, _, _, _⟩ h =>
    okay (by simpa [of_parts, Four.pool] using h)
  · intro x i k h
    have hi : i.val < x.parts.val.length := by omega
    simp only [pool.Pool.drop_parts_loop.body]
    rw [if_pos (by scalar_tac)]
    step as ⟨a, ha⟩
    obtain rfl : a = x.parts.val[i.val] := by simp [ha]
    step with pool_fits_spec as ⟨b, hb⟩
    simp only [dropParts, of_parts, map_at _ hi, Option.elim_some]
    split
    · step with swap_remove_spec as ⟨g, v, hg, hv⟩
      step with close_holder_spec as ⟨r, hr⟩
      refine ⟨_, _, rfl, ?_, ?_⟩
      · have := congrArg (·.parts.length) hr
        simp only [unhook_length, of_parts, List.length_map, hv, swapOut_size hi] at this
        omega
      · rw [if_pos (show (Held.of Part.of _).name.Fits _ from hb.1 ‹_›), hr, swapOut_map, ← hv, hg]; rfl
    · step as ⟨j, hj⟩
      exact ⟨_, _, rfl, by omega, by rw [if_neg (show ¬ (Held.of Part.of _).name.Fits _ from mt hb.2 ‹_›), hj]⟩
  · intro x i h
    simp only [pool.Pool.drop_parts_loop.body]
    rw [if_neg (by scalar_tac)]
    exact okay ⟨_, rfl, rfl⟩

/-! ## Gates -/
theorem drop_gates_spec (x : pool.Pool) (short : Slice U8) (h10 : 10 ≤ short.val.length) :
    pool.Pool.drop_gates x short ⦃ r => Pool.of r = { Pool.of x with
      gates := (without (·.name.Fits (bytes short.val)) (Pool.of x).gates).1
      broken := (Pool.of x).broken || decide (∃ y ∈ (without (·.name.Fits (bytes short.val)) (Pool.of x).gates).2, y.state ≠ .free) } ⦄ := by
  unfold pool.Pool.drop_gates pool.Pool.drop_gates_loop
  refine spec_bind (sweep_loop _ (·.gates.val.length) (fun k i P => { P with
      gates := (thin (·.name.Fits (bytes short.val)) k i P.gates).1
      broken := P.broken || decide (∃ y ∈ (thin (·.name.Fits (bytes short.val)) k i P.gates).2, y.state ≠ .free) }) Four.pool x ?_ ?_)
    fun ⟨_, _, _, _⟩ h => okay (h.trans (pool_ext rfl (by simp [without, of_gates]) rfl (by
      simp only [without, of_gates, List.length_map]; congr)))
  · intro x i k h
    have hi : i.val < x.gates.val.length := by omega
    simp only [pool.Pool.drop_gates_loop.body]
    rw [if_pos (by scalar_tac)]
    step as ⟨a, ha⟩
    obtain rfl : a = x.gates.val[i.val] := by simp [ha]
    step with pool_fits_spec as ⟨b, hb⟩
    split
    · step with swap_remove_spec as ⟨g, v, hg, hv⟩
      rw [state_ne, bind_tc_ok]
      refine okay ⟨_, _, rfl, by simp only [hv, swapOut_size hi]; omega, ?_⟩
      simp only [of_gates, thin_out (p := (·.name.Fits (bytes short.val))) k (map_at (Held.of Gate.of) hi) (hb.1 ‹_›), hv, swapOut_map]
      refine pool_ext rfl rfl rfl ?_
      simp [of_broken, hg, Held.of, Bool.or_assoc]
    · step as ⟨j, hj⟩
      refine ⟨_, _, rfl, by omega, ?_⟩
      simp only [of_gates, thin_on (p := (·.name.Fits (bytes short.val))) k (map_at (Held.of Gate.of) hi) (mt hb.2 ‹_›), hj]
  · intro x i h
    simp only [pool.Pool.drop_gates_loop.body]
    rw [if_neg (by scalar_tac)]
    exact okay ⟨_, rfl, by simp [thin, Four.pool, Pool.of]⟩

theorem drop_named_spec (x : pool.Pool) (short : Slice U8) (h : 10 ≤ short.val.length) :
    pool.Pool.drop_named x short ⦃ r => Pool.of r = (Pool.of x).dropNamed (bytes short.val) ⦄ := by
  unfold pool.Pool.drop_named pool.Pool.drop_attempts pool.Pool.drop_attempts_loop
  step with drop_parts_spec as ⟨a, ha⟩
  step with drop_gates_spec as ⟨b, hb⟩
  refine spec_bind (shut_loop (·.name.Fits (bytes short.val)) (pool.fits ·.name short) (fun a => pool_fits_spec _ _ h) _
    (fun _ _ => rfl) b) fun ⟨_, _, _, _⟩ e => okay ?_
  rw [hb, ha] at e
  refine e.trans ?_
  simp only [dropNamed]
  congr

/-- The pass over the gates that erases the spent ones and frees the others as it goes. -/
noncomputable def freeFrom : ℕ → ℕ → List (Held α) → List (Held α)
  | 0, _, l => l
  | k + 1, i, l => l[i]?.elim l fun x => if x.state = .spent then freeFrom k i (swapOut l i) else freeFrom k (i + 1) (mark l i .free)
theorem swapOut_mark {l : List (Held α)} {i j : ℕ} (s : State) (hj : j < i) (hi : i < l.length) :
    swapOut (mark l j s) i = mark (swapOut l i) j s := by
  have hne : l ≠ [] := by rintro rfl; simp at hi
  have : (mark l j s).getLast? = l.getLast? := by
    simp [mark, List.getLast?_eq_getElem?, List.getElem?_modify, show j ≠ l.length - 1 by omega]
  simp only [swapOut, this, List.getLast?_eq_some_getLast hne, Option.elim_some]
  refine List.ext_getElem? fun n => ?_
  simp only [mark, List.getElem?_dropLast, List.getElem?_modify, List.getElem?_set, List.length_set, List.length_modify]
  by_cases a : i = n
  · subst a; simp [show j ≠ i by omega]
  · split <;> simp [a]
theorem thin_mark (p : State → Prop) (s : State) (j : ℕ) : ∀ (k i : ℕ) (l : List (Held α)), j < i →
    (thin (p ·.state) k i (mark l j s)).1 = mark (thin (p ·.state) k i l).1 j s := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro i l hj
    have : (mark l j s)[i]? = l[i]? := by simp [mark, List.getElem?_modify, show j ≠ i by omega]
    simp only [thin, this]
    cases e : l[i]? with
    | none => rfl
    | some x =>
      simp only [Option.elim_some]
      split
      · rw [swapOut_mark s hj (List.getElem?_eq_some_iff.1 e).1]; exact ih i _ hj
      · exact ih _ _ (by omega)
theorem release_mark (l : List (Held α)) (j : ℕ) (s : State) : release (fun _ => True) (mark l j s) = release (fun _ => True) l := by
  refine List.ext_getElem? fun n => ?_
  simp only [release, mark, List.getElem?_map, List.getElem?_modify]
  cases l[n]? <;> simp
  split <;> simp
theorem freeFrom_eq : ∀ (k i : ℕ) (l : List (Held α)), l.length = i + k → (∀ j < i, ∀ x ∈ l[j]?, x.state = .free) →
    freeFrom k i l = release (fun _ => True) (thin (·.state = .spent) k i l).1 := by
  intro k
  induction k with
  | zero =>
    refine fun i l h f => List.ext_getElem (by simp [freeFrom, thin, release]) fun j hj _ => ?_
    have hj : j < l.length := hj
    have := f j (by omega) l[j] (by simp [hj])
    simp [freeFrom, thin, release, ← this]
  | succ k ih =>
    intro i l h f
    have hi : i < l.length := by omega
    simp only [freeFrom, thin, List.getElem?_eq_getElem hi, Option.elim_some]
    split
    · refine ih i _ (by rw [swapOut_size hi]; omega) fun j hj x hx => f j hj x ?_
      have hne : l ≠ [] := by rintro rfl; simp at hi
      rw [List.getElem?_eq_getElem (show j < l.length by omega)]
      simpa [swapOut, List.getLast?_eq_some_getLast hne, List.getElem?_dropLast, List.getElem?_set, show i ≠ j by omega,
        show j < l.length - 1 by omega] using hx
    · rw [ih (i + 1) _ (by simp [mark]; omega), thin_mark (· = .spent) _ _ _ _ _ (by omega), release_mark]
      intro j hj x hx
      by_cases c : i = j
      · subst c; simp [mark, hi] at hx; rw [← hx]
      · exact f j (by omega) x (by simpa [mark, List.getElem?_modify, c] using hx)
theorem map_set_state {β : Type} (f : α → β) {l : List (pool.Held α)} {i : ℕ} (h : i < l.length) (s : pool.State) :
    (l.set i { l[i] with state := s }).map (Held.of f) = mark (l.map (.of f)) i (.of s) := by
  refine List.ext_getElem? fun n => ?_
  simp only [mark, List.getElem?_map, List.getElem?_modify, List.getElem?_set]
  by_cases c : i = n
  · subst c; simp [h, Held.of]
  · simp [c]
theorem erase_gates_spec (x : pool.Pool) : pool.Pool.erase_spent_gates x ⦃ r => Pool.of r =
    { Pool.of x with gates := release (fun _ => True) (without (·.state = .spent) (Pool.of x).gates).1 } ⦄ := by
  unfold pool.Pool.erase_spent_gates pool.Pool.erase_spent_gates_loop
  refine spec_bind (sweep_loop _ (·.gates.val.length) (fun k i P => { P with gates := freeFrom k i P.gates }) Four.pool x ?_ ?_)
    fun ⟨_, _, _, _⟩ h => okay ?_
  · intro x i k h
    have hi : i.val < x.gates.val.length := by omega
    simp only [pool.Pool.erase_spent_gates_loop.body]
    rw [if_pos (by scalar_tac)]
    step as ⟨a, ha⟩
    obtain rfl : a = x.gates.val[i.val] := by simp [ha]
    rw [state_eq, bind_tc_ok]
    simp only [freeFrom, of_gates, map_at _ hi, Option.elim_some, of_spent]
    by_cases c : State.of x.gates.val[i.val].state = .spent <;> simp only [c, decide_true, decide_false, if_true, Bool.false_eq_true, if_false]
    · step with swap_remove_spec as ⟨g, v, hg, hv⟩
      refine ⟨_, _, rfl, by simp only [hv, swapOut_size hi]; omega, ?_⟩
      rw [if_pos (show (Held.of Gate.of _).state = _ from c), swapOut_map, ← hv]; rfl
    · step as ⟨a, back, ha, hback⟩
      obtain rfl : a = x.gates.val[i.val] := by simp [ha]
      step as ⟨j, hj⟩
      refine ⟨_, _, rfl, by simp [hback]; omega, ?_⟩
      rw [if_neg (show ¬ (Held.of Gate.of _).state = _ from c), hj, ← of_free, ← map_set_state _ hi, hback]; simp [Pool.of]
  · intro x i h
    simp only [pool.Pool.erase_spent_gates_loop.body]
    rw [if_neg (by scalar_tac)]
    exact okay ⟨_, rfl, rfl⟩
  · rw [freeFrom_eq _ _ _ (by simp [of_gates]) (by simp)] at h
    simpa [without, of_gates, Four.pool] using h

theorem close_run_spec (x : pool.Pool) : pool.Pool.close_run x ⦃ r => Pool.of r = (Pool.of x).closeRun ⦄ := by
  unfold pool.Pool.close_run pool.Pool.close_started pool.Pool.close_started_loop pool.Pool.erase_spent_parts
    pool.Pool.erase_spent_parts_loop
  refine spec_bind (Pₘ := fun y => Pool.of y = (Pool.of x).shut (·.started)) (spec_bind
    (shut_loop (·.started) (ok ·.started) (fun a => okay .rfl) _ (fun _ _ => ?_) x) fun ⟨_, _, _, _⟩ e => okay e) fun y e => ?_
  · simp [pool.Pool.close_started_loop.body]
  refine spec_bind (Pₘ := fun z => Pool.of z = { Pool.of y with parts := (without (·.state = .spent) (Pool.of y).parts).1 })
    (spec_bind (parts_loop .Spent _ (fun _ _ => ?_) _) fun ⟨_, _, _, _⟩ e => okay e) fun z e' => ?_
  · simp only [pool.Pool.erase_spent_parts_loop.body, state_eq, bind_tc_ok]
    split
    · congr 1; funext h
      by_cases c : State.of h.state = .spent <;> simp [c]
    · rfl
  step with erase_gates_spec as ⟨r, hr⟩
  rw [e', e] at hr
  exact pool_ext (congrArg Pool.parts hr :) (congrArg Pool.gates hr :) (congrArg Pool.attempts hr :) rfl

theorem pool_lock_spec (x : pool.Pool) (l : rule.Limits) (places : Slice Usize) (h : ∀ i ∈ places.val, i.val < x.parts.val.length) :
    pool.Pool.lock x l places ⦃ r => Pool.of r = (Pool.of x).lock (nats places.val) ⦄ := by
  unfold pool.Pool.lock pool.Pool.lock_loop
  obtain ⟨r, e0, -⟩ := spec_imp_exists (show rule.LOCK ⦃ _ => True ⦄ by unfold rule.LOCK; step*)
  refine index_loop _ (fun k y => y.parts.val.length = x.parts.val.length ∧ Pool.of y = (Pool.of x).lock (nats (places.val.take k))) _ _ _ _
    (by simp) ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' y hi e ⟨len, hy⟩
    have hi : i.val < places.val.length := by simpa using hi
    simp only [pool.Pool.lock_loop.body, e, e0, rule.Limits.holds, bind_tc_ok, if_true]
    step as ⟨j, hj⟩
    obtain rfl : j = places.val[i.val] := by simp [hj]
    have hp := h _ (List.getElem_mem hi)
    step as ⟨a, ha⟩
    obtain rfl : a = y.parts.val[places.val[i.val].val] := by simp [ha]
    step with close_holder_spec as ⟨z, hz⟩
    have lz : z.parts.val.length = y.parts.val.length := by
      simpa [unhook_length, of_parts] using congrArg (·.parts.length) hz
    step as ⟨j, hj⟩
    obtain rfl : j = places.val[i.val] := by simp [hj]
    step as ⟨a, back, ha, hback⟩
    obtain rfl : a = z.parts.val[places.val[i.val].val] := by simp [ha]
    refine ⟨_, rfl, by simp [hback]; omega, ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem hi]
    simp only [lock, nats, List.map_append, List.foldl_append, Option.toList_some, List.map_cons, List.map_nil, List.foldl_cons,
      List.foldl_nil] at hy ⊢
    rw [← hy, of_parts y, map_at _ (by omega), Option.map_some, Option.elim_some]
    rw [show (Held.of Part.of _).state = State.of _ from rfl, ← hz, of_parts z, ← of_locked, ← map_set_state _ (by omega), hback]
    simp [Pool.of]
  · rintro it it' y e ⟨_, hy⟩
    simp only [pool.Pool.lock_loop.body, e, bind_tc_ok]
    exact okay ⟨_, rfl, by simpa using hy⟩
end Refine.Yedoma.Proof
