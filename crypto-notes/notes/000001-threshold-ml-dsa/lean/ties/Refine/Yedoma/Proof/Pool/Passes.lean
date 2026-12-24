import Refine.Yedoma.Proof.Pool.Close
import Refine.Yedoma.Proof.Pool.Reads
/-! # The pass of a batch -/
namespace Refine.Yedoma.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust yedoma Classical Pool
open Refine.SeedEngine (Words64)

/-- A loop that takes items from the end of a list. J k holds while k items are left. -/
theorem pop_loop {T : Type} (body : alloc.vec.Vec T × pool.Pool → Result (ControlFlow (alloc.vec.Vec T × pool.Pool) pool.Pool))
    (g : Pool → T × ℕ → Pool) (J : ℕ → pool.Pool → Prop) (v0 : alloc.vec.Vec T) (x0 : pool.Pool) (h0 : J v0.val.length x0)
    (hs : ∀ (v : alloc.vec.Vec T) x l a, v.val = l ++ [a] → l.length < v0.val.length → J (l.length + 1) x →
      body (v, x) ⦃ r => ∃ v' x', r = cont (v', x') ∧ v'.val = l ∧ Pool.of x' = g (.of x) (a, l.length) ∧ J l.length x' ⦄)
    (hd : ∀ (v : alloc.vec.Vec T) x, v.val = [] → body (v, x) = ok (done x)) :
    loop body (v0, x0) ⦃ r => Pool.of r = v0.val.zipIdx.reverse.foldl g (.of x0) ∧ J 0 r ⦄ := by
  refine loop.spec_decr_nat (fun s => s.1.val.length) (fun s => s.1.val.length ≤ v0.val.length ∧ J s.1.val.length s.2 ∧
    s.1.val.zipIdx.reverse.foldl g (.of s.2) = v0.val.zipIdx.reverse.foldl g (.of x0)) _ _ _ ?_ ⟨le_rfl, h0, rfl⟩
  rintro ⟨v, x⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  rcases List.eq_nil_or_concat v.val with e | ⟨l, a, e⟩
  · rw [hd v x e]
    simp only [e] at h2 h3
    exact (spec_ok _).2 ⟨h3, h2⟩
  · rw [List.concat_eq_append] at e
    simp only [e, List.length_append, List.length_singleton] at h1 h2
    refine spec_mono (hs v x l a e (by omega) h2) ?_
    rintro _ ⟨v', x', rfl, e', f, j⟩
    simp only [e', e, List.length_append, List.length_singleton]
    refine ⟨⟨by omega, j, ?_⟩, by omega⟩
    rw [← h3, e, f]; simp [List.zipIdx_append]

theorem fold_gates {T : Type} (h : T → Option (Held Gate)) (m : List T) (P : Pool) :
    m.foldl (fun P x => { P with gates := P.gates ++ (h x).toList }) P = { P with gates := P.gates ++ m.filterMap h } := by
  induction m generalizing P with
  | nil => simp
  | cons a m ih => rw [List.foldl_cons, ih, List.filterMap_cons]; cases h a <;> simp
theorem fold_parts {T : Type} (h : T → Option (Held Part)) (m : List T) (P : Pool) :
    m.foldl (fun P x => { P with parts := P.parts ++ (h x).toList }) P = { P with parts := P.parts ++ m.filterMap h } := by
  induction m generalizing P with
  | nil => simp
  | cons a m ih => rw [List.foldl_cons, ih, List.filterMap_cons]; cases h a <;> simp
theorem named_map {T α : Type} (f : T → Option α) (g : Tag) (first : ℕ) (s : State) (l : List T) :
    named g first s (l.map f) = l.zipIdx.reverse.filterMap fun x => (f x.1).map (⟨⟨g, first + x.2⟩, ·, s⟩) := by
  simp only [named, List.zipIdx_map, ← List.map_reverse, List.filterMap_map]; rfl

theorem hold_gates_spec (W : Words64) (x : pool.Pool) (d) (first : Usize) (l : alloc.vec.Vec items.Gate) (hf : first.val < 2 ^ 32)
    (hl : l.val.length < lanes) (hx : x.gates.val.length < 2 ^ 62) : pool.Pool.hold_gates x d first l ⦃ r =>
      Pool.of r = { Pool.of x with gates := (Pool.of x).gates ++ named d first.val .free ((l.val.map Gate.of).map some) } ⦄ := by
  have := wide_max W
  simp only [lanes] at hl
  refine spec_mono (pop_loop _ (fun P a => { P with gates := P.gates ++ (some (⟨⟨d, first.val + a.2⟩, .of a.1, .free⟩ : Held Gate)).toList })
    (fun k y => y.gates.val.length + k = x.gates.val.length + l.val.length) l x rfl ?_ ?_) ?_
  · intro v y m a e lt j
    simp only [pool.Pool.hold_gates_loop.body, alloc.vec.Vec.pop, e, bind_tc_ok, List.getLast?_append, List.getLast?_singleton,
      Option.some_or, List.dropLast_concat]
    step as ⟨i, hi⟩
    step as ⟨w, hw⟩
    refine ⟨_, _, rfl, by simp, ?_, by simp [hw]; omega⟩
    simp [Pool.of, hw, Held.of, Name.of, hi]
  · intro v y e
    simp [pool.Pool.hold_gates_loop.body, alloc.vec.Vec.pop, e]
  · rintro r ⟨h, -⟩
    rw [h, fold_gates, List.map_map, named_map]; rfl

theorem hold_parts_spec (W : Words64) (x : pool.Pool) (d) (first : Usize) (l : alloc.vec.Vec (Option items.Part)) (hf : first.val < 2 ^ 32)
    (hl : l.val.length < lanes) (hx : x.parts.val.length < 2 ^ 63) : pool.Pool.hold_parts x d first l ⦃ r =>
      Pool.of r = { Pool.of x with parts := (Pool.of x).parts ++ named d first.val .locked (l.val.map (·.map Part.of)) } ∧
        r.parts.val.length ≤ x.parts.val.length + l.val.length ⦄ := by
  have := wide_max W
  simp only [lanes] at hl
  refine spec_mono (pop_loop _ (fun P a => { P with
      parts := P.parts ++ ((a.1.map Part.of).map fun z => (⟨⟨d, first.val + a.2⟩, z, .locked⟩ : Held Part)).toList })
    (fun k y => y.parts.val.length + k ≤ x.parts.val.length + l.val.length) l x le_rfl ?_ ?_) ?_
  · intro v y m a e lt j
    simp only [pool.Pool.hold_parts_loop.body, alloc.vec.Vec.pop, e, bind_tc_ok, List.getLast?_append, List.getLast?_singleton,
      Option.some_or, List.dropLast_concat]
    step as ⟨i, hi⟩
    cases a with
    | none => simp [pool.Pool.hold_part]; omega
    | some z =>
      simp only [pool.Pool.hold_part, bind_assoc, bind_tc_ok]
      step as ⟨w, hw⟩
      refine ⟨_, _, rfl, by simp, ?_, by simp [hw]; omega⟩
      simp [Pool.of, hw, Held.of, Name.of, hi]
  · intro v y e
    simp [pool.Pool.hold_parts_loop.body, alloc.vec.Vec.pop, e]
  · rintro r ⟨h, j⟩
    exact ⟨by rw [h, fold_parts, named_map], j⟩

theorem take_spec (x : pool.Pool) (y : items.Name) : pool.Pool.take x y ⦃ o r =>
    o.map (Held.of Part.of) = (find (Pool.of x).parts (.of y)).bind ((Pool.of x).parts[·]?) ∧ r.attempts = x.attempts ∧
      Pool.of r = { Pool.of x with parts := (find (Pool.of x).parts (.of y)).elim (Pool.of x).parts (swapOut (Pool.of x).parts) } ⦄ := by
  unfold pool.Pool.take
  refine spec_bind (find_part x y) fun o ho => ?_
  cases o with
  | none =>
    have e : find (Pool.of x).parts (.of y) = none := place_none ho
    simp [e]
  | some i =>
    have e : find (Pool.of x).parts (.of y) = some i.val := place_some ho rfl
    have hi : i.val < x.parts.val.length := by simpa [Pool.of] using lastWith_lt e
    step with swap_remove_spec as ⟨g, v, hg, hv⟩
    rw [e]
    simp [Pool.of, hi, hg, hv, swapOut_map]

theorem locked_spec (x : pool.Pool) (l : rule.Limits) (y : items.Name) : pool.Pool.locked x l y ⦃ o =>
    Place o ((find (Pool.of x).parts (.of y)).filter fun i => ∃ z ∈ (Pool.of x).parts[i]?, z.state = .locked) ⦄ := by
  unfold pool.Pool.locked
  refine spec_bind (find_part x y) fun o ho => ?_
  cases o with
  | none =>
    have e : find (Pool.of x).parts (.of y) = none := place_none ho
    simp [e, Place]
  | some i =>
    have e : find (Pool.of x).parts (.of y) = some i.val := place_some ho rfl
    have hi : i.val < x.parts.val.length := by simpa [Pool.of] using lastWith_lt e
    step as ⟨a, ha⟩
    obtain rfl : a = x.parts.val[i.val] := by simp [ha]
    rw [state_eq, bind_tc_ok, e]
    by_cases c : State.of x.parts.val[i.val].state = .locked
    · simp [c, Place, Pool.of, hi, Held.of, Option.filter]
    · simp only [of_locked, c, decide_false, Bool.false_eq_true, if_false, rule.LOCK, rule.Limits.holds]
      step as ⟨k, hk⟩
      simp [c, Place, Pool.of, hi, Held.of, Option.filter]

theorem bind_spec (x : pool.Pool) (l : rule.Limits) (y k f : items.Name) (low : Option items.Low)
    (h : x.attempts.val.length < Usize.max) : pool.Pool.bind x l y k f low ⦃ r =>
      Pool.of r = (Pool.of x).bind (.of y) (.of k) (.of f) (low.map .of) ∧ r.attempts.val.length ≤ x.attempts.val.length + 1 ⦄ := by
  unfold pool.Pool.bind
  step with take_spec as ⟨o, x1, ho, ha, hx⟩
  step with locked_spec as ⟨i, hi⟩
  have parts : (Pool.of x1).parts = (find (Pool.of x).parts (.of f)).elim (Pool.of x).parts (swapOut (Pool.of x).parts) :=
    congrArg Pool.parts hx
  simp only [Pool.bind, ← ho, ← parts, ← show i.map (·.val) = _ from hi]
  have back : Pool.of x1 = { Pool.of x with parts := (Pool.of x1).parts } := by rw [parts]; exact hx
  cases low with
  | none => simpa [ha] using back
  | some low =>
    cases o with
    | none => simpa [ha] using back
    | some z =>
      cases i with
      | none => simpa [ha] using back
      | some i =>
        have lt : i.val < x1.parts.val.length := by
          simpa [Pool.of] using lastWith_lt (Option.filter_eq_some_iff.1 (place_some hi rfl)).1
        step as ⟨a, back', e, hb⟩
        obtain rfl : a = x1.parts.val[i.val] := by simp [e]
        rw [← ha] at h
        step as ⟨v, hv⟩
        refine ⟨pool_ext ?_ (congrArg Pool.gates back :) ?_ (congrArg Pool.broken back :), by simp [hv, ha]⟩
        · simp [Pool.of, hb, mark, List.map_set, List.modify_eq_set_getElem?, lt, Held.of]
        · simp [Pool.of, hv, ha, Attempt.of, Held.of]

theorem named_at (o : Order) {k : ℕ} (h : k < o.attempts.length) :
    o.named[2 * k + 0]? = some (o.attempts[k].1, .Kept) ∧ o.named[2 * k + 1]? = some (o.attempts[k].2, .Fresh) := by
  unfold Order.named
  generalize o.attempts = l at h ⊢
  induction l generalizing k with
  | nil => simp at h
  | cons a l ih =>
    cases k with
    | zero => simp
    | succ k => simpa [Nat.mul_succ] using ih (by simpa using h)

theorem pool_pass_spec (O : OnOrders) (W : Words64) (x : pool.Pool) (l : rule.Limits) (o : items.Order) (made : items.Made)
    (formed : (Order.of o).Formed) (ha : made.attempts.val.length ≤ o.attempts.val.length) (hk : made.kept.val.length < lanes)
    (hf : made.fresh.val.length < lanes) (hg : made.gates.val.length < lanes) (h1 : x.parts.val.length < 2 ^ 62)
    (h2 : x.gates.val.length < 2 ^ 62) (h3 : x.attempts.val.length < 2 ^ 62) :
    pool.Pool.pass x l o made ⦃ r => Pool.of r = (Pool.of x).pass (.of o) (.of made) ⦄ := by
  have big := wide_max W
  have c := formed.counts
  obtain ⟨-, -, -, index, name', -⟩ := (O W).2.2 o ⟨by simp only [lanes]; omega, by simp only [lanes]; omega, by simp only [lanes]; omega⟩
  have len : (Order.of o).attempts.length = o.attempts.val.length := by simp [Order.of]
  unfold pool.Pool.pass
  refine spec_bind (index 0#usize (by simp)).2 fun i hi => ?_
  refine spec_bind (hold_gates_spec W x _ i _ (by rw [hi]; simp [Order.gate, Order.index]; omega) hg h2) fun x1 e1 => ?_
  have l1 : x1.parts.val.length = x.parts.val.length := by simpa [Pool.of] using congrArg (·.parts.length) e1
  refine spec_bind ((index 0#usize (by simp)).1 .Kept) fun i1 hi1 => ?_
  refine spec_bind (hold_parts_spec W x1 _ i1 _ (by rw [hi1]; simp [Order.index]) hk (by omega)) fun x2 ⟨e2, l2⟩ => ?_
  refine spec_bind ((index 0#usize (by simp)).1 .Fresh) fun i2 hi2 => ?_
  simp only [lanes] at hk
  refine spec_bind (hold_parts_spec W x2 _ i2 _ (by rw [hi2]; simp [Order.index]; omega) hf (by omega)) fun x3 ⟨e3, _⟩ => ?_
  have l3 : x3.attempts.val.length = x.attempts.val.length := by
    have : (Pool.of x3).attempts = (Pool.of x).attempts := by rw [e3, e2, e1]
    simpa [Pool.of] using congrArg List.length this
  refine spec_bind (pop_loop _ (fun P a => P.bind ⟨made.digest, (Order.of o).index .Low a.2⟩
      ((Order.of o).nameOf made.digest ((Order.of o).attempts[a.2]!.1, .Kept))
      ((Order.of o).nameOf made.digest ((Order.of o).attempts[a.2]!.2, .Fresh)) (a.1.map .of))
    (fun k y => y.attempts.val.length + k ≤ x.attempts.val.length + made.attempts.val.length) made.attempts x3 (by omega) ?_ ?_) ?_
  · intro v y m a e lt j
    have hm : m.length < (Order.of o).attempts.length := by omega
    have small : ∀ z ∈ (Order.of o).named, ∀ i, z.1 = .new i → i < 2 ^ 32 := fun z hz i t => by
      have := formed.range z hz
      simp only [t, Order.news] at this
      split at this <;> omega
    obtain ⟨n0, n1⟩ := named_at _ hm
    simp only [pool.Pool.pass_loop.body, alloc.vec.Vec.pop, e, bind_tc_ok, List.getLast?_append, List.getLast?_singleton,
      Option.some_or, List.dropLast_concat]
    refine spec_bind ((index _ (by simp; omega)).1 .Low) fun k hk' => ?_
    refine spec_bind (name' made.digest _ 0#usize _ (by simp) (by simpa using n0) (small _ (List.mem_of_getElem? n0))) fun p0 q0 => ?_
    refine spec_bind (name' made.digest _ 1#usize _ (by simp) (by simpa using n1) (small _ (List.mem_of_getElem? n1))) fun p1 q1 => ?_
    refine spec_bind (bind_spec y l _ p0 p1 a (by omega)) fun y' ⟨u, w⟩ => ?_
    refine (spec_ok _).2 ⟨_, _, rfl, by simp, ?_, by omega⟩
    rw [u, q0, q1]
    simp [Name.of, hk', hm]
  · intro v y e
    simp [pool.Pool.pass_loop.body, alloc.vec.Vec.pop, e]
  · rintro x4 ⟨e4, -⟩
    refine spec_mono (free_locked_spec x4) fun r hr => ?_
    have same : ((Outputs.of made).attempts.zip (Order.of o).attempts).zipIdx =
        made.attempts.val.zipIdx.map fun a => ((a.1.map Low.of, (Order.of o).attempts[a.2]!), a.2) := by
      refine List.ext_getElem (by simp [Outputs.of]; omega) fun k a b => ?_
      have : k < (Order.of o).attempts.length := by simp at a; omega
      simp [Outputs.of, this]
    rw [hr, e4, e3, e2, e1, hi, hi1, hi2, Pool.pass, same, ← List.map_reverse, List.foldl_map]
    rfl
end Refine.Yedoma.Proof
