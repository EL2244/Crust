import Refine.Yedoma.Proof.Pool.Finds
/-! # admits, bytes and the empty pool -/
namespace Refine.Yedoma.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust yedoma Classical Pool
open Refine.SeedEngine (Words64 Matches)

theorem pool_default_spec : pool.Pool.Insts.CoreDefaultDefault.default ⦃ x => Pool.of x = .empty ⦄ := by
  simp [pool.Pool.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default, core.default.DefaultBool.default,
    Pool.of, Pool.empty]

theorem find_part (x : pool.Pool) (y : items.Name) :
    pool.find (alloc.vec.Vec.deref x.parts) y ⦃ o => Place o (find (Pool.of x).parts (.of y)) ⦄ := by
  simpa [Pool.of] using pool_find_spec Part.of (alloc.vec.Vec.deref x.parts) y

theorem serves_spec (x : pool.Pool) (l : rule.Limits) (i : Usize) (k) (U V : U32) (h : i.val < x.parts.val.length) :
    pool.Pool.serves x l i k U V ⦃ b => (b = true ↔ Serves (Held.of Part.of x.parts.val[i.val]) k U V) ⦄ := by
  unfold pool.Pool.serves
  step as ⟨a, ha⟩
  obtain rfl : a = x.parts.val[i.val] := by simp [ha]
  step as ⟨a, ha⟩
  obtain rfl : a = x.parts.val[i.val] := by simp [ha]
  have rest (b : Bool) (hb : b = true ↔ State.of x.parts.val[i.val].state = .locked ∨ State.of x.parts.val[i.val].state = .spent) : (do
      let h2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (pool.Held items.Part)) x.parts i
      let b1 ← profile.Kind.Insts.CoreCmpPartialEqKind.eq h2.item.kind k
      let j ← rule.SETS
      let b2 ← rule.Limits.holds l j
      ok ((b1 && (((x.parts.val[i.val].item.origin.preparers = U) && (x.parts.val[i.val].item.origin.online = V)) || (¬ b2))) && (¬ b)))
      ⦃ b => (b = true ↔ Serves (Held.of Part.of x.parts.val[i.val]) k U V) ⦄ := by
    step as ⟨a, ha⟩
    obtain rfl : a = x.parts.val[i.val] := by simp [ha]
    simp only [kind_eq, bind_tc_ok, rule.SETS, rule.Limits.holds]
    step as ⟨j, hj⟩
    simp [Serves, Held.of, Part.of, Origin.of, hb, and_assoc]
  cases e : x.parts.val[i.val].state <;> simp only [bind_tc_ok]
  exacts [rest false (by simp [e]), rest true (by simp [e]), rest false (by simp [e]), rest true (by simp [e])]

theorem pool_admits_spec (O : OnOrders) (W : Words64) (x : pool.Pool) (l : rule.Limits) (o : items.Order) (U : U32) (h : (Order.of o).Small) :
    pool.Pool.admits x l o U ⦃ r => Matches (nats ·.val = ·) r ((Pool.of x).admits (.of o) U) ⦄ := by
  unfold pool.Pool.admits pool.Pool.admits_loop
  refine spec_bind ((O W).2.2 o h).2.1 fun c hc => ?_
  let good (d : Name × profile.Kind) : Prop := ∃ i ∈ find (Pool.of x).parts d.1, ∃ z ∈ (Pool.of x).parts[i]?, Serves z d.2 U o.online
  have len : (Order.of o).carried.length = c.val.length := by rw [← hc]; simp
  refine spec_bind (index_loop _ (fun k s => s.1.val.length ≤ k ∧
      nats s.1.val = ((Order.of o).carried.take k).filterMap (fun d => find (Pool.of x).parts d.1) ∧
      (s.2 = true ↔ ∀ d ∈ (Order.of o).carried.take k, good d))
    (fun s => nats s.1.val = (Order.of o).carried.filterMap (fun d => find (Pool.of x).parts d.1) ∧
      (s.2 = true ↔ ∀ d ∈ (Order.of o).carried, good d)) _ _ _ (by simp) (by simp [nats]) ?_ ?_) ?_
  · rintro k it it' ⟨out, ok'⟩ hk e ⟨i1, i2, i3⟩
    have hk : k.val < c.val.length := by simpa using hk
    have at' : (Order.of o).carried[k.val]? = some (Name.of c.val[k.val].1, c.val[k.val].2) := by rw [← hc]; simp [hk]
    have := c.property
    dsimp only at i1 i2 i3
    simp only [pool.Pool.admits_loop.body, e, bind_tc_ok, List.take_add_one, at', Option.toList_some, List.filterMap_append,
      List.forall_mem_append, List.forall_mem_singleton]
    step as ⟨n, kind, hn⟩
    have hn : (n, kind) = c.val[k.val] := by simpa using hn
    rw [← hn]
    refine spec_bind (find_part x n) fun r hr => ?_
    cases r with
    | none =>
      have f : find (Pool.of x).parts (.of n) = none := place_none hr
      simp [f, good, i2]; omega
    | some i =>
      have f : find (Pool.of x).parts (.of n) = some i.val := place_some hr rfl
      have hi : i.val < x.parts.val.length := by simpa [Pool.of] using lastWith_lt f
      step as ⟨n', kind', hn'⟩
      obtain ⟨-, rfl⟩ : n' = n ∧ kind' = kind := Prod.mk.inj (by rw [hn]; simpa using hn')
      step with serves_spec as ⟨b, hb⟩
      step as ⟨w, hw⟩
      refine ⟨_, rfl, by simp [hw]; omega, by simp [hw, f, ← i2, nats], ?_⟩
      simp only [Bool.and_eq_true, i3, hb, good, f]
      simp [Pool.of, hi]
  · rintro it it' ⟨out, ok'⟩ e ⟨-, i2, i3⟩
    simp only [pool.Pool.admits_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [← len] using i2, by simpa [← len] using i3⟩
  · rintro ⟨out, ok'⟩ ⟨i2, i3⟩
    dsimp only at i2 i3
    unfold Pool.admits
    cases ok'
    · rw [if_neg fun t => by simpa using i3.2 t]; simp [Matches]
    · rw [if_pos (by exact i3.1 rfl)]; simpa [Matches] using i2

theorem near_bits_spec (a : items.Near) (h : nearBits (.of a) ≤ Usize.max) : pool.near_bits a ⦃ n => n.val = nearBits (.of a) ⦄ := by
  simp only [nearBits, Near.of, nats, List.length_map] at h ⊢
  unfold pool.near_bits
  step*
theorem part_bits_spec (a : items.Part) (h : partBits (.of a) ≤ Usize.max) (hs : a.summands.val.length < lanes) :
    pool.part_bits a ⦃ n => n.val = partBits (.of a) ⦄ := by
  have := lanes_le
  have e : partBits (.of a) = 23 * (a.y.val.length * (1 + a.summands.val.length) + a.own.val.length) + nearBits (.of a.near) := by
    simp [partBits, Part.of, nats]
  rw [e] at h ⊢
  unfold pool.part_bits
  step as ⟨i, hi⟩
  have hi : i.val = 1 + a.summands.val.length := by simpa using hi
  rw [← hi] at h ⊢
  step as ⟨j, hj⟩
  have hj : j.val = a.y.val.length * i.val := by simpa using hj
  rw [← hj] at h ⊢
  step as ⟨k, hk⟩
  step as ⟨m, hm⟩
  step with near_bits_spec as ⟨n, hn⟩
  step as ⟨r, hr⟩
  scalar_tac

/-- A loop that adds f of each item. -/
theorem sum_loop {T : Type} (f : T → ℕ) (v : alloc.vec.Vec T) (body : Span × Usize → Result (ControlFlow (Span × Usize) Usize)) (s : Usize)
    (h : s.val + (v.val.map f).sum ≤ Usize.max)
    (hs : ∀ (i : Usize) it it' (t : Usize) (hi : i.val < v.val.length), nextOf it = ok (some i, it') → t.val + f v.val[i.val] ≤ Usize.max →
      body (it, t) ⦃ r => ∃ t' : Usize, r = cont (it', t') ∧ t'.val = t.val + f v.val[i.val] ⦄)
    (hd : ∀ it it' t, nextOf it = ok (none, it') → body (it, t) = ok (done t)) :
    loop body (⟨0#usize, v.len⟩, s) ⦃ r => r.val = s.val + (v.val.map f).sum ⦄ := by
  refine index_loop _ (fun k t => t.val = s.val + ((v.val.map f).take k).sum) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' t hi e j
    have hi : i.val < v.val.length := by simpa using hi
    have next : ((v.val.map f).take (i.val + 1)).sum = ((v.val.map f).take i.val).sum + f v.val[i.val] := by
      rw [List.sum_take_succ _ _ (by simpa using hi)]; simp
    have : ((v.val.map f).take (i.val + 1)).sum ≤ (v.val.map f).sum := (List.take_sublist ..).sum_le_sum (by simp)
    refine spec_mono (hs i it it' t hi e (by omega)) ?_
    rintro _ ⟨t', rfl, u⟩
    exact ⟨t', rfl, by omega⟩
  · intro it it' t e j
    rw [hd it it' t e]
    simpa [List.take_of_length_le] using j

theorem low_bits_spec (a : items.Low) (h : nearBits (.of a.near) + (a.w1.val.map (64 * ·.val.length)).sum ≤ Usize.max) :
    pool.low_bits a ⦃ n => n.val = nearBits (.of a.near) + (a.w1.val.map (64 * ·.val.length)).sum ⦄ := by
  unfold pool.low_bits pool.low_bits_loop
  step with near_bits_spec as ⟨n, hn⟩
  rw [← hn] at h ⊢
  refine sum_loop _ a.w1 _ n h (fun i it it' t hi e u => ?_) fun it it' t e => by simp [pool.low_bits_loop.body, e]
  simp only [pool.low_bits_loop.body, e, bind_tc_ok]
  step as ⟨w, hw⟩
  obtain rfl : w = a.w1.val[i.val] := by simp [hw]
  step*

theorem pool_bytes_spec (W : Words64) (x : pool.Pool) (h : (Pool.of x).bits < 2 ^ 64)
    (hs : ∀ a ∈ (Pool.of x).parts.map (·.item) ++ (Pool.of x).attempts.map (·.fresh), a.summands.length < lanes) :
    pool.Pool.bytes x ⦃ n => n.val = (Pool.of x).bits / 8 ⦄ := by
  have big := wide_max W
  have e : (Pool.of x).bits = (x.parts.val.map fun a => partBits (.of a.item)).sum + (x.gates.val.map (23 * ·.item.m.val.length)).sum +
      (x.attempts.val.map fun a => partBits (.of a.fresh) + (nearBits (.of a.low.near) + (a.low.w1.val.map (64 * ·.val.length)).sum)).sum := by
    simp [Pool.bits, Pool.of, Function.comp_def, Held.of, Attempt.of, Low.of, Gate.of, nats]
  have s1 : ∀ a ∈ x.parts.val, a.item.summands.val.length < lanes := fun a ha => by
    simpa [Part.of] using hs (.of a.item) (by simp only [Pool.of, List.map_map, List.mem_append, List.mem_map]; exact .inl ⟨a, ha, rfl⟩)
  have s2 : ∀ a ∈ x.attempts.val, a.fresh.summands.val.length < lanes := fun a ha => by
    simpa [Part.of] using hs (.of a.fresh) (by simp only [Pool.of, List.map_map, List.mem_append, List.mem_map]; exact .inr ⟨a, ha, rfl⟩)
  rw [e] at h ⊢
  unfold pool.Pool.bytes pool.Pool.bytes_loop0 pool.Pool.bytes_loop1 pool.Pool.bytes_loop2
  refine spec_bind (sum_loop (fun a => partBits (.of a.item)) x.parts _ 0#usize (by simp; omega) (fun i it it' t hi e u => ?_)
    fun it it' t e => by simp [pool.Pool.bytes_loop0.body, e]) fun b0 h0 => ?_
  · simp only [pool.Pool.bytes_loop0.body, e, bind_tc_ok]
    step as ⟨w, hw⟩
    obtain rfl : w = x.parts.val[i.val] := by simp [hw]
    refine spec_bind (part_bits_spec _ (by omega) (s1 _ (List.getElem_mem hi))) fun n hn => ?_
    step*
  simp only [UScalar.ofNatCore_val_eq, Nat.zero_add] at h0
  refine spec_bind (sum_loop (23 * ·.item.m.val.length) x.gates _ b0 (by omega) (fun i it it' t hi e u => ?_)
    fun it it' t e => by simp [pool.Pool.bytes_loop1.body, e]) fun b1 h1 => ?_
  · simp only [pool.Pool.bytes_loop1.body, e, bind_tc_ok]
    step as ⟨w, hw⟩
    obtain rfl : w = x.gates.val[i.val] := by simp [hw]
    step*
  refine spec_bind (sum_loop (fun a => partBits (.of a.fresh) + (nearBits (.of a.low.near) + (a.low.w1.val.map (64 * ·.val.length)).sum))
    x.attempts _ b1 (by omega) (fun i it it' t hi e u => ?_) fun it it' t e => by simp [pool.Pool.bytes_loop2.body, e]) fun b2 h2 => ?_
  · simp only [pool.Pool.bytes_loop2.body, e, bind_tc_ok]
    step as ⟨w, hw⟩
    obtain rfl : w = x.attempts.val[i.val] := by simp [hw]
    refine spec_bind (part_bits_spec _ (by omega) (s2 _ (List.getElem_mem hi))) fun n hn => ?_
    step as ⟨w, hw⟩
    obtain rfl : w = x.attempts.val[i.val] := by simp [hw]
    refine spec_bind (low_bits_spec _ (by omega)) fun m hm => ?_
    step*
  step as ⟨r, hr⟩
  rw [hr, h2, h1, h0]
end Refine.Yedoma.Proof
