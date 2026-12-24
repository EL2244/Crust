import Refine.Aggregate.Proof.Tests.Lists
import Rust.AggregateVerify.Funs.Tests
open aggregate_verify.api.message aggregate_verify.forms.two_layer aggregate_verify.messages

namespace Refine.Aggregate.Load.Tie
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Refine.Aggregate.Codes aggregate_verify Refine.Aggregate.Messages ControlFlow

theorem to_vec_ok (s : Slice Usize) : alloc.slice.Slice.to_vec core.clone.CloneUsize s ⦃ v => v.val = s.val ⦄ := by
  step as ⟨v, hv⟩
  rw [hv]; rfl
theorem shl_ok (n : Usize) (h : n.val ≤ 30) : (1#usize <<< n : Result Usize) ⦃ i => i.val = 2 ^ n.val ⦄ := by
  have b : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  refine spec_mono (Usize.ShiftLeft_spec 1#usize n (by omega)) fun i hi => ?_
  have : 2 ^ n.val < 2 ^ System.Platform.numBits := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [hi.1, Nat.shiftLeft_eq]
  simp only [Usize.size, Usize.numBits, UScalarTy.numBits]
  exact (congrArg (· % _) (Nat.one_mul _)).trans (Nat.mod_eq_of_lt this)

def PlacesOk (sp n ln : ℕ) (a : Array (alloc.vec.Vec Usize) 4#usize) : Prop :=
  ∀ v ∈ a.val, Within n v.val ∧ v.val ≠ [] ∧ v.val.length + sp ≤ 2 ^ ln

theorem PlacesOk.mono {sp n ln sp' ln' : ℕ} {a : Array (alloc.vec.Vec Usize) 4#usize} (h : PlacesOk sp n ln a)
    (hs : sp' ≤ sp) (hl : ln ≤ ln') : PlacesOk sp' n ln' a := fun v hv =>
  ⟨(h v hv).1, (h v hv).2.1, by have := Nat.pow_le_pow_right (show 0 < 2 by decide) hl; have := (h v hv).2.2; omega⟩

@[step] theorem coordinate_spec (i : U64) (h : i.val < 49) : messages.coordinate i ⦃ _ => True ⦄ := by
  unfold messages.coordinate
  step*

@[step] theorem test_point_spec : messages.tie_point ⦃ v => v.val.length = 49 ⦄ := by
  unfold messages.tie_point messages.tie_point_loop
  refine range_loop _ 49#usize (fun k v => v.val.length = k ∧ k ≤ 49) _ ?_ ?_ _ _ ⟨by simp, by simp⟩
  · rintro i it it' v hi ⟨h1, -⟩ e
    unfold messages.tie_point_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    have : i.val < 49 := hi
    step as ⟨j, hj⟩
    step as ⟨c⟩
    step as ⟨w, hw⟩
    exact .inl ⟨w, rfl, by simp [hw, h1], by omega⟩
  · rintro it it' v k hk ⟨h1, h2⟩ e
    unfold messages.tie_point_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    have : 49 ≤ k := hk
    exact (spec_ok _).2 ⟨_, rfl, by omega⟩

@[step] theorem fixed_pool_spec (b : Array U8 340#usize) :
    messages.fixed_pool b ⦃ r => ∀ a, r = some a → PoolOk a.val ⦄ := by
  unfold messages.fixed_pool
  step as ⟨s, hs⟩
  step as ⟨t, ht⟩
  refine spec_bind (new_ok s t) fun r hr => ?_
  rcases r with m | e
  swap
  · simp [core.result.Result.ok, br_none, res_none]
  simp only [core.result.Result.ok, br_some, bind_tc_ok]
  refine spec_bind (counting_spec b _ _ (by simp) (by simp)) fun o1 h1 => ?_
  rcases o1 with _ | m1
  · simp [br_none, res_none]
  simp only [br_some, bind_tc_ok]
  refine spec_bind (counting_spec b _ _ (by simp) (by simp)) fun o2 h2 => ?_
  rcases o2 with _ | m2
  · simp [br_none, res_none]
  simp only [br_some, bind_tc_ok]
  refine spec_bind (counting_spec b _ _ (by simp) (by simp)) fun o3 h3 => ?_
  rcases o3 with _ | m3
  · simp [br_none, res_none]
  simp only [br_some, bind_tc_ok, spec_ok, Option.some.injEq]
  rintro _ rfl
  simp [PoolOk, (hr m rfl).1, (h1 _ rfl).1, (h2 _ rfl).1, (h3 _ rfl).1]

@[step] theorem fixed_places_spec : messages.fixed_places ⦃ a => PlacesOk 64 4 8 a ⦄ := by
  unfold messages.fixed_places
  step as ⟨s, hs⟩
  refine spec_bind (to_vec_ok _) fun v hv => ?_
  step as ⟨s1, hs1⟩
  refine spec_bind (to_vec_ok _) fun v1 hv1 => ?_
  step as ⟨s2, hs2⟩
  refine spec_bind (to_vec_ok _) fun v2 hv2 => ?_
  step as ⟨s3, hs3⟩
  refine spec_bind (to_vec_ok _) fun v3 hv3 => ?_
  simp [PlacesOk, Within, hv, hv1, hv2, hv3, hs, hs1, hs2, hs3]

theorem leaf_placed_ok (spare : Usize) (w : field.E 4#usize) (pool : Slice Message) (a : Slice Usize)
    (slot : Slice (field.E 4#usize)) (row : messages.Row) (hsp : spare.val ≤ 64) (ha : Within pool.length a.val)
    (hn : a.length ≤ 2 ^ 15) (hs : slot.length ≤ 31) (hr : ∃ r, RowOk row r) :
    messages.leaf_placed spare w pool a slot row ⦃ _ => True ⦄ := by
  unfold messages.leaf_placed
  refine spec_bind (eq_table_ok _ _ hs) fun e _ => ?_
  step as ⟨b, hb⟩
  have : (if b = true then ok 0#usize else do
      let i2 ← spare + a.len
      core.cmp.Ord.min.trait_default core.cmp.OrdUsize e.len i2 : Result Usize)
      ⦃ n => n.val ≤ e.val.length ∧ (n.val = 0 ∨ a.length ≠ 0 ∧ n.val ≤ spare.val + a.length) ⦄ := by
    split
    · simp
    · rename_i hb'
      step as ⟨i, hi⟩
      step as ⟨n, hn⟩
      have : a.length ≠ 0 := fun z => hb' (by simp [hb, z])
      scalar_tac
  refine spec_bind this fun n ⟨n1, n2⟩ => ?_
  refine spec_bind zero_ok fun z _ => ?_
  unfold messages.leaf_placed_loop
  refine range_loop _ n (fun _ _ => True) _ ?_ ?_ _ _ trivial
  · intro j it it' s hj _ e
    unfold messages.leaf_placed_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok, lift]
    have := Table.saturating_sub_val j spare
    have : (core.num.Usize.saturating_sub j spare).val < a.length := by omega
    step as ⟨x, hx⟩
    have hx' : x.val < pool.length := ha x (by rw [hx]; exact List.getElem_mem _)
    step as ⟨y, hy⟩
    step as ⟨m, hm⟩
    step as ⟨ws, hw⟩
    refine spec_bind (row_at_ok _ _ hr) fun u _ => ?_
    refine spec_bind (mul_ok _ _) fun u _ => ?_
    refine spec_bind (add_assign_ok _ _) fun u _ => ?_
    simp
  · intro it it' s k _ _ e
    unfold messages.leaf_placed_loop.body
    dsimp only; rw [e]; simp

theorem value_placed_ok (spare : Usize) (w : Slice (field.E 4#usize)) (pool : Slice Message)
    (lists : Slice (alloc.vec.Vec Usize)) (slot row : Slice (field.E 4#usize)) (hsp : spare.val ≤ 64)
    (ha : ∀ v ∈ lists.val, Within pool.length v.val ∧ v.val.length ≤ 2 ^ 15) (hs : slot.length ≤ 31) :
    messages.value_placed spare w pool lists slot row ⦃ _ => True ⦄ := by
  unfold messages.value_placed
  refine spec_bind (row_new_ok _) fun x hx => ?_
  refine spec_bind zero_ok fun z _ => ?_
  step as ⟨n, hn⟩
  unfold messages.value_placed_loop
  refine range_loop _ n (fun _ _ => True) (fun _ => True) ?_ ?_ _ _ trivial
  · intro j it it' s hj _ e
    unfold messages.value_placed_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok, deref_eq]
    step as ⟨y, hy⟩
    step as ⟨v, hv⟩
    have := ha v (by rw [hv]; exact List.getElem_mem _)
    refine spec_bind (leaf_placed_ok _ _ _ _ _ _ hsp this.1 this.2 hs hx) fun u _ => ?_
    refine spec_bind (add_assign_ok _ _) fun u _ => ?_
    simp
  · intro it it' s k _ _ e
    unfold messages.value_placed_loop.body
    dsimp only; rw [e]; simp

theorem table_plain_ok (spare : Usize) (pool : Slice Message) (a : Array (alloc.vec.Vec Usize) 4#usize)
    (ln : Usize) (p : Slice (field.E 4#usize)) {sp k : ℕ} (hsp : spare.val ≤ 64) (ha : PlacesOk sp pool.length k a)
    (hk : k ≤ 12) (h : ln.val ≤ 12) (hp : p.length = 49) : messages.table_plain spare pool a ln p ⦃ _ => True ⦄ := by
  unfold messages.table_plain
  step as ⟨s, hs⟩
  refine spec_bind (table_by_ok ln s p (by simp [hs, nats]) h hp) ?_
  rintro _ ⟨w, slot, row, rfl, hl⟩
  simp only [br_some, bind_tc_ok]
  step as ⟨s1, hs1⟩
  step as ⟨s2, hs2⟩
  refine spec_bind (value_placed_ok _ _ _ _ _ _ hsp (fun v hv => ?_) (by omega)) fun u _ => by simp
  obtain ⟨a1, -, a3⟩ := ha v (by simpa [hs2] using hv)
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) hk
  exact ⟨a1, by omega⟩

theorem gives_ok (lists : Slice Picked) (want : Slice (Array U64 7#usize))
    (h : ∀ r ∈ lists.val, Owned MessageListOk r) (h4 : lists.length ≤ 4) (hw : want.length ≤ 4) :
    messages.gives lists want ⦃ _ => True ⦄ := by
  unfold messages.gives
  refine spec_bind (digests_ok _ _ h) ?_
  rintro _ ⟨v, rfl, hv⟩
  simp only [br_some, bind_tc_ok, deref_eq]
  refine spec_bind (flat_spec _ (hv ▸ h4 : v.val.length ≤ 4)) fun g _ => ?_
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFullSlice.index]
  refine spec_bind (flat_spec _ hw) fun u _ => ?_
  exact spec_bind (slice_eq_ok _ _) fun _ _ => by simp

theorem hashed_ok (pool : Slice Message) (a b : Slice Usize) (hp : PoolOk pool.val)
    (ha : Within pool.length a.val) (hb : Within pool.length b.val) (na : a.length < 2 ^ 15) (nb : b.length < 2 ^ 15) :
    messages.hashed pool a b ⦃ _ => True ⦄ := by
  unfold messages.hashed
  obtain ⟨la, ea, oa, -⟩ := spec_imp_exists (listed_spec pool a hp ha na)
  obtain ⟨lb, eb, ob, -⟩ := spec_imp_exists (listed_spec pool b hp hb nb)
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  simp only [picked_of, ea, eb, bind_tc_ok, lift]
  refine spec_bind (gives_ok _ _ (by simp [oa, ob]) (by simp) (by simp)) fun o _ => ?_
  rcases o with _ | _ | _ <;> simp only [br_some, br_none, res_none, bind_tc_ok, spec_ok, Bool.false_eq_true, if_false, if_true]
  refine spec_bind (gives_ok _ _ (by simp [oa, ob]) (by simp) (by simp)) fun o _ => ?_
  rcases o with _ | _ | _ <;> simp only [br_some, br_none, res_none, bind_tc_ok, spec_ok, Bool.false_eq_true, if_false, if_true]
  exact gives_ok _ _ (by simp [ob]) (by simp) (by simp)

theorem meets_ok (spare : Usize) (lists : Slice Picked) (pool : Slice Message)
    (a : Array (alloc.vec.Vec Usize) 4#usize) (ln : Usize) (p : Slice (field.E 4#usize)) {sp k : ℕ} (hsp : spare.val ≤ 64)
    (hl : lists.length = 4) (hT : ∀ r ∈ lists.val, Owned (Takes spare.val ln.val) r) (ha : PlacesOk sp pool.length k a)
    (hk : k ≤ 12) (h6 : 6 ≤ ln.val) (h : ln.val ≤ 12) (hp : p.length = 49) :
    messages.meets spare lists pool a ln p ⦃ _ => True ⦄ := by
  unfold messages.meets
  step as ⟨s, hs⟩
  refine spec_bind (table_with_ok spare ln lists s p hsp hl hT (by simp [hs, nats]) h6 h hp) fun o _ => ?_
  rcases o with _ | v <;> simp only [br_some, br_none, res_none, bind_tc_ok, spec_ok]
  refine spec_bind (table_plain_ok spare pool a ln p hsp ha hk h hp) fun o _ => ?_
  rcases o with _ | u <;> simp only [br_some, br_none, res_none, bind_tc_ok, spec_ok]
  exact spec_bind (eq_ok _ _) fun _ _ => by simp

theorem takes_listed {pool : Slice Message} {v : alloc.vec.Vec Usize} {sp ln : ℕ} (hp : PoolOk pool.val)
    (hv : Within pool.length v.val ∧ v.val ≠ [] ∧ v.val.length + sp ≤ 2 ^ ln) (h : ln ≤ 12) :
    picked_of pool v.slice ⦃ r => Owned (Takes sp ln) r ⦄ := by
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) h
  have e : v.slice.length = v.val.length := rfl
  have := List.length_pos_iff.2 hv.2.1
  unfold picked_of
  refine spec_bind (listed_spec pool _ hp hv.1 (by omega)) fun l ⟨a, b⟩ =>
    (spec_ok _).2 ⟨l, rfl, a, by omega, by omega⟩

theorem meets_fixed_ok (spare : Usize) (pool : Slice Message) (a : Array (alloc.vec.Vec Usize) 4#usize)
    (ln : Usize) (p : Slice (field.E 4#usize)) (hsp : spare.val ≤ 64) (hP : PoolOk pool.val)
    (ha : PlacesOk 64 pool.length 8 a) (h8 : 8 ≤ ln.val) (h : ln.val ≤ 12) (hp : p.length = 49) :
    messages.meets_fixed spare pool a ln p ⦃ _ => True ⦄ := by
  unfold messages.meets_fixed
  simp only [deref_eq]
  have ha' : PlacesOk spare.val pool.length ln.val a := ha.mono hsp h8
  step as ⟨v0, e0⟩
  refine spec_bind (takes_listed hP (ha' v0 (by rw [e0]; exact List.getElem_mem _)) h) fun l0 t0 => ?_
  step as ⟨v1, e1⟩
  refine spec_bind (takes_listed hP (ha' v1 (by rw [e1]; exact List.getElem_mem _)) h) fun l1 t1 => ?_
  step as ⟨v2, e2⟩
  refine spec_bind (takes_listed hP (ha' v2 (by rw [e2]; exact List.getElem_mem _)) h) fun l2 t2 => ?_
  step as ⟨v3, e3⟩
  refine spec_bind (takes_listed hP (ha' v3 (by rw [e3]; exact List.getElem_mem _)) h) fun l3 t3 => ?_
  step as ⟨s, hs⟩
  exact meets_ok _ _ _ _ _ _ hsp (by simp [hs]) (by simp [hs, t0, t1, t2, t3]) ha' h (by omega) h hp

theorem meets_full_ok (spare : Usize) (b : Array U8 340#usize) (ln : Usize) (p : Slice (field.E 4#usize))
    (hsp : spare.val ≤ 64) (h8 : 8 ≤ ln.val) (h : ln.val ≤ 12) (hp : p.length = 49) :
    messages.meets_full spare b ln p ⦃ _ => True ⦄ := by
  unfold messages.meets_full
  simp only [deref_eq]
  have lo : 2 ^ 8 ≤ 2 ^ ln.val := Nat.pow_le_pow_right (by decide) h8
  have hi : 2 ^ ln.val ≤ 2 ^ 12 := Nat.pow_le_pow_right (by decide) h
  refine spec_bind (made_spec b) fun o ho => ?_
  rcases o with _ | pool <;> simp only [br_some, br_none, res_none, bind_tc_ok, spec_ok]
  obtain ⟨n, hP, m0, hm0, l0⟩ := ho pool rfl
  refine spec_bind (shl_ok ln (by omega)) fun i hi2 => ?_
  step as ⟨o, ho1⟩
  rcases o with _ | indices <;> simp only [br_some, br_none, res_none, bind_tc_ok, spec_ok]
  have hs : indices.val + spare.val = 2 ^ ln.val := by simp at ho1; omega
  have pl : pool.slice.length = 133 := n
  refine spec_bind (full_spec indices (by omega)) fun v0 ⟨a1, a2⟩ => ?_
  step as ⟨s, es⟩
  refine spec_bind (to_vec_ok _) fun w hw => ?_
  refine spec_bind (upto_spec w _ _ hP (by simp [Within, hw, es, pl]) (by simp [hw, es]) pl (.inl (by simp [hw, es])))
    fun v1 ⟨b1, b2, b3⟩ => ?_
  refine spec_bind (upto_spec _ _ _ hP (by simp [Within]) (by simp) pl (.inr ⟨m0, hm0, by simp [l0]⟩))
    fun v2 ⟨c1, c2, c3⟩ => ?_
  step as ⟨s3, es3⟩
  refine spec_bind (to_vec_ok _) fun v3 hv3 => ?_
  have d : v3.val = List.replicate 77 1#usize := by rw [hv3, es3]; rfl
  have q0 : Within pool.slice.length v0.val ∧ v0.val ≠ [] ∧ v0.val.length + spare.val ≤ 2 ^ ln.val :=
    ⟨pl ▸ a2, List.length_pos_iff.1 (by omega), by omega⟩
  have q1 : Within pool.slice.length v1.val ∧ v1.val ≠ [] ∧ v1.val.length + spare.val ≤ 2 ^ ln.val :=
    ⟨b3, b1, by omega⟩
  have q2 : Within pool.slice.length v2.val ∧ v2.val ≠ [] ∧ v2.val.length + spare.val ≤ 2 ^ ln.val :=
    ⟨c3, c1, by omega⟩
  have q3 : Within pool.slice.length v3.val ∧ v3.val ≠ [] ∧ v3.val.length + spare.val ≤ 2 ^ ln.val := by
    refine ⟨fun x hx => ?_, by rw [d]; exact List.cons_ne_nil _ _, by rw [d, List.length_replicate]; omega⟩
    rw [d] at hx
    rw [List.eq_of_mem_replicate hx, pl]; decide
  step as ⟨m, hm⟩
  refine spec_bind (one_spec m 77#usize (hP m (by rw [hm]; exact List.getElem_mem _)) (by decide)) fun l3 ⟨f1, f2⟩ => ?_
  have c3 : l3.count.val = 77 := by rw [← listOf_length, f2, List.length_replicate]; rfl
  have t3 : Takes spare.val ln.val l3 := ⟨f1, by omega, by omega⟩
  step as ⟨u0, e0⟩
  obtain rfl : v0 = u0 := by simp [e0]
  refine spec_bind (takes_listed hP q0 h) fun l0 t0 => ?_
  step as ⟨u1, e1⟩
  obtain rfl : v1 = u1 := by simp [e1]
  refine spec_bind (takes_listed hP q1 h) fun l1 t1 => ?_
  step as ⟨u2, e2⟩
  obtain rfl : v2 = u2 := by simp [e2]
  refine spec_bind (takes_listed hP q2 h) fun l2 t2 => ?_
  step as ⟨s4, hs4⟩
  exact meets_ok _ _ _ _ _ _ hsp (by simp [hs4]) (by simp [hs4, t0, t1, t2, t3]) (sp := spare.val) (k := ln.val)
    (fun v hv => by
      have : v = v0 ∨ v = v1 ∨ v = v2 ∨ v = v3 := by simpa using hv
      rcases this with rfl | rfl | rfl | rfl <;> assumption) h (by omega) h hp

end Refine.Aggregate.Load.Tie

namespace Refine.Aggregate.Load
open Aeneas Aeneas.Std Result Aeneas.Std.WP aggregate_verify Refine.Aggregate.Load.Tie

theorem known_value_ok (spare : Usize) : messages.known_value spare ⦃ _ => True ⦄ := by
  unfold messages.known_value
  split
  · simp
  · split <;> simp

@[step] theorem messages_test_spec (spare : Usize) (key : Slice U64) (ln : U8) (hsp : spare.val ≤ 64)
    (hk : key.length ≤ 2 ^ 16) (h8 : 8 ≤ ln.val) : test_with spare key ln ⦃ _ => True ⦄ := by
  unfold test_with
  refine spec_bind test_bytes_spec fun b _ => ?_
  refine spec_bind (fixed_pool_spec b) fun o ho => ?_
  rcases o with _ | four <;> simp only [br_some, br_none, res_none, bind_tc_ok, spec_ok]
  have hP : PoolOk four.to_slice.val := by simpa using ho four rfl
  refine spec_bind fixed_places_spec fun a ha => ?_
  simp only [lift, bind_tc_ok]
  have l4 : four.to_slice.length = 4 := by simp
  rw [← l4] at ha
  step as ⟨v0, e0⟩
  step as ⟨v1, e1⟩
  simp only [deref_eq]
  have p0 := ha v0 (by rw [e0]; exact List.getElem_mem _)
  have p1 := ha v1 (by rw [e1]; exact List.getElem_mem _)
  refine spec_bind (hashed_ok _ _ _ hP p0.1 p1.1 (by have := p0.2.2; show v0.val.length < _; omega)
    (by have := p1.2.2; show v1.val.length < _; omega)) fun o _ => ?_
  rcases o with _ | hashed <;> simp only [br_some, br_none, res_none, bind_tc_ok, spec_ok]
  refine spec_bind test_point_spec fun q hq => ?_
  refine spec_bind (table_plain_ok _ _ _ _ _ hsp ha (by decide) (by decide) (show q.val.length = 49 from hq)) fun o _ => ?_
  rcases o with _ | sum <;> simp only [br_some, br_none, res_none, bind_tc_ok, spec_ok]
  unfold header.LARGE_LN
  try simp only [Array.to_slice_mut]
  step as ⟨i, hi⟩
  have i8 : 8 ≤ (core.convert.num.FromUsizeU8.from i).val ∧ (core.convert.num.FromUsizeU8.from i).val ≤ 12 := by
    simp [hi]; omega
  refine spec_bind (table_point_spec key _ _ hk (by unfold messages.TIE_TAG; simp) (by decide)) fun p hp => ?_
  refine spec_bind (meets_full_ok spare b _ _ hsp i8.1 i8.2 hp) fun o _ => ?_
  rcases o with _ | _ | _ <;>
    simp only [br_some, br_none, res_none, bind_tc_ok, spec_ok, Bool.false_eq_true, if_false, if_true]
  refine spec_bind (meets_fixed_ok spare _ _ _ _ hsp hP ha i8.1 i8.2 hp) fun o _ => ?_
  rcases o with _ | valued <;> simp only [br_some, br_none, res_none, bind_tc_ok, spec_ok]
  split
  · refine spec_bind (known_value_ok spare) fun o _ => ?_
    rcases o with _ | v <;> simp only [br_some, br_none, res_none, bind_tc_ok, spec_ok]
    refine spec_bind (eq_ok _ _) fun c _ => ?_
    refine spec_bind (Pₘ := fun _ => True) ?_ fun _ _ => then_some_ok _
    split <;> simp
  · exact then_some_ok _

end Refine.Aggregate.Load
