import Refine.Yedoma.Proof.Coordinator.Lists
/-! # The pass of a batch in the books -/
noncomputable section
namespace Refine.Yedoma.Proof.Coordinator
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Classical
open Refine.SeedEngine (Matches Words64)

theorem small_of_sized {o : Order} {p : Profile} (h : o.Sized p) : o.Small := by
  have := h.counts; simp only [Order.Small, lanes]; omega
theorem named_length (o : Order) : o.named.length = 2 * o.attempts.length := by
  simp [Order.named, List.length_flatMap, Nat.mul_comm]
theorem carried_le (o : Order) : o.carried.length ≤ 2 * o.attempts.length :=
  (List.length_filterMap_le ..).trans (named_length o).le
theorem named_at (o : Order) {k : ℕ} (h : k < o.attempts.length) :
    o.named[2 * k]? = some (o.attempts[k]!.1, .Kept) ∧ o.named[2 * k + 1]? = some (o.attempts[k]!.2, .Fresh) := by
  unfold Order.named
  generalize o.attempts = l at h ⊢
  induction l generalizing k with
  | nil => simp at h
  | cons a l ih =>
    cases k with
    | zero => simp
    | succ k => simpa [Nat.mul_add] using ih (by simpa using h)

variable [Engine]
omit [Engine] in
theorem lesser_min (a b : Usize) : coordinator.lesser a b ⦃ r => r.val = min a.val b.val ⦄ := by
  unfold coordinator.lesser; split <;> simp <;> scalar_tac
theorem part_at (c : coordinator.Coordinator) {i : ℕ} (h : i < c.parts.val.length) : (Books.of c).parts[i]! = .of c.parts.val[i] := by
  simp [Books.of, h]

@[step] theorem find_spec (c : coordinator.Coordinator) (x : items.Name) :
    coordinator.Coordinator.find c x ⦃ o => o.map (·.val) = (Books.of c).find (.of x) ∧ ∀ i ∈ o, i.val < c.parts.val.length ⦄ := by
  unfold coordinator.Coordinator.find coordinator.Coordinator.find_loop
  refine index_loop _ (fun j o => o.map (·.val) = lastWith (·.name = .of x) ((c.parts.val.map Known.of).take j) ∧ ∀ i ∈ o, i.val < j)
    _ _ _ _ (by simp) (by simp [lastWith]) ?_ ?_
  · rintro j it it' o hj e ⟨ho, hb⟩
    have hj : j.val < c.parts.val.length := by simpa using hj
    simp only [coordinator.Coordinator.find_loop.body, e, bind_tc_ok]
    step as ⟨k, hk⟩
    step as ⟨b, h⟩
    rw [take_map_succ _ hj, lastWith_concat, ← hk]
    split
    · next q => exact spec_of_eq rfl ⟨_, rfl, by simp [Known.of, h.1 q, hj.le], by simp⟩
    · next q => exact spec_of_eq rfl ⟨_, rfl, by simp [Known.of, mt h.2 q, ho], fun i hi => by have := hb i hi; omega⟩
  · rintro it it' o e ⟨ho, hb⟩
    simp only [coordinator.Coordinator.find_loop.body, e, bind_tc_ok]
    exact spec_of_eq rfl ⟨_, rfl, by rw [ho, List.take_of_length_le (by simp)]; rfl, by simpa using hb⟩

theorem note_parts_spec (hw : Words64) (c : coordinator.Coordinator) (o : items.Order) (s : items.Seen) (k : profile.Kind)
    (l : Slice items.New) (good : Slice Bool) (hp : (prof c).Valid) (ho : (Order.of o).Small) (hl : l.val.map New.of = (Order.of o).news k)
    (hn : l.val.length ≤ 64) (hg : good.val.length = l.val.length) (h : c.parts.val.length < 2 ^ 51) :
    coordinator.Coordinator.note_parts c o s k l good ⦃ c' => ∃ v, c' = { c with parts := v } ∧ v.val.length ≤ c.parts.val.length + 64 ∧
      v.val.map Known.of = (Books.of c).parts ++ (Books.of c).made (prof c) (.of o) (.of s) k good.val ⦄ := by
  have M := wide hw
  have len : ((Order.of o).news k).length = l.val.length := by rw [← hl, List.length_map]
  unfold coordinator.Coordinator.note_parts coordinator.Coordinator.note_parts_loop
  refine index_loop _ (fun j x => ∃ v, x = { c with parts := v } ∧ v.val.length ≤ c.parts.val.length + j ∧
    v.val.map Known.of = (Books.of c).parts ++ ((((Order.of o).news k).zipIdx.take j).filter (good.val[·.2]!)).map fun x =>
      ⟨⟨s.digest, (Order.of o).index k x.2⟩, ⟨s.rid, (Order.of o).index k x.2, c.preparers, o.online⟩, k, x.1,
        (prof c).bitSlot x.2 ((Order.of o).news k).length, .locked⟩) _ _ _ _ (by simp) ⟨c.parts, rfl, le_rfl, by simp [Books.of]⟩ ?_ ?_
  · rintro j it it' _ hj e ⟨v, rfl, hv, hm⟩
    have hj : j.val < l.val.length := by simpa using hj
    simp only [coordinator.Coordinator.note_parts_loop.body, e, bind_tc_ok]
    step with ((((onProfiles hw).2.2 c.group.profile).2.2.2 hp).2.2.2 j l.len).2 (by simp; omega) as ⟨b, hb⟩
    step with (((onOrders hw).2.2 o ho).2.2.2.1 j (by omega)).1 k as ⟨i, hi⟩
    step as ⟨m, hm'⟩
    have at_j : ((Order.of o).news k).zipIdx[j.val]'(by simpa [len] using hj) = (New.of l.val[j.val], j.val) := by simp [← hl]
    have gj : good.val[j.val]! = m := by rw [hm']; exact getElem!_pos ..
    rw [List.take_succ_eq_append_getElem (by simpa [len] using hj), at_j, List.filter_append, List.map_append, ← List.append_assoc, ← hm]
    split
    · next q =>
      step as ⟨n, hn⟩
      step as ⟨w, hw⟩
      refine ⟨_, rfl, w, rfl, by simp [hw]; omega, ?_⟩
      rw [List.filter_cons_of_pos (by simpa only [gj] using q), hw]
      simp [Known.of, Name.of, Origin.of, Pool.State.of, hi, hb, hn, len]
    · next q => exact spec_of_eq rfl ⟨_, rfl, v, rfl, by omega, by rw [List.filter_cons_of_neg (by simpa only [gj] using q)]; simp⟩
  · rintro it it' _ e ⟨v, rfl, hv, hm⟩
    simp only [coordinator.Coordinator.note_parts_loop.body, e, bind_tc_ok]
    refine spec_of_eq rfl ⟨_, rfl, v, rfl, by simp at hv; omega, ?_⟩
    rw [hm, List.take_of_length_le (by simp [len])]; rfl

theorem take_part_spec (c : coordinator.Coordinator) (x : items.Name) :
    coordinator.Coordinator.take_part c x ⦃ r c' => ∃ v, c' = { c with parts := v } ∧ v.val.length ≤ c.parts.val.length ∧
      let B := Books.of c
      r.map Known.of = (B.find (.of x)).map (B.parts[·]!) ∧ v.val.map Known.of = (B.find (.of x)).elim B.parts (swapOut B.parts) ⦄ := by
  unfold coordinator.Coordinator.take_part
  step as ⟨f, hf, hb⟩
  cases f with
  | none => exact spec_of_eq rfl ⟨c.parts, rfl, le_rfl, by simp [← hf], by rw [← hf]; rfl⟩
  | some i =>
    have hi := hb i rfl
    dsimp only
    step with swap_remove_spec _ _ i hi as ⟨k, v, hk, hv⟩
    exact ⟨v, rfl, hv ▸ swapOut_le .., by simp only [← hf, Option.map_some, part_at c hi, hk],
      by simp only [← hf, Option.map_some, Option.elim_some, hv, ← swapOut_map]; rfl⟩

omit [Engine] in
theorem map_set_state (l : List coordinator.Known) {i : ℕ} (h : i < l.length) (s : pool.State) :
    (l.set i { l[i] with state := s }).map Known.of = (l.map Known.of).modify i ({ · with state := .of s }) := by
  rw [List.modify_eq_set, List.map_set]; simp [h, Known.of]

theorem bind_spec (hw : Words64) (c : coordinator.Coordinator) (o : items.Order) (s : items.Seen) (k : Usize) (hp : (prof c).Valid)
    (ho : (Order.of o).Sized (prof c)) (hk : k.val < o.attempts.val.length) (ha : s.attempts.val.length = o.attempts.val.length) :
    coordinator.Coordinator.bind c o s k ⦃ r c' => ∃ v, c' = { c with parts := v } ∧ v.val.length ≤ c.parts.val.length ∧
      (r.map Ready.of, Books.of c') = (Books.of c).bind (prof c) (.of o) (.of s) k.val ⦄ := by
  have O := (onOrders hw).2.2 o (small_of_sized ho)
  have len : (Order.of o).attempts.length = o.attempts.val.length := by simp [Order.of]
  have n64 := ho.counts
  obtain ⟨e0, e1⟩ := named_at (Order.of o) (k := k.val) (by omega)
  have small : ∀ y : Named × profile.Kind, y ∈ (Order.of o).named → ∀ i, y.1 = .new i → i < 2 ^ 32 := fun y hy i e => by
    have := ho.range y hy
    rw [e] at this
    have : ((Order.of o).news y.2).length ≤ 64 := by unfold Order.news; split <;> omega
    omega
  unfold coordinator.Coordinator.bind
  step with (O.2.2.2.1 k (by omega)).1 .Low as ⟨i, hi⟩
  step with O.2.2.2.2.1 s.digest k 0#usize _ (by simp) e0 (small _ (List.mem_of_getElem? e0)) as ⟨first, h0⟩
  step with O.2.2.2.2.1 s.digest k 1#usize _ (by simp) e1 (small _ (List.mem_of_getElem? e1)) as ⟨n, h1⟩
  step with take_part_spec as ⟨fresh, c1, v, e, hv, hf, hm⟩
  subst e
  step as ⟨b, hb⟩
  step as ⟨f, hg, hbound⟩
  have good : (Outcomes.of s).attempts[k.val]! = b := by rw [hb]; exact getElem!_pos ..
  have books : Books.of { c with parts := v } =
      ((Books.of c).find (.of n)).elim (Books.of c) fun i => { Books.of c with parts := swapOut (Books.of c).parts i } := by
    cases e : (Books.of c).find (.of n) <;> rw [e] at hm <;> simp only [Books.of] at hm ⊢ <;> rw [hm] <;> rfl
  have dg : (Outcomes.of s).digest = s.digest := rfl
  simp only [Books.bind, dg, ← h0, ← h1, good, ← books, ← hg]
  cases b
  · exact spec_of_eq rfl ⟨v, rfl, hv, rfl⟩
  cases fresh with
  | none =>
    have : (Books.of c).find (.of n) = none := by simpa using hf
    exact spec_of_eq rfl ⟨v, rfl, hv, by rw [this]; rfl⟩
  | some x =>
    obtain ⟨j, hj, hx⟩ : ∃ j, (Books.of c).find (.of n) = some j ∧ (Books.of c).parts[j]! = Known.of x := by
      simpa only [Option.map_some, Option.map_eq_some_iff] using hf.symm
    cases f with
    | none => exact spec_of_eq rfl ⟨v, rfl, hv, by rw [hj]; rfl⟩
    | some a =>
      have ha : a.val < v.val.length := hbound a rfl
      simp only [if_true]
      step as ⟨y, hy⟩
      step with ((((onProfiles hw).2.2 c.group.profile).2.2.2 hp).2.2.2 k o.attempts.len).2 (by simp; omega) as ⟨t, ht⟩
      step as ⟨z, back, hz, hback⟩
      refine ⟨_, rfl, by simp [hback, hv], ?_⟩
      have ky := part_at { c with parts := v } ha
      simp only [hj, Option.map_some, hx, ky, Prod.mk.injEq, Option.some.injEq]
      refine ⟨by simp [Ready.of, Facts.of, Known.of, Name.of, New.of, nats, hi, ht, hy, len, Outcomes.of], ?_⟩
      simp only [Books.of, Books.mark, hback, hz, alloc.vec.Vec.set_val_eq, map_set_state _ ha, Pool.State.of, Name.of, hi]

theorem bind_all_spec (hw : Words64) (c : coordinator.Coordinator) (o : items.Order) (s : items.Seen) (hp : (prof c).Valid)
    (ho : (Order.of o).Sized (prof c)) (ha : s.attempts.val.length = o.attempts.val.length) (hv : c.counts.void.val < 2 ^ 63) :
    coordinator.Coordinator.bind_all c o s ⦃ r c' => ∃ v u, c' = { c with parts := v, counts := u } ∧ r.val.length ≤ 64 ∧
      (r.val.map Ready.of, Books.of c') = (Books.of c).bindAll (prof c) (.of o) (.of s) ⦄ := by
  have len : (Order.of o).attempts.length = o.attempts.val.length := by simp [Order.of]
  have n64 := ho.counts
  unfold coordinator.Coordinator.bind_all coordinator.Coordinator.bind_all_loop Books.bindAll
  refine index_loop _ (fun j x => ∃ v u, x.1 = { c with parts := v, counts := u } ∧ x.2.val.length ≤ j ∧
    u.void.val ≤ c.counts.void.val + j ∧ (x.2.val.map Ready.of, Books.of x.1) = (List.range j).foldl (init := ([], Books.of c))
      fun (out, B) k => match B.bind (prof c) (.of o) (.of s) k with
        | (some r, B) => (out ++ [r], B)
        | (none, B) => (out, { B with counts.void := B.counts.void + 1 })) _ _ _ _ (by simp)
    ⟨c.parts, c.counts, rfl, by simp, by simp, by simp⟩ ?_ ?_
  · rintro j it it' ⟨_, out⟩ hj e ⟨v, u, rfl, hl, hu, hm⟩
    dsimp only at hl hm
    have hj : j.val < o.attempts.val.length := by simpa using hj
    have := usize_big
    simp only [coordinator.Coordinator.bind_all_loop.body, e, bind_tc_ok]
    step with bind_spec hw { c with parts := v, counts := u } o s j hp ho hj ha as ⟨r, c1, v', e1, _, hb⟩
    subst e1
    rw [List.range_succ, List.foldl_concat, ← hm]
    dsimp only
    rw [← hb]
    cases r with
    | none =>
      dsimp only
      step as ⟨n, hn⟩
      exact ⟨_, rfl, v', _, rfl, by dsimp only; omega, by dsimp only; omega, by simp [Books.of, Used.of, hn]⟩
    | some r =>
      dsimp only
      step as ⟨w, hw⟩
      exact ⟨_, rfl, v', _, rfl, by simp [hw]; omega, by omega, by simp [hw]⟩
  · rintro it it' ⟨_, out⟩ e ⟨v, u, rfl, hl, -, hm⟩
    simp only [coordinator.Coordinator.bind_all_loop.body, e, bind_tc_ok]
    exact spec_of_eq rfl ⟨_, rfl, v, u, rfl, by simp at hl; omega, by
      rw [len]
      refine hm.trans (congrFun (congrFun (congrArg _ (funext₂ fun x k => ?_)) _) _)
      dsimp only
      rcases Books.bind (prof c) x.2 (.of o) (.of s) k with ⟨_ | r, B⟩ <;> rfl⟩

theorem free_locked_spec (c : coordinator.Coordinator) : coordinator.Coordinator.free_locked c ⦃ c' => ∃ v, c' = { c with parts := v } ∧
    v.val.map Known.of = (c.parts.val.map Known.of).map fun x => if x.state = .locked then { x with state := .free } else x ⦄ := by
  unfold coordinator.Coordinator.free_locked coordinator.Coordinator.free_locked_loop
  have : loop (fun (x : Span × alloc.vec.Vec coordinator.Known) => coordinator.Coordinator.free_locked_loop.body x.1 x.2)
      (⟨0#usize, c.parts.len⟩, c.parts) ⦃ v => v.val.map Known.of =
        (c.parts.val.map Known.of).map fun x => if x.state = .locked then { x with state := .free } else x ⦄ := by
    refine index_loop _ (fun j v => v.val.map Known.of = (c.parts.val.map Known.of).mapIdx fun i x =>
      if i < j ∧ x.state = .locked then { x with state := .free } else x) _ _ _ _ (by simp)
      (List.ext_getElem (by simp) (by simp)) ?_ ?_
    · intro j it it' v hj e hv
      have hl : v.val.length = c.parts.val.length := by simpa using congrArg List.length hv
      have hj : j.val < v.val.length := by simpa [hl] using hj
      have now : Known.of v.val[j.val] = Known.of (c.parts.val[j.val]'(hl ▸ hj)) := by
        have := List.getElem_of_eq hv (i := j.val) (by simpa using hj)
        rw [List.getElem_map] at this
        simpa using this
      simp only [coordinator.Coordinator.free_locked_loop.body, e, bind_tc_ok]
      step as ⟨x, hx⟩
      step as ⟨b, hb⟩
      have st : b = true ↔ (Known.of (c.parts.val[j.val]'(hl ▸ hj))).state = .locked := by rw [← now, hb, hx]; rfl
      split
      · next q =>
        step as ⟨z, back, hz, hback⟩
        refine ⟨_, rfl, ?_⟩
        rw [hback, hz, alloc.vec.Vec.set_val_eq, map_set_state _ hj, hv]
        refine List.ext_getElem (by simp) fun i h1 h2 => ?_
        by_cases ij : j.val = i
        · subst ij; simp [st.1 q, Pool.State.of]
        · simp [ij, show i ≤ j.val ↔ i < j.val by omega]
      · next q =>
        refine spec_of_eq rfl ⟨_, rfl, hv.trans (List.ext_getElem (by simp) fun i h1 h2 => ?_)⟩
        by_cases ij : j.val = i
        · subst ij; simp [mt st.2 q]
        · simp [show i ≤ j.val ↔ i < j.val by omega]
    · intro it it' v e hv
      simp only [coordinator.Coordinator.free_locked_loop.body, e, bind_tc_ok]
      refine spec_of_eq rfl ⟨_, rfl, hv.trans (List.ext_getElem (by simp) fun i h1 h2 => ?_)⟩
      simp [show i < c.parts.val.length by simpa using h1]
  step with this as ⟨v, hv⟩
  exact ⟨v, rfl, hv⟩

omit [Engine] in
theorem pass_loop_spec (hw : Words64) (g : Tag) (o : items.Order) (ho : (Order.of o).Small) (h : o.gates.val ≤ 64) (v : alloc.vec.Vec items.Name)
    (hv : v.val = []) : coordinator.Coordinator.pass_loop ⟨0#usize, o.gates⟩ g o.online o.kept o.fresh o.attempts o.gates v ⦃ r =>
      r.val.map Name.of = (List.range o.gates.val).map fun i => ⟨g, (Order.of o).gate i⟩ ⦄ := by
  unfold coordinator.Coordinator.pass_loop
  refine index_loop _ (fun j v => v.val.map Name.of = (List.range j).map fun i => ⟨g, (Order.of o).gate i⟩) _ _ _ _ (by simp)
    (by simp [hv]) ?_ ?_
  · intro j it it' v hj e hv
    have : v.val.length = j.val := by simpa using congrArg List.length hv
    have := usize_big
    simp only [coordinator.Coordinator.pass_loop.body, e, bind_tc_ok]
    step with (((onOrders hw).2.2 o ho).2.2.2.1 j (by omega)).2 as ⟨i, hi⟩
    step as ⟨w, hw⟩
    exact ⟨_, rfl, by rw [hw, List.map_append, hv]; simp [List.range_succ, Name.of, hi]⟩
  · intro it it' v e hv
    simp only [coordinator.Coordinator.pass_loop.body, e, bind_tc_ok]
    exact spec_of_eq rfl ⟨_, rfl, hv⟩

theorem pass_spec (hw : Words64) (c : coordinator.Coordinator) (w : coordinator.Work) (s : items.Seen) (hp : (prof c).Valid)
    (hc : c.work = some w) (ho : (Order.of w.order).Sized (prof c)) (hl : Loose (.of c))
    (hk : s.kept.val.length = w.order.kept.val.length) (hf : s.fresh.val.length = w.order.fresh.val.length)
    (ha : s.attempts.val.length = w.order.attempts.val.length) :
    coordinator.Coordinator.pass c s ⦃ c' => Holds c' { c with work := none } ((Books.of c).pass (prof c) (.of w.order) (.of s)) ⦄ := by
  have h1 : c.parts.val.length < 2 ^ 50 := by simpa [Books.of] using hl.1 (Books.of c).parts.length (by simp)
  have h2 : c.gates.val.length < 2 ^ 50 := by simpa [Books.of] using hl.1 (Books.of c).gates.length (by simp)
  have h3 : c.ready.val.length < 2 ^ 50 := by simpa [Books.of] using hl.1 (Books.of c).ready.length (by simp)
  have h4 : c.counts.void.val < 2 ^ 63 := hl.2 (Books.of c).counts.void (by simp)
  have n64 := ho.counts
  simp only [Order.of, List.length_map] at n64
  have sm := small_of_sized ho
  unfold coordinator.Coordinator.pass
  simp only [hc, core.option.Option.take, uncurry_apply_pair]
  step with note_parts_spec hw { c with work := none } w.order s .Kept w.order.kept.deref s.kept.deref hp sm (by simp [Order.news, Order.of])
    (by rw [deref_val]; omega) (by simpa using hk) (by dsimp only; omega) as ⟨v1, c1, e1, l1, m1⟩
  subst e1
  step with note_parts_spec hw { c with work := none, parts := v1 } w.order s .Fresh w.order.fresh.deref s.fresh.deref hp sm (by simp [Order.news, Order.of])
    (by rw [deref_val]; omega) (by simpa using hf) (by dsimp only at l1 ⊢; omega) as ⟨v2, c2, e2, l2, m2⟩
  subst e2
  step with bind_all_spec hw { c with work := none, parts := v2 } w.order s hp ho ha h4 as ⟨r, c3, v3, u, e3, l3, m3⟩
  subst e3
  step with ahead_of_spec hw coordinator.Ready.Insts.CoreMarkerCopy (fun _ => rfl) r.deref c.ready.deref (by simp only [deref_val]; omega) as ⟨v4, m4⟩
  step with free_locked_spec as ⟨v5, c5, e5, m5⟩
  subst e5
  step with pass_loop_spec hw s.digest w.order sm n64.2.2.2 _ (with_capacity_val w.order.gates) as ⟨g, m6⟩
  have : g.val.length = w.order.gates.val := by simpa using congrArg List.length m6
  step with ahead_of_spec hw items.Name.Insts.CoreMarkerCopy (fun _ => rfl) g.deref c.gates.deref (by simp only [deref_val]; omega) as ⟨v7, m7⟩
  refine ⟨?_, rfl⟩
  have start : Books.of { c with work := none, parts := v2 } = { Books.of c with parts := ((Books.of c).parts ++
      (Books.of c).made (prof c) (.of w.order) (.of s) .Kept (Outcomes.of s).kept ++
      (Books.of c).made (prof c) (.of w.order) (.of s) .Fresh (Outcomes.of s).fresh) } := by
    simp only [Books.of, deref_val] at m1 m2 ⊢
    rw [m2, m1]; rfl
  rw [start] at m3
  unfold Books.pass
  rw [← m3]
  simp only [Books.of, m4, m5, m7, deref_val, List.map_append, List.map_reverse, m6]
  rfl

end Refine.Yedoma.Proof.Coordinator
