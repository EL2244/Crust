import Refine.Yedoma.Proof.Coordinator.Pass
/-! # The end of a batch in the books -/
noncomputable section
namespace Refine.Yedoma.Proof.Coordinator
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Classical
open Refine.SeedEngine (Matches Words64)
variable [Engine]

theorem carried_spec (hw : Words64) (c : coordinator.Coordinator) (o : items.Order) (ho : (Order.of o).Sized (prof c)) :
    coordinator.Coordinator.carried c o ⦃ r => r.val.map (fun a => (Origin.of a.1, New.of a.2)) = (Books.of c).carried (.of o) ∧
      r.val.length ≤ 128 ⦄ := by
  unfold coordinator.Coordinator.carried coordinator.Coordinator.carried_loop
  step with (((onOrders hw).2.2 o) (small_of_sized ho)).2.1 as ⟨names, hn⟩
  have len : names.val.length ≤ 128 := by
    have := carried_le (Order.of o); have := ho.counts; rw [← hn, List.length_map] at *; omega
  refine index_loop _ (fun j v => v.val.length ≤ j ∧ v.val.map (fun a => (Origin.of a.1, New.of a.2)) =
    ((names.val.map fun a => (Name.of a.1, a.2)).take j).filterMap fun x =>
      ((Books.of c).find x.1).map fun i => ((Books.of c).parts[i]!.origin, (Books.of c).parts[i]!.new)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro j it it' v hj e ⟨hl, hv⟩
    have hj : j.val < names.val.length := by simpa using hj
    have := usize_big
    simp only [coordinator.Coordinator.carried_loop.body, e, bind_tc_ok]
    step as ⟨n, k, hx⟩
    step as ⟨f, hf, hb⟩
    rw [take_map_succ _ hj, ← hx, List.filterMap_append, ← hv]
    cases f with
    | none => exact spec_of_eq rfl ⟨_, rfl, by omega, by simp [← hf]⟩
    | some i =>
      have hi := hb i rfl
      dsimp only
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step as ⟨w, hw⟩
      exact ⟨_, rfl, by simp [hw]; omega, by
        simp only [hw, ← hf, Option.map_some, List.filterMap_cons, part_at c hi, hx, hy]; simp [Known.of]⟩
  · rintro it it' v e ⟨hl, hv⟩
    simp only [coordinator.Coordinator.carried_loop.body, e, bind_tc_ok]
    refine spec_of_eq rfl ⟨_, rfl, ?_, by simp at hl; omega⟩
    rw [hv, List.take_of_length_le (by simp), hn]; rfl

theorem give_up_spec (hw : Words64) (c : coordinator.Coordinator) (g : Tag) (n : Usize) (h : c.stale.val.length + n.val < 2 ^ 60) :
    coordinator.Coordinator.give_up c g n ⦃ c' => ∃ v, c' = { c with stale := v } ∧ v.val.map (fun x => (Name.of x.1, x.2)) =
      (Books.of c).stale ++ (List.range n.val).map fun i => (⟨g, i⟩, c.preparers) ⦄ := by
  have M := wide hw
  unfold coordinator.Coordinator.give_up coordinator.Coordinator.give_up_loop
  refine index_loop _ (fun j s => ∃ v, s = { c with stale := v } ∧ v.val.map (fun x => (Name.of x.1, x.2)) =
    (Books.of c).stale ++ (List.range j).map fun i => (⟨g, i⟩, c.preparers)) _ _ _ _ (by simp) ⟨c.stale, rfl, by simp [Books.of]⟩ ?_ ?_
  · rintro j it it' _ hj e ⟨v, rfl, hv⟩
    have := congrArg List.length hv
    simp [Books.of] at this
    simp only [coordinator.Coordinator.give_up_loop.body, e, bind_tc_ok]
    step as ⟨w, hw⟩
    exact ⟨_, rfl, w, rfl, by rw [hw, List.map_append, hv]; simp [List.range_succ, Name.of]⟩
  · rintro it it' _ e h
    simp only [coordinator.Coordinator.give_up_loop.body, e, bind_tc_ok]
    exact spec_of_eq rfl ⟨_, rfl, h⟩

theorem drop_gates_spec (c : coordinator.Coordinator) (g : Option Tag) :
    coordinator.Coordinator.drop_gates c g ⦃ c' => ∃ v, c' = { c with gates := v } ∧
      v.val.map Name.of = (c.gates.val.map Name.of).filter (g ≠ some ·.batch) ⦄ := by
  unfold coordinator.Coordinator.drop_gates coordinator.Coordinator.drop_gates_loop
  simp only [take_vec, bind_tc_ok]
  have : loop (fun (x : Span × alloc.vec.Vec items.Name) => coordinator.Coordinator.drop_gates_loop.body g c.gates x.1 x.2)
      (⟨0#usize, c.gates.len⟩, alloc.vec.Vec.new _) ⦃ v => v.val.map Name.of = (c.gates.val.map Name.of).filter (g ≠ some ·.batch) ⦄ := by
    refine index_loop _ (fun j v => v.val.length ≤ j ∧ v.val.map Name.of = ((c.gates.val.map Name.of).take j).filter (g ≠ some ·.batch))
      _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro j it it' v hj e ⟨hl, hv⟩
      have hj : j.val < c.gates.val.length := by simpa using hj
      have := c.gates.property
      simp only [coordinator.Coordinator.drop_gates_loop.body, e, bind_tc_ok]
      step as ⟨x, hx⟩
      rw [within_eq, take_map_succ _ hj, ← hx, List.filter_append, ← hv]
      by_cases q : g = some x.batch
      · exact spec_of_eq (by simp [q]; rfl) ⟨_, rfl, by omega, by simp [q, Name.of]⟩
      · simp only [q, decide_false, bind_tc_ok, Bool.false_eq_true, if_false]
        step as ⟨y, hy⟩
        step as ⟨w, hw⟩
        exact ⟨_, rfl, by simp [hw]; omega, by simp [hw, q, hy.trans hx.symm, Name.of]⟩
    · rintro it it' v e ⟨-, hv⟩
      simp only [coordinator.Coordinator.drop_gates_loop.body, e, bind_tc_ok]
      exact spec_of_eq rfl ⟨_, rfl, by rw [hv, List.take_of_length_le (by simp)]⟩
  step with this as ⟨v, hv⟩
  exact ⟨v, rfl, hv⟩

theorem drop_ready_spec (c : coordinator.Coordinator) (g : Option Tag) :
    coordinator.Coordinator.drop_ready c g ⦃ c' => ∃ v, c' = { c with ready := v } ∧
      v.val.map Ready.of = (c.ready.val.map Ready.of).filter (g ≠ some ·.name.batch) ⦄ := by
  unfold coordinator.Coordinator.drop_ready coordinator.Coordinator.drop_ready_loop
  simp only [take_vec, bind_tc_ok]
  have : loop (fun (x : Span × alloc.vec.Vec coordinator.Ready) => coordinator.Coordinator.drop_ready_loop.body g c.ready x.1 x.2)
      (⟨0#usize, c.ready.len⟩, alloc.vec.Vec.new _) ⦃ v =>
        v.val.map Ready.of = (c.ready.val.map Ready.of).filter (g ≠ some ·.name.batch) ⦄ := by
    refine index_loop _ (fun j v => v.val.length ≤ j ∧
      v.val.map Ready.of = ((c.ready.val.map Ready.of).take j).filter (g ≠ some ·.name.batch)) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro j it it' v hj e ⟨hl, hv⟩
      have hj : j.val < c.ready.val.length := by simpa using hj
      have := c.ready.property
      simp only [coordinator.Coordinator.drop_ready_loop.body, e, bind_tc_ok]
      step as ⟨x, hx⟩
      rw [within_eq, take_map_succ _ hj, ← hx, List.filter_append, ← hv]
      by_cases q : g = some x.name.batch
      · exact spec_of_eq (by simp [q]; rfl) ⟨_, rfl, by omega, by simp [q, Name.of, Ready.of]⟩
      · simp only [q, decide_false, bind_tc_ok, Bool.false_eq_true, if_false]
        step as ⟨y, hy⟩
        step as ⟨w, hw⟩
        exact ⟨_, rfl, by simp [hw]; omega, by simp [hw, q, hy.trans hx.symm, Name.of, Ready.of]⟩
    · rintro it it' v e ⟨-, hv⟩
      simp only [coordinator.Coordinator.drop_ready_loop.body, e, bind_tc_ok]
      exact spec_of_eq rfl ⟨_, rfl, by rw [hv, List.take_of_length_le (by simp)]⟩
  step with this as ⟨v, hv⟩
  exact ⟨v, rfl, hv⟩

/-- A part that a failure drops. -/
def Lost (l : List (Name × profile.Kind)) (x : Known) : Prop := x.state = .locked ∨ (x.name, x.kind) ∈ l
theorem drop_parts_spec (hw : Words64) (c : coordinator.Coordinator) (g : Option Tag) (l : Slice (items.Name × profile.Kind))
    (h : c.stale.val.length + c.parts.val.length < 2 ^ 60) :
    coordinator.Coordinator.drop_parts c g l ⦃ c' => ∃ v w, c' = { c with parts := v, stale := w } ∧
      let m := l.val.map fun a => (Name.of a.1, a.2)
      v.val.map Known.of = (c.parts.val.map Known.of).filter (fun x => ¬ Lost m x ∧ g ≠ some x.name.batch) ∧
      w.val.map (fun x => (Name.of x.1, x.2)) =
        (Books.of c).stale ++ ((c.parts.val.map Known.of).filter (Lost m ·)).map (·.name, c.preparers) ⦄ := by
  have M := wide hw
  unfold coordinator.Coordinator.drop_parts coordinator.Coordinator.drop_parts_loop
  simp only [take_vec, bind_tc_ok]
  generalize hm : (l.val.map fun a => (Name.of a.1, a.2)) = m
  have : loop (fun (x : Span × alloc.vec.Vec coordinator.Known × alloc.vec.Vec (items.Name × U32)) =>
      coordinator.Coordinator.drop_parts_loop.body c.preparers g l c.parts x.1 x.2.1 x.2.2)
      (⟨0#usize, c.parts.len⟩, alloc.vec.Vec.new _, c.stale) ⦃ v w =>
      v.val.map Known.of = (c.parts.val.map Known.of).filter (fun x => ¬ Lost m x ∧ g ≠ some x.name.batch) ∧
      w.val.map (fun x => (Name.of x.1, x.2)) =
        (Books.of c).stale ++ ((c.parts.val.map Known.of).filter (Lost m ·)).map (·.name, c.preparers) ⦄ := by
    refine index_loop _ (fun j x => x.1.val.length ≤ j ∧ x.2.val.length ≤ c.stale.val.length + j ∧
      x.1.val.map Known.of = ((c.parts.val.map Known.of).take j).filter (fun x => ¬ Lost m x ∧ g ≠ some x.name.batch) ∧
      x.2.val.map (fun x => (Name.of x.1, x.2)) =
        (Books.of c).stale ++ (((c.parts.val.map Known.of).take j).filter (Lost m ·)).map (·.name, c.preparers))
      _ _ _ _ (by simp) (by simp [Books.of]) ?_ ?_
    · rintro j it it' ⟨v, w⟩ hj e ⟨hl, hl', hv, hw⟩
      dsimp only at hl hl' hv hw
      have hj : j.val < c.parts.val.length := by simpa using hj
      simp only [coordinator.Coordinator.drop_parts_loop.body, e, bind_tc_ok]
      step as ⟨x, hx⟩
      step as ⟨b, hb⟩
      rw [take_map_succ _ hj, ← hx, List.filter_append, List.filter_append, List.map_append, ← List.append_assoc, ← hv, ← hw]
      have lost : Lost m (Known.of x) → ∀ y, y = x → (do let v2 ← alloc.vec.Vec.push w (y.name, c.preparers); ok (cont (it', v, v2)) :
          Result (ControlFlow _ (alloc.vec.Vec coordinator.Known × alloc.vec.Vec (items.Name × U32)))) ⦃ r => ∃ s', r = cont (it', s') ∧
          s'.1.val.length ≤ j.val + 1 ∧ s'.2.val.length ≤ c.stale.val.length + (j.val + 1) ∧
          s'.1.val.map Known.of = v.val.map Known.of ++ [Known.of x].filter (fun x => ¬ Lost m x ∧ g ≠ some x.name.batch) ∧
          s'.2.val.map (fun x => (Name.of x.1, x.2)) =
            w.val.map (fun x => (Name.of x.1, x.2)) ++ ([Known.of x].filter (Lost m ·)).map (·.name, c.preparers) ⦄ := by
        rintro q _ rfl
        step as ⟨u, hu⟩
        exact ⟨_, rfl, by dsimp only; omega, by simp [hu]; omega, by simp [q], by simp [q, hu]; rfl⟩
      split
      · next q =>
        step as ⟨y, hy⟩
        exact lost (.inl (hb.1 q)) y (hy.trans hx.symm)
      · next q =>
        step as ⟨y, hy⟩
        obtain rfl : y = x := hy.trans hx.symm
        step with carries_spec as ⟨b1, h1⟩
        rw [hm] at h1
        split
        · next q1 =>
          step as ⟨z, hz⟩
          exact lost (.inr (h1.1 q1)) z (hz.trans hx.symm)
        · next q1 =>
          have nl : ¬ Lost m (Known.of y) := fun h => h.elim (fun h => q (hb.2 h)) fun h => q1 (h1.2 h)
          step as ⟨z, hz⟩
          obtain rfl : z = y := hz.trans hx.symm
          rw [within_eq]
          by_cases q2 : g = some z.name.batch
          · exact spec_of_eq (by simp [q2]; rfl)
              ⟨_, rfl, by dsimp only; omega, by dsimp only; omega, by simp [q2, Known.of, Name.of], by simp [nl]⟩
          · simp only [q2, decide_false, bind_tc_ok, Bool.false_eq_true, if_false]
            step as ⟨t, ht⟩
            step as ⟨u, hu⟩
            exact ⟨_, rfl, by simp [hu]; omega, by dsimp only; omega,
              by simp [hu, ht.trans hx.symm, nl, show g ≠ some (Known.of z).name.batch from q2], by simp [nl]⟩
    · rintro it it' ⟨v, w⟩ e ⟨-, -, hv, hw⟩
      simp only [coordinator.Coordinator.drop_parts_loop.body, e, bind_tc_ok]
      rw [List.take_of_length_le (by simp)] at hv hw
      exact spec_of_eq rfl ⟨_, rfl, hv, hw⟩
  step with this as ⟨v, w, hv, hw⟩
  exact ⟨v, w, rfl, hv, hw⟩

theorem drops_spec (hw : Words64) (c : coordinator.Coordinator) (g : Option Tag) (l : Slice (items.Name × profile.Kind))
    (h : c.stale.val.length + c.parts.val.length < 2 ^ 60) :
    (do let a ← coordinator.Coordinator.drop_parts c g l
        let b ← coordinator.Coordinator.drop_gates a g
        coordinator.Coordinator.drop_ready b g) ⦃ c' =>
      let m := l.val.map fun a => (Name.of a.1, a.2)
      let B := Books.of c
      Holds c' c { B with
        parts := B.parts.filter fun x => ¬ Lost m x ∧ g ≠ some x.name.batch
        stale := B.stale ++ (B.parts.filter (Lost m ·)).map (·.name, B.preparers)
        gates := B.gates.filter (g ≠ some ·.batch), ready := B.ready.filter (g ≠ some ·.name.batch) } ⦄ := by
  step with drop_parts_spec hw as ⟨v, w, c1, e1, hv, hw⟩
  subst e1
  step with drop_gates_spec as ⟨u, c2, e2, hu⟩
  subst e2
  step with drop_ready_spec as ⟨r, c3, e3, hr⟩
  subst e3
  refine ⟨?_, rfl⟩
  simp only [Books.of] at hw ⊢
  rw [hv, hw, hu, hr]

theorem fail_spec (hw : Words64) (c : coordinator.Coordinator) (he : ∀ e ∈ (Books.of c).ended, e.2.Sized (prof c)) (hl : Loose (.of c)) :
    coordinator.Coordinator.fail c ⦃ c' => Holds c' { c with work := none } (Books.of c).fail ⦄ := by
  have hs : c.stale.val.length < 2 ^ 50 := by simpa [Books.of] using hl.1 (Books.of c).stale.length (by simp)
  have hp : c.parts.val.length < 2 ^ 50 := by simpa [Books.of] using hl.1 (Books.of c).parts.length (by simp)
  unfold coordinator.Coordinator.fail
  cases e : c.ended with
  | none =>
    simp only [core.option.Option.take, uncurry_apply_pair, bind_tc_ok]
    refine spec_mono (drops_spec hw _ _ _ (by dsimp only; omega)) fun c' h => ⟨h.1.trans ?_, h.2⟩
    simp [Books.of, Books.fail, e, Lost]
  | some p =>
    obtain ⟨d, o⟩ := p
    have ho : (Order.of o).Sized (prof c) := he (d, .of o) (by simp [Books.of, e])
    have O := ((onOrders hw).2.2 o) (small_of_sized ho)
    have k := ho.counts
    simp only [core.option.Option.take]
    step with O.2.1 as ⟨l, hl⟩
    step with (O.2.2.2.1 o.gates (by simp only [Order.of] at k; omega)).2 as ⟨n, hn⟩
    have : n.val ≤ 256 := by simp only [hn, Order.gate, Order.index]; simp only [Order.of] at k ⊢; omega
    step with give_up_spec hw as ⟨u, c0, e0, hu⟩
    subst e0
    have := congrArg List.length hu
    simp only [Books.of, List.length_append, List.length_map, List.length_range] at this
    refine spec_mono (drops_spec hw _ _ _ (by dsimp only; omega)) fun c' h => ⟨h.1.trans ?_, h.2⟩
    have hg : (Order.of o).gates = o.gates.val := rfl
    simp only [Books.of] at hu
    simp only [Books.of, Books.fail, e, deref_val, hl, hu, hn, hg, Lost, Option.map_some, Option.mem_def, Option.some.injEq,
      forall_eq', exists_eq_left', Option.elim_some, Option.map_none, ne_eq, @eq_comm _ d]
    simp [Function.comp_def]

theorem discard_spec (c : coordinator.Coordinator) :
    coordinator.Coordinator.discard c ⦃ c' => Holds c' { c with work := none, live := none } (Books.of c).discard ⦄ := by
  simp [coordinator.Coordinator.discard, alloc.vec.Vec.clear, Holds, Books.of, Books.discard, rest]

theorem ask_spec (hw : Words64) (c : coordinator.Coordinator) :
    coordinator.Coordinator.ask c ⦃ r c' => owned r.val = (Books.of c).ask.1 ∧ Holds c' c (Books.of c).ask.2 ⦄ := by
  unfold coordinator.Coordinator.ask coordinator.Coordinator.ask_loop
  step with ((onSets hw).2.2 c.preparers).1 as ⟨all, ha⟩
  step with lesser_min as ⟨n, hn⟩
  have hn : n.val = min c.stale.val.length 4096 := by simpa [party.MOST_DROPPED] using hn
  have small : ∀ j ∈ all.val, j.val < 32 := fun j hj => by
    have : j.val ∈ listed c.preparers := ha ▸ List.mem_map_of_mem hj
    simp [listed] at this; exact this.1
  have : loop (fun (x : Span × alloc.vec.Vec (alloc.vec.Vec U8)) => coordinator.Coordinator.ask_loop.body c.stale n all x.1 x.2)
      (⟨0#usize, all.len⟩, alloc.vec.Vec.new _) ⦃ r => owned r.val = (Books.of c).ask.1 ⦄ := by
    refine index_loop _ (fun j v => owned v.val = ((nats all.val).take j).map fun j =>
      (((Books.of c).stale.take n.val).filter (·.2.val.testBit j)).flatMap (·.1.short)) _ _ _ _ (by simp) (by simp [owned]) ?_ ?_
    · intro j it it' v hj e hv
      have hj : j.val < all.val.length := by simpa using hj
      have := all.property
      have := congrArg List.length hv
      simp [owned, nats] at this
      simp only [coordinator.Coordinator.ask_loop.body, e, bind_tc_ok]
      step as ⟨x, hx⟩
      step with listed_spec hw c.stale.deref n x (by rw [deref_val]; omega) (by omega) (small x (hx ▸ List.getElem_mem _)) as ⟨b, hb⟩
      step as ⟨w, hw⟩
      refine ⟨_, rfl, ?_⟩
      rw [nats, take_map_succ _ hj, List.map_append, ← nats, ← hv, hw, ← hx]
      simp [owned, hb, Books.of]
    · intro it it' v e hv
      simp only [coordinator.Coordinator.ask_loop.body, e, bind_tc_ok]
      refine spec_of_eq rfl ⟨_, rfl, ?_⟩
      rw [hv, List.take_of_length_le (l := nats _) (by simp [nats]), ha, hn]
      simp [Books.ask, Books.of]
  step with this as ⟨r, hr⟩
  exact ⟨hr, by simp [Books.of, Books.ask, hn], rfl⟩

end Refine.Yedoma.Proof.Coordinator
