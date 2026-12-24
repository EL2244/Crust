import Refine.Yedoma.Proof.Layout.Pure
/-! # The turns of attempts -/
namespace Refine.Yedoma.Pure
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust yedoma Classical
open Refine.SeedEngine (Words64)
open Deal (Pool Lines pairs)
open profile (Kind)
variable {p : profile.Profile} {o : items.Order}

theorem modify_set {α : Type} (l : List α) (i : ℕ) (f : α → α) (h : i < l.length) : l.modify i f = l.set i (f l[i]) :=
  List.ext_getElem (by simp) fun j _ _ => by rw [List.getElem_modify, List.getElem_set]; split <;> simp_all
noncomputable def look (O : Order) (k : Kind) (c : List New) : Named → Option New | .new i => (O.news k)[i]? | .carried _ => c.head?
/-- One step of known. -/
theorem known_cons {O : Order} {x : Named} {k : Kind} {rest c r} (h : O.known ((x, k) :: rest) c = some r) :
    ∃ y r', r = y :: r' ∧ look O k c x = some y ∧
      O.known rest (c.drop (carries x)) = some r' := by
  cases x <;> simp only [Order.known, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h <;>
    obtain ⟨y, hy, r', hr, rfl⟩ := h <;> exact ⟨y, r', rfl, hy, by simpa [carries] using hr⟩
@[step] theorem turns_spec (carried : Slice items.New) (ho : (Order.of o).Small) {P : Profile}
    (h : (Order.of o).Fits P (carried.val.map .of)) :
    layout.turns o carried ⦃ r => nats r.val = turns (.of o) (carried.val.map .of) ⦄ := by
  obtain ⟨-, all, hall, -⟩ := h
  have := usize_big
  have hA : (Order.of o).attempts.length = o.attempts.val.length := by simp [Order.of]
  unfold layout.turns layout.turns_loop
  refine index_loop (fun x => layout.turns_loop.body _ _ _ _ _ carried x.1 x.2.1 x.2.2) (fun k x => x.2.val ≤ 2 * k ∧
    nats x.1.val = (List.range k).map (all[2 * ·]!.turn) ∧ (Order.of o).known (((Order.of o).attempts.drop k).flatMap
      fun a => [(a.1, .Kept), (a.2, .Fresh)]) ((carried.val.map New.of).drop x.2.val) = some (all.drop (2 * k))) _ 0#usize _ _ (by simp)
    ⟨by simp, by simp [nats], hall⟩ ?_ ?_
  · rintro i it it' ⟨x, used⟩ hi e ⟨h1, h2, h3⟩
    have hi' : i.val < o.attempts.val.length := by simpa using hi
    have lx : x.val.length = i.val := by simpa using congrArg List.length h2
    have := ho.2.2
    simp only [lanes] at this h1 h2 h3
    simp only [layout.turns_loop.body, e, bind_tc_ok]
    step as ⟨a, ea⟩
    step as ⟨k, ek⟩
    step as ⟨f, ef⟩
    have h0 : (Order.of o).attempts[i.val]'(by omega) = (.of k, .of f) := by simp [Order.of, ← ea, ek, ef]
    rw [List.drop_eq_getElem_cons (by omega), h0, List.flatMap_cons] at h3
    obtain ⟨y, r1, e1, hy, h4⟩ := known_cons h3
    obtain ⟨z, r2, e2, -, h5⟩ := known_cons h4
    have hy' : all[2 * i.val]! = y := by
      have := congrArg (·[0]?) e1; simp at this; simp [this]
    have hturn : layout.turn_of o carried k used ⦃ t => t.val = y.turn ⦄ := by
      cases k <;> simp only [look, Named.of, Order.news, if_true, Order.of, List.head?_drop, List.getElem?_map, Option.map_eq_some_iff] at hy <;>
        obtain ⟨w, hw, rfl⟩ := hy <;> obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hw <;> unfold layout.turn_of <;>
        step as ⟨n, en⟩ <;> simp [en, New.of]
    step with hturn as ⟨t, et⟩
    step as ⟨x', ex⟩
    step as ⟨c, ec⟩
    step as ⟨d, ed⟩
    have : c.val ≤ 1 := by rw [ec]; cases Named.of k <;> simp [carries]
    have : d.val ≤ 1 := by rw [ed]; cases Named.of f <;> simp [carries]
    step as ⟨s, es⟩
    step as ⟨u, eu⟩
    refine ⟨_, rfl, by simp only; omega, by rw [ex, nats_append, h2, List.range_succ, List.map_append]; simp only [List.map, hy', nats, et], ?_⟩
    have : all.drop (2 * (i.val + 1)) = r2 := by rw [show 2 * (i.val + 1) = 2 * i.val + 2 by omega, ← List.drop_drop, e1, e2]; rfl
    rw [this, ← h5]
    simp only [List.drop_drop, eu, es, ec, ed, Nat.add_assoc]; rfl
  · rintro it it' ⟨x, used⟩ e ⟨-, h2, -⟩
    simp only [layout.turns_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    have hall : (Order.of o).known (Order.of o).named (carried.val.map .of) = some all := hall
    simpa [turns, hall, hA] using h2
@[step] theorem stretches_spec (low : layout.Sort) (turns : Slice Usize) (h : low.first.val + low.count.val ≤ turns.val.length)
    (h' : low.first.val + low.count.val ≤ 64) : layout.stretches low turns ⦃ r => pairs r.val = stretches (.of low) (nats turns.val) ⦄ := by
  have := usize_big
  unfold layout.stretches layout.stretches_loop
  step as ⟨n, en⟩
  have ht (j : ℕ) (hj : j < turns.val.length) : (nats turns.val)[j]! = turns.val[j].val := by simp [nats, hj]
  refine spec_mono (fold_loop (fun x => layout.stretches_loop.body low.first turns x.1 x.2) (fun r => pairs r.val)
    (fun out a => if a = low.first.val ∨ (nats turns.val)[a]! ≠ (nats turns.val)[a - 1]! then out ++ [(a, 1)]
      else out.modify (out.length - 1) fun x => (x.1, x.2 + 1))
    (fun k r => r.val.length ≤ k ∧ (low.first.val < k → r.val ≠ []) ∧ ∀ x ∈ r.val, x.2.val ≤ k) low.first n _ (by omega) (by simp) ?_ ?_)
    fun r e => ?_
  · rintro a it it' x h1 h2 e ⟨j1, j2, j3⟩
    have tail (y : alloc.vec.Vec (Usize × Usize)) (hy : y.val ≠ []) (y1 : y.val.length ≤ a.val + 1) (y3 : ∀ x ∈ y.val, x.2.val ≤ a.val) :
        (do
          let last ← alloc.vec.Vec.len y - 1#usize
          let ((i2, i3), back) ← y.index_mut_usize last
          let i4 ← i3 + 1#usize
          ok (cont (it', back (i2, i4))) : Result (ControlFlow (Span × _) (alloc.vec.Vec (Usize × Usize)))) ⦃ r => ∃ z, r = cont (it', z) ∧
          pairs z.val = (pairs y.val).modify (y.val.length - 1) (fun x => (x.1, x.2 + 1)) ∧
            z.val.length ≤ a.val + 1 ∧ (low.first.val < a.val + 1 → z.val ≠ []) ∧ ∀ x ∈ z.val, x.2.val ≤ a.val + 1 ⦄ := by
      have := List.length_pos_iff.2 hy
      step as ⟨l, el⟩
      have hl : l.val < y.val.length := by simp at el; omega
      step as ⟨back, u, v, eu, eback⟩
      have := y3 _ (List.getElem_mem hl)
      rw [← eu] at this
      simp only at this
      step as ⟨w, ew⟩
      refine ⟨_, rfl, ?_, by simp [eback, y1], fun _ => by simp [eback, hy], fun x m => ?_⟩
      · have : y.val.length - 1 = l.val := by simp at el; omega
        rw [this, modify_set _ _ _ (by simpa [pairs] using hl)]
        simp [eback, pairs, List.map_set, ← eu, ew]
      · simp only [eback, alloc.vec.Vec.set_val_eq] at m
        rcases List.mem_or_eq_of_mem_set m with m | rfl
        · have := y3 _ m; omega
        · simp only; omega
    have new (y : alloc.vec.Vec (Usize × Usize)) (ey : y.val = x.val ++ [(a, 0#usize)]) :
        (pairs y.val).modify (y.val.length - 1) (fun x => (x.1, x.2 + 1)) = pairs x.val ++ [(a.val, 1)] := by
      rw [modify_set _ _ _ (by simp [pairs, ey])]; simp [pairs, ey]
    have more (y : alloc.vec.Vec (Usize × Usize)) (ey : y.val = x.val ++ [(a, 0#usize)]) := tail y (by simp [ey]) (by simp [ey, j1])
      (by simp only [ey, List.mem_append, List.mem_singleton]; rintro z (m | rfl); exacts [j3 z m, by simp])
    have head : (if a = low.first then do
          let out2 ← x.push (a, 0#usize)
          ok (out2, it')
        else do
          let i1 ← turns.index_usize a
          let i2 ← a - 1#usize
          let i3 ← turns.index_usize i2
          let out2 ← if (i1 != i3) = true then x.push (a, 0#usize) else ok x
          ok (out2, it') : Result (_ × Span)) ⦃ y z => z = it' ∧
        if a.val = low.first.val ∨ (nats turns.val)[a.val]! ≠ (nats turns.val)[a.val - 1]! then y.val = x.val ++ [(a, 0#usize)]
        else y = x ∧ low.first.val < a.val ⦄ := by
      split
      · rename_i c
        step as ⟨y, ey⟩
        simp [c] at ey ⊢; exact ey
      · have c : a.val ≠ low.first.val := by scalar_tac
        step as ⟨u, eu⟩
        step as ⟨b, eb⟩
        step as ⟨v, ev⟩
        have hu : (nats turns.val)[a.val]! = u.val := by rw [eu, ht]
        have hv : (nats turns.val)[a.val - 1]! = v.val := by rw [ev, ← ht]; congr 1; omega
        rw [hu, hv]
        split
        · step as ⟨y, ey⟩
          rw [if_pos (.inr (by scalar_tac))]; exact ey
        · have : u.val = v.val := by scalar_tac
          simp [c, this]; omega
    simp only [layout.stretches_loop.body, e, bind_tc_ok]
    step with head as ⟨y, z, ez, ey⟩
    subst ez
    split at ey <;> rename_i c
    · refine spec_mono (more y ey) ?_
      rintro _ ⟨z, rfl, e1, e2⟩
      exact ⟨z, rfl, by rw [e1, new y ey, if_pos c], e2⟩
    · obtain ⟨rfl, h⟩ := ey
      refine spec_mono (tail y (j2 h) (by omega) j3) ?_
      rintro _ ⟨z, rfl, e1, e2⟩
      exact ⟨z, rfl, by rw [e1, if_neg c]; simp [pairs], e2⟩
  · intro it it' x e; simp [layout.stretches_loop.body, e]
  · rw [e.1, en]; simp [stretches, Lot.of, pairs]

end Refine.Yedoma.Pure
