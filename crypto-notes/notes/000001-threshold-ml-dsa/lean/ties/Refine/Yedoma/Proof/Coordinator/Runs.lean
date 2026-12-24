import Refine.Yedoma.Proof.Coordinator.Ends
import Refine.Yedoma.Proof.Coordinator.Macs
/-! # Runs in the books -/
noncomputable section
namespace Refine.Yedoma.Proof.Coordinator
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Classical
open Refine.SeedEngine (Matches Words64)

theorem fit_spec (hw : Words64) (p : profile.Profile) (a b c : U32) :
    coordinator.fit p a b c ⦃ r => (r = true ↔ Books.Admits (.of p) a b c) ⦄ := by
  have ones := fun U => ((onSets hw).2.2 U).2.1
  have cast (x : U32) : (UScalar.cast .Usize x).val = x.val := by simp
  unfold coordinator.fit
  step with ones b as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  have e1 : i1 = p.t ↔ card b = p.t.val := by rw [UScalar.eq_equiv, h1, cast, hi]
  by_cases q1 : i1 = p.t
  · simp only [q1, if_true, bind_assoc]
    step with ones c as ⟨j, hj⟩
    step as ⟨j1, h2⟩
    have e2 : j1 = p.approvers ↔ card c = p.approvers.val := by rw [UScalar.eq_equiv, h2, cast, hj]
    by_cases q2 : j1 = p.approvers
    · simp only [q2, decide_true, if_true, lift, bind_tc_ok]
      split <;> simp [Books.Admits, Profile.of, e1.1 q1, e2.1 q2, *]
    · simp [q2, Books.Admits, Profile.of, mt e2.2 q2]
  · simp [q1, Books.Admits, Profile.of, mt e1.2 q1]

variable [Engine]
theorem release_part_spec (c : coordinator.Coordinator) (x : items.Name) (fault : Bool) (gone : alloc.vec.Vec items.Name)
    (h : gone.val.length < 64) : coordinator.Coordinator.release_part c x fault gone ⦃ c' g => ∃ v, c' = { c with parts := v } ∧
      g.val.length ≤ gone.val.length + 1 ∧ (Books.of c', g.val.map Name.of) = Books.release fault (.of c, gone.val.map .of) (.of x) ⦄ := by
  have := usize_big
  unfold coordinator.Coordinator.release_part Books.release
  step as ⟨f, hf, hb⟩
  cases f with
  | none => exact spec_of_eq rfl ⟨c.parts, rfl, by omega, by rw [← hf]; rfl⟩
  | some i =>
    have hi := hb i rfl
    have named : Name.of c.parts.val[i.val].name = .of x := by
      obtain ⟨y, hy, e⟩ := List.mem_of_getLast? hf.symm |> List.mem_filter.1 |>.2 |> of_decide_eq_true
      simp [Books.of, hi] at hy
      subst hy; exact e
    have out : (fault = true ∨ ((Books.of c).parts[i.val]!).state = .spent) → (do
        let (k, v) ← alloc.vec.Vec.swap_remove Global c.parts i
        let g ← alloc.vec.Vec.push gone k.name
        ok ({ c with parts := v }, g) : Result (coordinator.Coordinator × alloc.vec.Vec items.Name)) ⦃ c' g =>
          ∃ v, c' = { c with parts := v } ∧ g.val.length ≤ gone.val.length + 1 ∧ (Books.of c', g.val.map Name.of) =
            if fault = true ∨ ((Books.of c).parts[i.val]!).state = .spent then
              ({ Books.of c with parts := swapOut (Books.of c).parts i.val }, gone.val.map Name.of ++ [.of x])
            else ((Books.of c).mark i.val .free, gone.val.map .of) ⦄ := fun q => by
      step with swap_remove_spec _ _ i hi as ⟨k, v, hk, hv⟩
      step as ⟨g, hg⟩
      refine ⟨v, rfl, by simp [hg], ?_⟩
      rw [if_pos q, hg, hk, List.map_append, List.map_singleton, named]
      simp only [Books.of, hv, swapOut_map]
    simp only [← hf, Option.map_some, Option.elim_some]
    split
    · next q => exact out (.inl q)
    · next q =>
      step as ⟨k, hk⟩
      step as ⟨b, hb⟩
      have st : b = true ↔ ((Books.of c).parts[i.val]!).state = .spent := by rw [part_at c hi, hb, hk]; rfl
      split
      · next q' => exact out (.inr (st.1 q'))
      · next q' =>
        step as ⟨z, back, hz, hback⟩
        refine ⟨_, rfl, by omega, ?_⟩
        rw [if_neg (not_or.2 ⟨q, mt st.2 q'⟩)]
        simp only [Books.of, Books.mark, hback, hz, alloc.vec.Vec.set_val_eq, map_set_state _ hi, Pool.State.of]

theorem release_parts_spec (c : coordinator.Coordinator) (kept : Slice items.Name) (fault : Bool) (gone : alloc.vec.Vec items.Name)
    (h : gone.val.length ≤ 16) (hk : kept.val.length ≤ 16) :
    coordinator.Coordinator.release_parts c kept fault gone ⦃ c' g => ∃ v, c' = { c with parts := v } ∧ g.val.length ≤ 32 ∧
      (Books.of c', g.val.map Name.of) = (kept.val.map Name.of).foldl (Books.release fault) (.of c, gone.val.map .of) ⦄ := by
  unfold coordinator.Coordinator.release_parts coordinator.Coordinator.release_parts_loop
  refine index_loop _ (fun j x => ∃ v, x.1 = { c with parts := v } ∧ x.2.val.length ≤ 16 + j ∧ (Books.of x.1, x.2.val.map Name.of) =
    ((kept.val.map Name.of).take j).foldl (Books.release fault) (.of c, gone.val.map .of)) _ _ _ _ (by simp)
    ⟨c.parts, rfl, h, by simp⟩ ?_ ?_
  · rintro j it it' ⟨_, g⟩ hj e ⟨v, rfl, hl, hm⟩
    dsimp only at hl hm
    have hj : j.val < kept.val.length := by simpa using hj
    simp only [coordinator.Coordinator.release_parts_loop.body, e, bind_tc_ok]
    step as ⟨n, hn⟩
    step with release_part_spec { c with parts := v } n fault g (by omega) as ⟨c1, g1, v1, e1, l1, m1⟩
    subst e1
    exact ⟨_, rfl, v1, rfl, by dsimp only; omega, by rw [take_map_succ _ hj, List.foldl_concat, ← hm, ← hn]; exact m1⟩
  · rintro it it' ⟨_, g⟩ e ⟨v, rfl, hl, hm⟩
    simp only [coordinator.Coordinator.release_parts_loop.body, e, bind_tc_ok]
    exact spec_of_eq rfl ⟨_, rfl, v, rfl, by simp at hl; omega, by rw [List.take_of_length_le (by simp)] at hm; exact hm⟩

theorem release_gates_spec (hw : Words64) (c : coordinator.Coordinator) (l : Slice items.Name) (spent : U32) (fault : Bool)
    (gone : alloc.vec.Vec items.Name) (h : gone.val.length ≤ 32) (hl : l.val.length ≤ 2) (hg : c.gates.val.length < 2 ^ 50) :
    coordinator.Coordinator.release_gates c l spent fault gone ⦃ c' g => ∃ v, c' = { c with gates := v } ∧ g.val.length ≤ 34 ∧
      g.val.map Name.of = gone.val.map .of ++ ((l.val.map Name.of).zipIdx.filter fun x => fault ∨ spent.val.testBit x.2).map (·.1) ∧
      v.val.map Name.of = c.gates.val.map .of ++
        ((l.val.map Name.of).zipIdx.filter fun x => ¬ (fault ∨ spent.val.testBit x.2)).map (·.1) ⦄ := by
  have M := wide hw
  unfold coordinator.Coordinator.release_gates coordinator.Coordinator.release_gates_loop
  refine index_loop _ (fun j x => ∃ v, x.1 = { c with gates := v } ∧ x.2.1 = fault ∧ x.2.2.val.length ≤ 32 + j ∧
    v.val.length ≤ c.gates.val.length + j ∧
    x.2.2.val.map Name.of = gone.val.map .of ++
      (((l.val.map Name.of).zipIdx.take j).filter fun x => fault ∨ spent.val.testBit x.2).map (·.1) ∧
    v.val.map Name.of = c.gates.val.map .of ++
      (((l.val.map Name.of).zipIdx.take j).filter fun x => ¬ (fault ∨ spent.val.testBit x.2)).map (·.1)) _ _ _ _ (by simp)
    ⟨c.gates, rfl, rfl, h, le_rfl, by simp, by simp⟩ ?_ ?_
  · rintro j it it' ⟨_, _, g⟩ hj e ⟨v, rfl, rfl, l1, l2, m1, m2⟩
    dsimp only at l1 m1
    have hj : j.val < l.val.length := by simpa using hj
    have at_j : (l.val.map Name.of).zipIdx[j.val]'(by simpa using hj) = (.of l.val[j.val], j.val) := by simp
    simp only [coordinator.Coordinator.release_gates_loop.body, e, bind_tc_ok]
    rw [List.take_succ_eq_append_getElem (by simpa using hj), at_j]
    simp only [List.filter_append, List.map_append, ← List.append_assoc, ← m1, ← m2]
    split
    · next q =>
      step as ⟨n, hn⟩
      step as ⟨w, hw⟩
      exact ⟨_, rfl, v, rfl, q.symm, by simp [hw]; omega, by omega, by simp [hw, hn, q], by simp [q]⟩
    · next q =>
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      split
      · next q' =>
        have q' := (bit_one ha hb).1 q'
        step as ⟨n, hn⟩
        step as ⟨w, hw⟩
        exact ⟨_, rfl, v, rfl, by simpa using q, by simp [hw]; omega, by omega, by simp [hw, hn, q'], by simp [q']⟩
      · next q' =>
        rw [bit_one ha hb] at q'
        step as ⟨n, hn⟩
        step as ⟨w, hw⟩
        exact ⟨_, rfl, w, rfl, by simpa using q, by dsimp only; omega, by simp [hw]; omega, by simp [q, q'], by simp [hw, hn, q, q']⟩
  · rintro it it' ⟨_, _, g⟩ e ⟨v, rfl, rfl, l1, -, m1, m2⟩
    simp only [coordinator.Coordinator.release_gates_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at m1 m2
    exact spec_of_eq rfl ⟨_, rfl, v, rfl, by simp at l1; omega, m1, m2⟩

theorem list_spec (hw : Words64) (c : coordinator.Coordinator) (gone : Slice items.Name) (U : U32)
    (h : c.stale.val.length + gone.val.length < 2 ^ 60) : coordinator.Coordinator.list c gone U ⦃ c' => ∃ v, c' = { c with stale := v } ∧
      v.val.map (fun x => (Name.of x.1, x.2)) = (Books.of c).stale ++ if U = 0#u32 then [] else (gone.val.map Name.of).map (·, U) ⦄ := by
  have M := wide hw
  unfold coordinator.Coordinator.list coordinator.Coordinator.list_loop
  refine index_loop _ (fun j x => ∃ v, x = { c with stale := v } ∧ v.val.length ≤ c.stale.val.length + j ∧
    v.val.map (fun x => (Name.of x.1, x.2)) = (Books.of c).stale ++ if U = 0#u32 then [] else ((gone.val.map Name.of).take j).map (·, U))
    _ _ _ _ (by simp) ⟨c.stale, rfl, le_rfl, by simp [Books.of]⟩ ?_ ?_
  · rintro j it it' _ hj e ⟨v, rfl, hl, hm⟩
    have hj : j.val < gone.val.length := by simpa using hj
    simp only [coordinator.Coordinator.list_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    by_cases q : U = 0#u32
    · rw [if_neg (c := (U != 0#u32) = true) (by simp [q])]
      exact spec_of_eq rfl ⟨_, rfl, v, rfl, by omega, by rw [if_pos q] at hm ⊢; exact hm⟩
    · rw [if_pos (c := (U != 0#u32) = true) (bne_iff_ne.2 q)]
      step as ⟨n, hn⟩
      step as ⟨w, hw⟩
      refine ⟨_, rfl, w, rfl, by simp [hw]; omega, ?_⟩
      rw [hw, List.map_append, hm, take_map_succ _ hj, if_neg q, if_neg q, hn]
      simp
  · rintro it it' _ e ⟨v, rfl, -, hm⟩
    simp only [coordinator.Coordinator.list_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at hm
    exact spec_of_eq rfl ⟨_, rfl, v, rfl, hm⟩

omit [Engine] in
theorem names_clone (v : alloc.vec.Vec items.Name) : alloc.vec.CloneVec.clone items.Name.Insts.CoreCloneClone v = ok v := by
  obtain ⟨s, e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := items.Name.Insts.CoreCloneClone.clone) (s := v.slice) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]

theorem close_spec (hw : Words64) (c : coordinator.Coordinator) (l : coordinator.Live) (fault : Bool) (hc : c.live = some l)
    (hl : Loose (.of c)) (ha : l.request.attempts.val.length ≤ 16) (hg : l.request.gates.val.length ≤ 2) (hk : l.kept.val.length ≤ 16) :
    coordinator.Coordinator.close c fault ⦃ c' =>
      Holds c' { c with live := none } ((Books.of c).close (.of l.request) (l.kept.val.map .of) l.spent fault) ⦄ := by
  have h2 : c.gates.val.length < 2 ^ 50 := by simpa [Books.of] using hl.1 (Books.of c).gates.length (by simp)
  have h3 : c.stale.val.length < 2 ^ 50 := by simpa [Books.of] using hl.1 (Books.of c).stale.length (by simp)
  unfold coordinator.Coordinator.close
  have told : (if fault then ok (l, c.preparers) else do
      let i ← lift (~~~l.request.online)
      let U ← lift (c.preparers &&& i)
      ok (l, U) : Result (coordinator.Live × U32)) = ok (l, if fault then c.preparers else c.preparers &&& ~~~l.request.online) := by
    cases fault <;> simp [lift]
  simp only [hc, core.option.Option.take, uncurry_apply_pair, told, bind_tc_ok, names_clone]
  step with release_parts_spec { c with live := none } l.kept.deref fault l.request.attempts ha (by simpa using hk) as ⟨c1, g1, v1, e1, l1, m1⟩
  subst e1
  step with release_gates_spec hw { c with live := none, parts := v1 } l.request.gates.deref l.spent fault g1 l1 (by simpa using hg) h2
    as ⟨c2, g2, v2, e2, l2, m2, m3⟩
  subst e2
  step with list_spec hw { c with live := none, parts := v1, gates := v2 } g2.deref _ (by simp only [deref_val]; omega) as ⟨v3, c3, e3, m4⟩
  subst e3
  simp only [deref_val] at m1 m2 m3 m4
  have m1 : _ = (l.kept.val.map Name.of).foldl (Books.release fault) (.of c, (Request.of l.request).attempts) := m1
  unfold Books.close
  dsimp only
  rw [← m1]
  simp only [Books.of] at m4
  cases fault <;> refine spec_of_eq rfl ⟨?_, rfl⟩ <;> simp only [Books.of, m2, m3, m4] <;> rfl

theorem next_spec (c : coordinator.Coordinator) (n : Usize) (hn : n.val = (Books.of c).wanted) :
    coordinator.Coordinator.next c n ⦃ r c' => let B := Books.of c
      r.1.val.map Name.of = B.next.map (·.name) ∧ r.2.1.val.map Facts.of = B.next.map (·.facts) ∧
      r.2.2.val.map Name.of = B.next.map (·.kept) ∧ Holds c' c { B with ready := B.taken.ready } ⦄ := by
  have len : (Books.of c).ready.length = c.ready.val.length := by simp [Books.of]
  have le : n.val ≤ c.ready.val.length ∧ n.val ≤ 16 := by rw [hn, Books.wanted, len]; omega
  have nx : (Books.of c).next = (c.ready.val.reverse.map Ready.of).take n.val := by
    rw [Books.next, ← hn, len, List.map_reverse, List.take_reverse]; simp [Books.of]
  have := usize_big
  unfold coordinator.Coordinator.next coordinator.Coordinator.next_loop
  have : loop (fun (x : Span × alloc.vec.Vec items.Name × alloc.vec.Vec sign.Facts × alloc.vec.Vec items.Name) =>
      coordinator.Coordinator.next_loop.body c.ready c.ready.len x.1 x.2.1 x.2.2.1 x.2.2.2)
      (⟨0#usize, n⟩, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _) ⦃ r =>
        r.1.val.map Name.of = (Books.of c).next.map (·.name) ∧ r.2.1.val.map Facts.of = (Books.of c).next.map (·.facts) ∧
        r.2.2.val.map Name.of = (Books.of c).next.map (·.kept) ⦄ := by
    refine index_loop _ (fun j x => let l := (c.ready.val.reverse.map Ready.of).take j
      x.1.val.map Name.of = l.map (·.name) ∧ x.2.1.val.map Facts.of = l.map (·.facts) ∧ x.2.2.val.map Name.of = l.map (·.kept))
      _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro j it it' ⟨a, b, d⟩ hj e ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3
      have l1 := congrArg List.length h1
      have l2 := congrArg List.length h2
      have l3 := congrArg List.length h3
      simp only [List.length_map, List.length_take] at l1 l2 l3
      simp only [coordinator.Coordinator.next_loop.body, e, bind_tc_ok]
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨x, hx⟩
      step as ⟨a', ha⟩
      step as ⟨b', hb⟩
      step as ⟨d', hd⟩
      have hj' : j.val < c.ready.val.reverse.length := by simp; omega
      have : c.ready.val.reverse[j.val] = x := by rw [hx, List.getElem_reverse]; congr 1; scalar_tac
      refine ⟨_, rfl, ?_⟩
      simp only [take_map_succ _ hj', this, ha, hb, hd, List.map_append, h1, h2, h3]
      exact ⟨rfl, rfl, rfl⟩
    · rintro it it' ⟨a, b, d⟩ e h
      simp only [coordinator.Coordinator.next_loop.body, e, bind_tc_ok]
      exact spec_of_eq rfl ⟨_, rfl, by rw [nx]; exact h⟩
  step with this as ⟨a, b, d, h1, h2, h3⟩
  step as ⟨i, hi⟩
  step as ⟨v, hv⟩
  refine ⟨h1, h2, h3, ?_, rfl⟩
  simp only [Books.taken, ← hn, len]
  simp [Books.of, hv, hi, List.map_take]

theorem spend_part_spec (c : coordinator.Coordinator) (x : items.Name) (h : c.counts.kept.val + c.parts.val.length < 2 ^ 64) :
    coordinator.Coordinator.spend_part c x ⦃ c' => Holds c' c ((Books.of c).spend (.of x)) ∧ c'.parts.val.length = c.parts.val.length ∧
      c'.counts.kept.val ≤ c.counts.kept.val + c.parts.val.length ⦄ := by
  unfold coordinator.Coordinator.spend_part coordinator.Coordinator.spend_part_loop
  have : loop (fun (y : Span × alloc.vec.Vec coordinator.Known × coordinator.Counts) =>
      coordinator.Coordinator.spend_part_loop.body x y.1 y.2.1 y.2.2) (⟨0#usize, c.parts.len⟩, c.parts, c.counts) ⦃ v u =>
        v.val.map Known.of = ((Books.of c).spend (.of x)).parts ∧ Used.of u = ((Books.of c).spend (.of x)).counts ⦄ := by
    refine index_loop _ (fun j y => y.1.val.map Known.of = ((c.parts.val.map Known.of).mapIdx fun i z =>
      if i < j ∧ z.name = .of x then { z with state := .spent } else z) ∧
      Used.of y.2 = { Used.of c.counts with kept := c.counts.kept.val + ((c.parts.val.map Known.of).take j).countP (·.name = .of x) })
      _ _ _ _ (by simp) ⟨List.ext_getElem (by simp) (by simp), rfl⟩ ?_ ?_
    · rintro j it it' ⟨v, u⟩ hj e ⟨hv, hu⟩
      dsimp only at hv hu
      have hl : v.val.length = c.parts.val.length := by simpa using congrArg List.length hv
      have hj' : j.val < c.parts.val.length := by simpa using hj
      have hj : j.val < v.val.length := hl ▸ hj'
      have now : Known.of v.val[j.val] = Known.of c.parts.val[j.val] := by
        have := List.getElem_of_eq hv (i := j.val) (by simpa using hj)
        rw [List.getElem_map] at this
        simpa using this
      have cnt : ((c.parts.val.map Known.of).take j.val).countP (·.name = .of x) ≤ j.val := List.countP_le_length.trans (by simp)
      have kept : u.kept.val = _ := congrArg Used.kept hu
      simp only [coordinator.Coordinator.spend_part_loop.body, e, bind_tc_ok]
      step as ⟨k, hk⟩
      step as ⟨b, hb⟩
      have st : b = true ↔ (Known.of c.parts.val[j.val]).name = .of x := by rw [← now, hb, hk]; rfl
      rw [take_map_succ _ hj', List.countP_append]
      split
      · next q =>
        step as ⟨z, back, hz, hback⟩
        step as ⟨n, hn⟩
        refine ⟨_, rfl, ?_, ?_⟩
        · rw [hback, hz, alloc.vec.Vec.set_val_eq, map_set_state _ hj, hv]
          refine List.ext_getElem (by simp) fun i h1 h2 => ?_
          by_cases ij : j.val = i
          · subst ij; simp [st.1 q, Pool.State.of]
          · simp [ij, show i ≤ j.val ↔ i < j.val by omega]
        · simp only [Used.of, Used.mk.injEq] at hu ⊢
          simp [hu, hn, st.1 q, Nat.add_assoc]
      · next q =>
        refine spec_of_eq rfl ⟨_, rfl, hv.trans (List.ext_getElem (by simp) fun i h1 h2 => ?_), by simp [hu, mt st.2 q]⟩
        by_cases ij : j.val = i
        · subst ij; simp [mt st.2 q]
        · simp [show i ≤ j.val ↔ i < j.val by omega]
    · rintro it it' ⟨v, u⟩ e ⟨hv, hu⟩
      simp only [coordinator.Coordinator.spend_part_loop.body, e, bind_tc_ok]
      rw [List.take_of_length_le (by simp)] at hu
      refine spec_of_eq rfl ⟨_, rfl, hv.trans (List.ext_getElem (by simp [Books.spend, Books.of]) fun i h1 h2 => ?_), hu⟩
      simp [Books.spend, Books.of, show i < c.parts.val.length by simpa using h1]
  step with this as ⟨v, u, hv, hu⟩
  refine ⟨⟨by simp only [Books.of] at hv hu ⊢; rw [hv, hu]; rfl, rfl⟩, by simpa [Books.spend, Books.of] using congrArg List.length hv, ?_⟩
  have : u.kept.val = c.counts.kept.val + (c.parts.val.map Known.of).countP (·.name = .of x) := congrArg Used.kept hu
  have := List.countP_le_length (p := fun y : Known => y.name = .of x) (l := c.parts.val.map Known.of)
  simp only [List.length_map] at this
  omega

theorem spend_loop_spec (c : coordinator.Coordinator) (kept : alloc.vec.Vec items.Name) (l : alloc.vec.Vec Usize) (n : Usize)
    (hn : n.val = l.val.length) (h : l.val.length ≤ 16) (hk : ∀ a ∈ l.val, a.val < kept.val.length)
    (hp : c.parts.val.length < 2 ^ 50) (hc : c.counts.kept.val < 2 ^ 63) :
    coordinator.Coordinator.spend_loop ⟨0#usize, n⟩ c kept l ⦃ c' =>
      Holds c' c (((nats l.val).filterMap ((kept.val.map Name.of)[·]?)).foldl Books.spend (.of c)) ⦄ := by
  unfold coordinator.Coordinator.spend_loop
  refine index_loop _ (fun j x => Holds x c ((((nats l.val).take j).filterMap ((kept.val.map Name.of)[·]?)).foldl Books.spend (.of c)) ∧
    x.parts.val.length = c.parts.val.length ∧ x.counts.kept.val ≤ c.counts.kept.val + j * 2 ^ 50) _ _ _ _ (by simp)
    ⟨⟨by simp, rfl⟩, rfl, by simp⟩ ?_ ?_
  · rintro j it it' x hj e ⟨⟨h1, h2⟩, h3, h4⟩
    have hj : j.val < l.val.length := by omega
    simp only [coordinator.Coordinator.spend_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    have := hk i (hi ▸ List.getElem_mem _)
    step as ⟨y, hy⟩
    step with spend_part_spec x y (by omega) as ⟨x', g1, g2, g3⟩
    refine ⟨_, rfl, ⟨?_, g1.2.trans h2⟩, by omega, by omega⟩
    rw [nats, take_map_succ _ hj, List.filterMap_append, List.foldl_append, ← nats, ← h1, ← hi, g1.1, hy]
    simp [this]
  · rintro it it' x e ⟨h1, -⟩
    simp only [coordinator.Coordinator.spend_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [nats, hn])] at h1
    exact spec_of_eq rfl ⟨_, rfl, h1⟩

end Refine.Yedoma.Proof.Coordinator
