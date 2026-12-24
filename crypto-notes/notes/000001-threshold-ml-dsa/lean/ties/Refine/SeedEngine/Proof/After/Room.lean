import Refine.SeedEngine.Proof.After.Base
/-! # A run after the message: room for a longer plan, and the draw of its masks -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.After
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Proof

theorem twice_spec (names : Slice (Array U8 64#usize)) :
    run.after.twice names names.len ⦃ b => (b = true ↔ ¬ (names.val.map (bytes ·.val)).Nodup) ⦄ := by
  have inj : Injective fun a : Array U8 64#usize => bytes a.val := fun a b e => Std.Array.ext _ _ (bytes_inj.1 e)
  rw [List.nodup_map_iff inj]
  unfold run.after.twice run.after.twice_loop0
  refine index_loop _ (fun k (b : Bool) => b = true ↔ ¬ (names.val.take k).Nodup) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' b hi e I
    have hi : i.val < names.val.length := by simpa using hi
    simp only [run.after.twice_loop0.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := fun c => c = true ↔ b = true ∨ names.val[i.val] ∈ names.val.take i.val) ?_ fun c hc => (spec_ok _).2 ⟨_, rfl, ?_⟩
    · unfold run.after.twice_loop0_loop0
      refine index_loop _ (fun k (c : Bool) => c = true ↔ b = true ∨ names.val[i.val] ∈ names.val.take k) _ _ _ _ (by simp) (by simp) ?_ ?_
      · intro j jt jt' c hj e J
        simp only [run.after.twice_loop0_loop0.body, e, bind_tc_ok, array_eq]
        step as ⟨a, ha⟩
        step as ⟨a1, ha1⟩
        refine ⟨_, rfl, ?_⟩
        rw [List.take_succ_eq_append_getElem (by omega), List.mem_append, List.mem_singleton, Bool.or_eq_true, J, ← ha, ← ha1]
        simp only [decide_eq_true_eq, or_assoc, @eq_comm _ a]
      · intro jt jt' c e J
        simp only [run.after.twice_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, J⟩
    · rw [hc, I, List.take_succ_eq_append_getElem hi, List.nodup_append]
      simp only [List.nodup_singleton, List.mem_singleton, true_and]
      constructor
      · rintro (c | c) d
        · exact c d.1
        · exact d.2 _ c _ rfl rfl
      · intro c
        by_contra d
        rw [not_or, not_not] at d
        exact c ⟨d.1, fun a ha b hb e => d.2 (hb ▸ e ▸ ha)⟩
  · intro it it' b e I
    simp only [run.after.twice_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using I⟩

theorem widen_spec (v : alloc.vec.Vec store.Data) (n : Usize) :
    run.after.widen v n ⦃ u => u.val = v.val ++ List.replicate (n.val - v.val.length) .None ⦄ := by
  unfold run.after.widen
  refine spec_bind (Pₘ := fun y : alloc.vec.Vec store.Data × alloc.vec.Vec store.Data => y.1.val.length = v.val.length ∧ y.2.val = v.val) ?_ ?_
  · unfold run.after.widen_loop0
    refine index_loop _ (fun k (y : alloc.vec.Vec store.Data × alloc.vec.Vec store.Data) => y.1.val.length = v.val.length ∧
      y.1.val.drop k = v.val.drop k ∧ y.2.val = v.val.take k) _ _ _ _ (by simp) ⟨rfl, rfl, by simp⟩ ?_ ?_
    · rintro i it it' ⟨a, b⟩ hi e ⟨I1, I2, I3⟩
      have hi : i.val < v.val.length := by simpa using hi
      have := v.property
      dsimp only at I1 I2 I3
      simp only [run.after.widen_loop0.body, e, bind_tc_ok]
      step as ⟨d, back, hd, hb⟩
      have lb : b.val.length < Usize.max := by rw [I3, List.length_take]; omega
      step as ⟨c, hc⟩
      have ed : d = v.val[i.val] := by
        have := congrArg (·[0]?) I2
        simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (I1 ▸ hi)] at this
        rw [hd]; exact Option.some.inj this
      refine ⟨_, rfl, by simp [hb, I1], ?_, by rw [hc, I3, ed, List.take_succ_eq_append_getElem hi]⟩
      rw [hb, alloc.vec.Vec.set_val_eq, List.drop_set_of_lt (by omega), ← List.drop_drop, I2, List.drop_drop]
    · rintro it it' ⟨a, b⟩ e ⟨I1, -, I3⟩
      simp only [run.after.widen_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, I1, by simpa using I3⟩
  rintro ⟨a, b⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  unfold run.after.widen_loop1
  refine spec_bind (fill_none _ (fun _ _ => rfl) b _ n (by simp [h1, h2])) fun u hu => ?_
  have e : zeroize.each store.Data.Insts.ZeroizeZeroize.zeroize (alloc.vec.Vec.new store.Data).val = ok ⟨[], rfl⟩ := rfl
  simp [store.wipe, alloc.vec.Vec.clear, alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, e, hu, h2]

theorem masking_spec (P : Plan) (a n : Usize) : run.after.masking P a n ⦃ o => match o with
    | none => ∃ r, a.val ≤ r ∧ r < P.regions.val.length ∧ n.val ≤ (region P r).«name».1.val
    | some u => (¬ ∃ r, a.val ≤ r ∧ r < P.regions.val.length ∧ n.val ≤ (region P r).«name».1.val) ∧ u.val.length = n.val ∧
      ∀ i < n.val, u.val[i]! = false → ∀ r, ¬ Among P .RunMask i a.val P.regions.val.length r ⦄ := by
  unfold run.after.masking run.after.masking_loop
  step with alloc.vec.from_elem_spec core.clone.CloneBool false n rfl as ⟨u, hu, hl⟩
  refine spec_bind (Pₘ := fun y : alloc.vec.Vec Bool × Bool => y.1.val.length = n.val ∧
      (y.2 = true ↔ ¬ ∃ r, a.val ≤ r ∧ r < P.regions.val.length ∧ n.val ≤ (region P r).«name».1.val) ∧
      ∀ i < n.val, y.1.val[i]! = false → ∀ r, ¬ Among P .RunMask i a.val P.regions.val.length r) ?_ ?_
  · refine span_loop stepsSize _ (fun k (y : alloc.vec.Vec Bool × Bool) => y.1.val.length = n.val ∧
      (y.2 = true ↔ ¬ ∃ r, a.val ≤ r ∧ r < k ∧ n.val ≤ (region P r).«name».1.val) ∧
      ∀ i < n.val, y.1.val[i]! = false → ∀ r, ¬ Among P .RunMask i a.val k r) _ _ _ _ ?_ ?_ ?_
    · exact ⟨by simpa using hl, by simp; omega, fun i _ _ r c => by have := c.1; have := c.2.1; omega⟩
    · rintro r it it' ⟨v, g⟩ h1 h2 e ⟨I1, I2, I3⟩
      have h2 : r.val < P.regions.val.length := by simpa using h2
      have at' : cell P.regions r ⦃ y => y = region P r.val ⦄ := cell_spec _ _ h2
      simp only [run.after.masking_loop.body, e, bind_tc_ok]
      refine spec_bind at' ?_
      rintro _ rfl
      dsimp only at I1 I2 I3
      change (if (region P r.val).«name».1 < n then _ else _ : Result _) ⦃ _ ⦄
      split
      · rename_i c
        have c : (region P r.val).«name».1.val < n.val := c
        refine spec_bind at' ?_
        rintro _ rfl
        rw [use_eq, bind_tc_ok]
        step as ⟨b, back, hb, hback⟩
        refine .inl ⟨_, rfl, by simp [hback, I1], ?_, fun i hi z q d => ?_⟩
        · rw [I2]
          refine not_congr ⟨fun ⟨q, d⟩ => ⟨q, d.1, by omega, d.2.2⟩, fun ⟨q, d⟩ => ⟨q, d.1, ?_, d.2.2⟩⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 d.2.1 with f | f
          · exact f
          · subst f; omega
        · simp only [hback, alloc.vec.Vec.set_val_eq] at z
          by_cases f : i = (region P r.val).«name».1.val
          · rw [f, getElem!_pos _ _ (by simp; omega), List.getElem_set_self, Bool.or_eq_false_iff, hb] at z
            rcases Nat.lt_succ_iff_lt_or_eq.1 d.2.1 with g | g
            · exact I3 i hi (by rw [f, getElem!_pos v.val _ (by omega)]; exact z.1) q ⟨d.1, g, d.2.2⟩
            · subst g; simpa [d.2.2.1, is] using z.2
          · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm f), ← List.getElem!_eq_getElem?_getD] at z
            rcases Nat.lt_succ_iff_lt_or_eq.1 d.2.1 with g | g
            · exact I3 i hi z q ⟨d.1, g, d.2.2⟩
            · subst g; exact f d.2.2.2.symm
      · rename_i c
        have c : n.val ≤ (region P r.val).«name».1.val := by simpa using c
        refine (spec_ok _).2 (.inl ⟨_, rfl, I1, by simpa using ⟨r.val, h1, by omega, c⟩, fun i hi z q d => ?_⟩)
        rcases Nat.lt_succ_iff_lt_or_eq.1 d.2.1 with g | g
        · exact I3 i hi z q ⟨d.1, g, d.2.2⟩
        · subst g; have := d.2.2.2; omega
    · rintro it it' ⟨v, g⟩ e ⟨I1, I2, I3⟩
      simp only [run.after.masking_loop.body, e, bind_tc_ok]
      simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at I2 I3
      refine (spec_ok _).2 ⟨_, rfl, I1, I2.trans (not_congr (exists_congr fun q => and_congr_right fun d => and_congr_left' (by omega))),
        fun i hi z q d => I3 i hi z q ⟨d.1, by have := d.2.1; omega, d.2.2⟩⟩
  · rintro ⟨v, g⟩ ⟨I1, I2, I3⟩
    dsimp only at I1 I2 I3
    change (if g = true then _ else _ : Result _) ⦃ _ ⦄
    split
    · rename_i c; exact (spec_ok _).2 ⟨I2.1 c, I1, I3⟩
    · rename_i c; exact (spec_ok _).2 (not_not.1 fun d => c (I2.2 d))

/-- The lists of waiting wires: n of them, given by f, which is empty from n on. -/
def Lists (v : alloc.vec.Vec (alloc.vec.Vec Usize)) (n : ℕ) (f : ℕ → List ℕ) : Prop :=
  v.val.map (nats ·.val) = (List.range n).map f ∧ ∀ i, n ≤ i → f i = []

theorem clone_empty : (core.clone.CloneallocvecVec core.clone.CloneUsize).clone (alloc.vec.Vec.new Usize) = ok (alloc.vec.Vec.new Usize) := by
  obtain ⟨s, e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneUsize.clone) (s := (alloc.vec.Vec.new Usize).slice) nofun)
  simp [alloc.vec.CloneVec.clone, e, ← h]

theorem wait_until_spec (r : run.Run) (d : Usize) (hd : d.val < Usize.max) {n f} (h : Lists r.waiting n f) :
    run.after.Run.wait_until r d ⦃ r' => r' = { r with waiting := r'.waiting } ∧ Lists r'.waiting (max n (d.val + 1)) f ⦄ := by
  have len : r.waiting.val.length = n := by simpa using congrArg List.length h.1
  unfold run.after.Run.wait_until
  dsimp only
  split
  · rename_i c
    have c : n ≤ d.val := by simpa [len] using c
    step as ⟨i, hi⟩
    step with alloc.vec.Vec.resize_spec _ _ _ _ clone_empty as ⟨v, hv⟩
    refine ⟨?_, fun j hj => h.2 j (by omega)⟩
    obtain ⟨m, hm⟩ : ∃ m, d.val + 1 = n + m := ⟨d.val + 1 - n, by omega⟩
    rw [hv, List.resize, if_pos (Nat.zero_le _), List.take_of_length_le (by omega), List.map_append, h.1, hi, len, max_eq_right (by omega), hm,
      List.range_add, List.map_append, Nat.add_sub_cancel_left, List.map_replicate, List.map_map]
    congr 1
    exact (List.eq_replicate_iff.2 ⟨by simp, fun b hb => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb; exact h.2 _ (Nat.le_add_right ..)⟩).symm
  · rename_i c
    have c : d.val < n := by simpa [len] using c
    exact (spec_ok _).2 ⟨rfl, by rwa [max_eq_left (by omega)]⟩

theorem enlist_spec (W : Words64) (r : run.Run) (i : Usize) (hi : i.val < r.plan.nodes.val.length)
    (two : ∀ a b, (node r.plan i.val).op ≠ .Second a b)
    (hr : (node r.plan i.val).ready.val < cap) (hd : r.done.val < cap) (hg : r.given.val.length < cap) {n f} (h : Lists r.waiting n f)
    (hf : ∀ j, (f j).length < cap) : let due := max (node r.plan i.val).ready.val r.done.val
    run.after.Run.enlist r i ⦃ r' => r' = { r with waiting := r'.waiting, given := r'.given } ∧
      nats r'.given.val = nats r.given.val ++ (if (node r.plan i.val).op = .Given then [i.val] else []) ∧
      Lists r'.waiting (max n (due + 1)) fun j => f j ++ if Local (node r.plan i.val).op ∧ due = j then [i.val] else [] ⦄ := by
  intro due
  have M := umax W
  rw [cap_eq] at hr hd hg hf
  unfold run.after.Run.enlist
  refine spec_bind (node_at i hi) ?_
  rintro _ rfl
  refine spec_bind (Pₘ := fun y : Usize => y.val = due) ?_ fun ready hready => ?_
  · split
    · rename_i c; exact (spec_ok _).2 (max_eq_right (by simp at c; omega)).symm
    · rename_i c
      exact spec_bind (node_at i hi) fun _ e => (spec_ok _).2 (by rw [e]; exact (max_eq_left (by simpa using c)).symm)
  refine spec_bind (wait_until_spec r ready (by omega) h) fun r1 ⟨e1, L⟩ => ?_
  rw [hready] at L
  generalize r1.waiting = w at *
  subst e1
  have len : w.val.length = max n (due + 1) := by simpa using congrArg List.length L.1
  refine spec_bind (node_at i hi) ?_
  rintro _ rfl
  have same (c : ¬ Local (node r.plan i.val).op) :
      Lists w (max n (due + 1)) fun j => f j ++ if Local (node r.plan i.val).op ∧ due = j then [i.val] else [] := by simpa [c] using L
  have wait (c : Local (node r.plan i.val).op) (c' : (node r.plan i.val).op ≠ .Given) : (do
      let (v, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Usize)) w ready
      let v1 ← alloc.vec.Vec.push v i
      ok ({ r with waiting := back v1 } : run.Run)) ⦃ r' => r' = { r with waiting := r'.waiting, given := r'.given } ∧
      nats r'.given.val = nats r.given.val ++ (if (node r.plan i.val).op = .Given then [i.val] else []) ∧
      Lists r'.waiting (max n (due + 1)) fun j => f j ++ if Local (node r.plan i.val).op ∧ due = j then [i.val] else [] ⦄ := by
    rw [alloc.vec.Vec.index_mut_slice_index]
    refine spec_bind (alloc.vec.Vec.index_mut_usize_spec w ready (by show _ < w.val.length; omega)) fun ⟨v, back⟩ ⟨hv, hback⟩ => ?_
    change (do let v1 ← alloc.vec.Vec.push v i; ok ({ r with waiting := back v1 } : run.Run)) ⦃ _ ⦄
    have ev : nats v.val = f due := by
      have := congrArg (·[ready.val]?) L.1
      simpa [hv, hready, len, show due < max n (due + 1) by omega] using this
    have := hf due
    have : v.val.length < Usize.max := by rw [← nats_length, ev]; omega
    step as ⟨v1, hv1⟩
    refine ⟨by simp [c'], ?_, fun j hj => by simp [L.2 j hj]; omega⟩
    simp only [hback, alloc.vec.Vec.set_val_eq, List.map_set, L.1, hv1, hready]
    refine List.ext_getElem (by simp) fun j h1 h2 => ?_
    by_cases e : due = j
    · subst e; simp [c, ← ev, nats]
    · simp [List.getElem_set_ne e, e]
  cases e : (node r.plan i.val).op <;> simp only [bind_tc_ok, Bool.false_eq_true, if_false, if_true]
  case Given =>
    step as ⟨v, hv⟩
    exact ⟨by simp [hv, nats], by simpa [e] using same (by simp [e, Local])⟩
  case Second => exact (two _ _ e).elim
  all_goals
    refine spec_bind (node_at i hi) ?_
    rintro _ rfl
    simp only [e, bind_tc_ok, Bool.false_eq_true, if_false, if_true]
    first
      | exact (spec_ok _).2 ⟨rfl, by simp, by simpa [e] using same (by simp [e, Local])⟩
      | simpa only [e] using wait (by simp [e, Local]) (by simp [e])

end Refine.SeedEngine.Batch.Proof.After
