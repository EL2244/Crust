import Refine.SeedEngine.Proof.Parts.Top
import Refine.SeedEngine.Statement.PartCalls
/-! # The last reads of wires -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Classical
namespace Parts
variable {n : ℕ} {l : List (ℕ × ℕ)}

theorem nothing_spec (c : Usize) : run.nothing c ⦃ r => r.val = List.replicate c.val .None ⦄ := by
  unfold run.nothing run.nothing_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec store.Data) => r.val = List.replicate k .None) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi e p
    have : r.val.length < Usize.max := by rw [p, List.length_replicate]; scalar_tac
    simp only [run.nothing_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨r', hr⟩
    exact ⟨_, rfl, by rw [hr, p, List.replicate_succ']⟩
  · rintro it it' r e p
    simp only [run.nothing_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact spec_ok _ |>.2 ⟨_, rfl, p⟩

theorem raise_spec (last : Slice Usize) (w to' : Usize) (h : w.val < last.val.length) :
    run.raise last w to' ⦃ r => nats r.val = (nats last.val).set w.val (max last.val[w.val].val to'.val) ⦄ := by
  unfold run.raise
  step as ⟨i, hi⟩
  split
  · step as ⟨s, hs⟩
    rw [hs, ← hi, max_eq_right (by scalar_tac)]
    simp [nats, List.map_set]
  · rw [spec_ok, max_eq_left (by scalar_tac)]
    refine List.ext_getElem (by simp) fun j h1 h2 => ?_
    rw [List.getElem_set]
    split
    · subst j; simp [nats]
    · rfl

/-- A vector is lent as a slice, raised and given back. -/
theorem lend (last : alloc.vec.Vec Usize) (h : Up n l last.val) : ∃ s back, alloc.vec.Vec.deref_mut last = (s, back) ∧
    ∀ w to' : Usize, w.val < n → run.raise s w to' ⦃ r => Up n (l ++ [(w.val, to'.val)]) (back r).val ⦄ := by
  obtain ⟨s, back, e1, e2, e3⟩ := Terms.deref_mut_eq last
  rw [← e2] at h
  exact ⟨s, back, e1, fun w to' hw => spec_mono (raise_spec s w to' (h.length ▸ hw)) fun r hr => e3 r ▸ h.raise _ hr⟩
theorem raise_some (last : alloc.vec.Vec Usize) (o : Option Wire) (to' : Usize) (h : Up n l last.val) (ho : ∀ w ∈ o, w.val < n) :
    (match o with
      | none => ok last
      | some w => do
        let (s, back) ← lift (alloc.vec.Vec.deref_mut last)
        let s1 ← run.raise s w to'
        ok (back s1)) ⦃ r => Up n (l ++ o.toList.map (·.val, to'.val)) r.val ⦄ := by
  cases o with
  | none => simpa using h
  | some w =>
    obtain ⟨s, back, e, up⟩ := lend last h
    simp only [lift, e, bind_tc_ok, uncurry_apply_pair]
    exact spec_bind (up w to' (ho w rfl)) fun r hr => spec_ok _ |>.2 hr

theorem nodes_spec (P : Plan) (last : alloc.vec.Vec Usize) (g : ℕ → List (ℕ × ℕ)) (h : Up n l last.val)
    (hg : g = fun i => (operands (node P i).op).map (·, (node P i).ready.val) ++
      [(i, if (node P i).ring = .Bit ∧ (node P i).output = false then (node P i).ready.val else Usize.max)])
    (hn : ∀ r ∈ (List.range P.nodes.val.length).flatMap g, r.1 < n) :
    run.last_reads_loop0 ⟨0#usize, P.nodes.len⟩ P.nodes last ⦃ r => Up n (l ++ (List.range P.nodes.val.length).flatMap g) r.val ⦄ := by
  unfold run.last_reads_loop0
  refine spec_mono (up_loop (·.val) id (List.range P.nodes.val.length) g _ _ last (by simp) h ?_ ?_) (by rintro _ ⟨y, rfl, p⟩; exact p)
  · intro i it it' x l' hi e p
    have hi : i.val < P.nodes.val.length := by simpa using hi
    have ok' : ∀ r ∈ g i.val, r.1 < n := fun r hr => hn r (List.mem_flatMap.2 ⟨_, List.mem_range.2 hi, hr⟩)
    rw [List.getElem_range]
    simp only [hg, List.forall_mem_append, List.forall_mem_map, List.forall_mem_singleton] at ok' ⊢
    simp only [run.last_reads_loop0.body, e, Terms.node_read hi, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (Terms.operands_spec _) fun reads hr => ?_
    rw [← hr] at ok' ⊢
    unfold run.last_reads_loop0_loop0
    refine spec_bind (up_loop (·.val) id reads.val (fun a => [(a.val, (node P i.val).ready.val)]) _ _ x (by simp) p ?_ ?_) ?_
    · intro k it it' y l' hk e p
      obtain ⟨s, back, e1, up⟩ := lend y p
      simp only [run.last_reads_loop0_loop0.body, e, Terms.node_read hi, lift, e1, bind_tc_ok, uncurry_apply_pair]
      step as ⟨w, hw⟩
      subst hw
      exact spec_bind (up _ _ (ok'.1 _ (List.mem_map_of_mem (List.getElem_mem hk)))) fun r hr => spec_ok _ |>.2 ⟨_, rfl, hr⟩
    · intro it it' y e
      simp [run.last_reads_loop0_loop0.body, e]
    · rintro y ⟨_, rfl, q⟩
      obtain ⟨s, back, e1, up⟩ := lend y q
      simp only [ringEq_eq, lift, e1, bind_tc_ok, uncurry_apply_pair]
      refine spec_bind (Pₘ := fun own : Usize => own.val =
        if (node P i.val).ring = .Bit ∧ (node P i.val).output = false then (node P i.val).ready.val else Usize.max) ?_ fun own ho => ?_
      · by_cases c : (node P i.val).ring = .Bit <;> cases (node P i.val).output <;> simp [c]
      · refine spec_bind (up i own ok'.2) fun r hr => spec_ok _ |>.2 ⟨_, rfl, ?_⟩
        rw [← ho, ← List.append_assoc]
        simpa [List.flatMap_singleton', List.map_eq_flatMap, List.flatMap_assoc] using hr
  · intro it it' y e
    simp [run.last_reads_loop0.body, e]

theorem lines_spec (v : alloc.vec.Vec Line) (a b : Usize) (last : alloc.vec.Vec Usize) (g : Line → List (ℕ × ℕ)) (h : Up n l last.val)
    (hg : g = fun l => (l.form.products.val.flatMap fun p => [(p.1.val, b.val), (p.2.val, b.val)]) ++
      (l.form.linear.toList ++ l.wire.toList ++ l.parts.val ++ l.dot.toList.flatMap fun d => [d.left.wire, d.right.wire]).map (·.val, a.val))
    (hn : ∀ r ∈ v.val.flatMap g, r.1 < n) :
    run.last_reads_loop1 ⟨0#usize, v.len⟩ v a last b ⦃ r => Up n (l ++ v.val.flatMap g) r.val ⦄ := by
  unfold run.last_reads_loop1
  refine spec_mono (up_loop (·.val) id v.val g _ _ last (by simp) h ?_ ?_) (by rintro _ ⟨y, rfl, p⟩; exact p)
  · intro i it it' x l' hi e p
    have ok' : ∀ r ∈ g v.val[i.val], r.1 < n := fun r hr => hn r (List.mem_flatMap.2 ⟨_, List.getElem_mem hi, hr⟩)
    simp only [run.last_reads_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨t, ht⟩
    rw [← ht] at ok' ⊢
    simp only [hg, List.map_append, List.forall_mem_append, List.forall_mem_map, Option.mem_toList] at ok' ⊢
    unfold run.last_reads_loop1_loop0
    refine spec_bind (up_loop (·.val) id t.form.products.val (fun p => [(p.1.val, b.val), (p.2.val, b.val)]) _ _ x (by simp) p ?_ ?_) ?_
    · intro k it it' y l' hk e p
      obtain ⟨s, back, e1, up⟩ := lend y p
      have ok1 := fun r hr => ok'.1 r (List.mem_flatMap.2 ⟨_, List.getElem_mem hk, hr⟩)
      simp only [List.forall_mem_cons] at ok1
      simp only [run.last_reads_loop1_loop0.body, e, lift, e1, bind_tc_ok, uncurry_apply_pair]
      step as ⟨w, w', hw⟩
      rw [← hw] at ok1 ⊢
      refine spec_bind (up w b ok1.1) fun r hr => ?_
      obtain ⟨s, back, e1, up⟩ := lend _ hr
      simp only [e1, uncurry_apply_pair]
      step as ⟨u, u', hu⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hu.trans hw.symm)
      exact spec_bind (up _ b ok1.2.1) fun r hr => spec_ok _ |>.2 ⟨_, rfl, by simpa using hr⟩
    · intro it it' y e
      simp [run.last_reads_loop1_loop0.body, e]
    · rintro z ⟨_, rfl, q⟩
      refine spec_bind (raise_some z _ a q ok'.2.1.1.1) fun y hy => ?_
      refine spec_bind (raise_some y _ a hy ok'.2.1.1.2) fun y hy => ?_
      unfold run.last_reads_loop1_loop1
      refine spec_bind (up_loop (·.val) id t.parts.val (fun w => [(w.val, a.val)]) _ _ y (by simp) hy ?_ ?_) ?_
      · intro k it it' y l' hk e p
        obtain ⟨s, back, e1, up⟩ := lend y p
        simp only [run.last_reads_loop1_loop1.body, e, lift, e1, bind_tc_ok, uncurry_apply_pair]
        step as ⟨w, hw⟩
        subst hw
        exact spec_bind (up _ _ (ok'.2.1.2 _ (List.getElem_mem hk))) fun r hr => spec_ok _ |>.2 ⟨_, rfl, hr⟩
      · intro it it' y e
        simp [run.last_reads_loop1_loop1.body, e]
      · rintro y ⟨_, rfl, q⟩
        have last := ok'.2.2
        cases c : t.dot with
        | none => exact spec_ok _ |>.2 ⟨_, rfl, by simpa [List.map_eq_flatMap] using q⟩
        | some d =>
          simp only [c, Option.toList_some, List.flatMap_singleton, List.forall_mem_cons] at last
          obtain ⟨s, back, e1, up⟩ := lend y q
          simp only [lift, e1, bind_tc_ok, uncurry_apply_pair, id]
          refine spec_bind (up _ a last.1) fun r hr => ?_
          obtain ⟨s, back, e1, up⟩ := lend _ hr
          simp only [e1, uncurry_apply_pair]
          exact spec_bind (up _ a last.2.1) fun r hr => spec_ok _ |>.2 ⟨_, rfl, by simpa [List.map_eq_flatMap] using hr⟩
  · intro it it' y e
    simp [run.last_reads_loop1.body, e]

theorem steps_spec (v : alloc.vec.Vec Step) (last : alloc.vec.Vec Usize) (g : Step → List (ℕ × ℕ)) (h : Up n l last.val)
    (hg : g = fun s => (s.mask.toList ++ s.also.val.map (·.1)).map (·.val, Usize.max)) (hn : ∀ r ∈ v.val.flatMap g, r.1 < n) :
    run.last_reads_loop2 ⟨0#usize, v.len⟩ v last ⦃ r => Up n (l ++ v.val.flatMap g) r.val ⦄ := by
  unfold run.last_reads_loop2
  refine spec_mono (up_loop (·.val) id v.val g _ _ last (by simp) h ?_ ?_) (by rintro _ ⟨y, rfl, p⟩; exact p)
  · intro i it it' x l' hi e p
    have ok' : ∀ r ∈ g v.val[i.val], r.1 < n := fun r hr => hn r (List.mem_flatMap.2 ⟨_, List.getElem_mem hi, hr⟩)
    simp only [run.last_reads_loop2.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨t, ht⟩
    rw [← ht] at ok' ⊢
    simp only [hg, List.map_append, List.forall_mem_append, List.forall_mem_map, Option.mem_toList] at ok' ⊢
    refine spec_bind (raise_some x _ _ p ok'.1) fun y hy => ?_
    step as ⟨t', ht'⟩
    obtain rfl : t' = t := ht'.trans ht.symm
    unfold run.last_reads_loop2_loop0
    refine spec_bind (up_loop (·.val) id t'.also.val (fun a => [(a.1.val, Usize.max)]) _ _ y (by simp) hy ?_ ?_) ?_
    · intro k it it' y l' hk e p
      obtain ⟨s, back, e1, up⟩ := lend y p
      simp only [run.last_reads_loop2_loop0.body, e, lift, e1, bind_tc_ok, uncurry_apply_pair]
      step as ⟨u, hu⟩
      obtain rfl : u = t' := hu.trans ht.symm
      step as ⟨w, w', hw⟩
      refine spec_bind (up w _ (by have := ok'.2 _ (List.getElem_mem hk); rwa [← hw] at this)) fun r hr => spec_ok _ |>.2 ⟨_, rfl, ?_⟩
      rw [← hw]; simpa using hr
    · intro it it' y e
      simp [run.last_reads_loop2_loop0.body, e]
    · rintro _ ⟨y, rfl, q⟩
      exact spec_ok _ |>.2 ⟨_, rfl, by simpa [List.map_eq_flatMap, List.flatMap_assoc] using q⟩
  · intro it it' y e
    simp [run.last_reads_loop2.body, e]

theorem numbers_spec (v : alloc.vec.Vec Numbers) (k : Link) (last : alloc.vec.Vec Usize) (h : Up n l last.val) (hk : k.after.val + 4 ≤ Usize.max)
    (hn : ∀ w ∈ v.val.flatMap fun x => x.bits.val.map (·.1), w.val < n) :
    run.last_reads_loop3 ⟨0#usize, v.len⟩ v last k ⦃ r k' => k' = k ∧
      Up n (l ++ (v.val.flatMap fun x => x.bits.val.map (·.1)).map (·.val, k.after.val + 4)) r.val ⦄ := by
  unfold run.last_reads_loop3
  refine index_loop _ (fun j (r : alloc.vec.Vec Usize × Link) => r.2 = k ∧
    Up n (l ++ ((v.val.take j).flatMap fun x => x.bits.val.map (·.1)).map (·.val, k.after.val + 4)) r.1.val) _ _ _ (last, k) (by simp)
    ⟨rfl, by simpa using h⟩ ?_ ?_
  · rintro i it it' ⟨x, k⟩ hi e ⟨rfl, p⟩
    have hi : i.val < v.val.length := by simpa using hi
    simp only [run.last_reads_loop3.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨t, ht⟩
    unfold run.last_reads_loop3_loop0
    refine spec_bind (up_loop (·.val) (·, k) t.bits.val (fun a => [(a.1.val, k.after.val + 4)]) _ _ x (by simp) p ?_ ?_) ?_
    · intro j it it' y l' hj e p
      obtain ⟨s, back, e1, up⟩ := lend y p
      simp only [run.last_reads_loop3_loop0.body, e, lift, e1, bind_tc_ok, uncurry_apply_pair]
      step as ⟨t', ht'⟩
      obtain rfl : t' = t := ht'.trans ht.symm
      step as ⟨w, u, hw⟩
      step as ⟨a, ha⟩
      refine spec_bind (up w a (hn _ (List.mem_flatMap.2 ⟨_, ht ▸ List.getElem_mem hi, List.mem_map.2 ⟨_, List.getElem_mem hj, by rw [← hw]⟩⟩)))
        fun r hr => spec_ok _ |>.2 ⟨_, rfl, ?_⟩
      rw [← hw, ← show a.val = k.after.val + 4 from ha]; exact hr
    · intro it it' y e
      simp [run.last_reads_loop3_loop0.body, e]
    · rintro _ ⟨y, rfl, q⟩
      refine spec_ok _ |>.2 ⟨_, rfl, rfl, ?_⟩
      rw [List.take_add_one, List.getElem?_eq_getElem hi, ← ht]
      simpa [List.map_eq_flatMap, List.flatMap_assoc] using q
  · rintro it it' ⟨x, k⟩ e ⟨rfl, p⟩
    simp only [run.last_reads_loop3.body, e, bind_tc_ok, uncurry_apply_pair]
    exact spec_ok _ |>.2 ⟨_, rfl, rfl, by simpa using p⟩

theorem dealers_spec (v : alloc.vec.Vec Dealer) (a : Usize) (last : alloc.vec.Vec Usize) (h : Up n l last.val) (ha : a.val + 4 ≤ Usize.max)
    (hn : ∀ w ∈ v.val.flatMap fun d => d.sums.val.flatMap fun s => [s.nu_bits, s.quotients], w.val < n) :
    run.last_reads_loop4 ⟨0#usize, v.len⟩ last a v ⦃ r =>
      Up n (l ++ (v.val.flatMap fun d => d.sums.val.flatMap fun s => [s.nu_bits, s.quotients]).map (·.val, a.val + 4)) r.val ⦄ := by
  unfold run.last_reads_loop4
  refine spec_mono (up_loop (·.val) id v.val (fun d => d.sums.val.flatMap fun s => [(s.nu_bits.val, a.val + 4), (s.quotients.val, a.val + 4)])
    _ _ last (by simp) h ?_ ?_) (by rintro _ ⟨y, rfl, p⟩; simpa [List.map_flatMap] using p)
  · intro i it it' x l' hi e p
    simp only [run.last_reads_loop4.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨t, ht⟩
    rw [← ht]
    unfold run.last_reads_loop4_loop0
    refine spec_bind (up_loop (·.val) id t.sums.val (fun s => [(s.nu_bits.val, a.val + 4), (s.quotients.val, a.val + 4)]) _ _ x (by simp) p ?_ ?_) ?_
    · intro j it it' y l' hj e p
      obtain ⟨s, back, e1, up⟩ := lend y p
      have ok1 := fun w hw => hn w (List.mem_flatMap.2 ⟨_, ht ▸ List.getElem_mem hi, List.mem_flatMap.2 ⟨_, List.getElem_mem hj, hw⟩⟩)
      simp only [List.forall_mem_cons] at ok1
      simp only [run.last_reads_loop4_loop0.body, e, lift, e1, bind_tc_ok, uncurry_apply_pair]
      step as ⟨t', ht'⟩
      obtain rfl : t' = t := ht'.trans ht.symm
      step as ⟨u, hu⟩
      subst hu
      step as ⟨b, hb⟩
      refine spec_bind (up _ b ok1.1) fun r hr => ?_
      obtain ⟨s, back, e1, up⟩ := lend _ hr
      simp only [e1, uncurry_apply_pair]
      step as ⟨t', ht'⟩
      obtain rfl : t' = _ := ht'.trans ht.symm
      step as ⟨u, hu⟩
      subst hu
      step as ⟨c, hc⟩
      refine spec_bind (up _ c ok1.2.1) fun r hr => spec_ok _ |>.2 ⟨_, rfl, ?_⟩
      simpa [show b.val = a.val + 4 from hb, show c.val = a.val + 4 from hc] using hr
    · intro it it' y e
      simp [run.last_reads_loop4_loop0.body, e]
    · rintro _ ⟨y, rfl, q⟩
      exact spec_ok _ |>.2 ⟨_, rfl, q⟩
  · intro it it' y e
    simp [run.last_reads_loop4.body, e]

end Parts
open Parts

theorem lastReads_holds : LastReads := by
  rintro W P hP ⟨h1, h2, h3, h4⟩
  have M := umax W
  rw [cap_eq] at h2 h3
  have f0 : 0 < P.folds.val.length := List.length_pos_iff.2 (hP.in_batch h4).2
  show run.last_reads P ⦃ r => Up _ (readers P) r.val ⦄
  simp only [readers, List.forall_mem_append, getElem!_pos P.folds.val 0 f0] at h1 ⊢
  obtain ⟨⟨⟨r1, r2⟩, r3⟩, r4⟩ := h1
  unfold run.last_reads
  refine spec_bind (fromElem_spec core.clone.CloneUsize 0#usize rfl _) fun last hl => ?_
  refine spec_bind (nodes_spec P last _ (by rw [hl]; simpa using up_zero _) rfl r1) fun y p => ?_
  step as ⟨f, hf⟩
  step as ⟨b, hb⟩
  step as ⟨i2, e2⟩
  have e2 : i2.val = if P.folds.val[0].blocks.val = [] then 0 else 1 := by
    rw [e2, hb, hf]; split <;> simp [*]
  have : i2.val ≤ 1 := by rw [e2]; split <;> omega
  step as ⟨i3, e3⟩
  step as ⟨f1, hf1⟩
  step as ⟨i4, e4⟩
  have e4 : i4.val = P.folds.val[0].split.toNat := by rw [e4, hf1]
  have := Bool.toNat_le P.folds.val[0].split
  step as ⟨folded, e5⟩
  rw [← e2, ← e4, ← e3, ← e5] at r2 ⊢
  refine spec_bind (lines_spec _ _ folded y _ p rfl r2) fun y p => ?_
  refine spec_bind (steps_spec _ y _ p rfl r3) fun y p => ?_
  cases hk : P.link with
  | none => simpa using p
  | some k =>
    have := h3 k hk
    simp only [hk, Option.toList_some, List.flatMap_singleton, List.forall_mem_map, List.forall_mem_append] at r4
    refine spec_bind (numbers_spec _ k y p (by omega) r4.1) ?_
    rintro ⟨y, _⟩ ⟨rfl, p⟩
    exact spec_mono (dealers_spec _ _ y p (by omega) r4.2) fun r q => by simpa using q

end Refine.SeedEngine.Batch.Proof
