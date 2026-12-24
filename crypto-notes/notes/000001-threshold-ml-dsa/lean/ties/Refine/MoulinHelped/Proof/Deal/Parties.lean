import Refine.MoulinHelped.Proof.Deal.Reads
open MoulinHelped
/-! # Who receives, who reads a stream and who gets a point in a deal -/
noncomputable section
namespace Refine.Helped
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
variable {G : Setup} {t : MoulinHelped.Task G} {g : group.Group} {d : deal.Deal} {b : Bool} {i : Party G}
  {F : Type} {I : field.Scalar F} {h : Bool} {L : Laws I (modulus h)}

theorem deal_name_spec (b : Bool) : deal.Deal.name b ⦃ r => bytes r.val = text (if b then "kept" else "plain") ⦄ := by
  unfold deal.Deal.name
  cases b <;> simp only [Std.lift, bind_tc_ok, Bool.false_eq_true, if_true, if_false] <;>
    exact spec_mono (to_vec_spec _) fun r e => by rw [e]; simp only [Array.to_slice, Array.make]; decide +kernel
theorem parties_sub (b : Bool) : t.dealtTo b ⊆ partyList t := by
  intro j hj
  unfold Task.dealtTo at hj
  split_ifs at hj
  exacts [List.mem_append_left _ hj, List.mem_append_right _ hj, dealers_sub hj]
theorem new_pos (hg : GroupIs g t) : g.new > 0#usize ↔ t.receivers ≠ ∅ := by
  rw [← nonempty_iff_ne_empty, ← card_pos, ← hg.new]; exact Iff.rfl
theorem receivers_spec (hd : DealIs d t b) (hg : GroupIs g t) : deal.Deal.receivers d g ⦃ r => nats r.val = placesOf t (t.dealtTo b) ⦄ := by
  unfold deal.Deal.receivers Task.dealtTo
  rw [hd.kept]
  cases b
  · exact hg.dealers_spec
  · by_cases a : t.receivers = ∅
    · simp only [if_true, if_neg (fun e => (new_pos hg).1 e a), if_pos a]; exact hg.olds_spec
    · simp only [if_true, if_pos ((new_pos hg).2 a), if_neg a]; exact hg.news_spec
theorem deal_count_spec (S : Side L h) (hd : DealIs d t b) : deal.Deal.count I d ⦃ r => r.val = side h (t.plan.count t b) ⦄ := by
  unfold deal.Deal.count
  refine spec_bind side_p.modulus_spec fun i hi => spec_bind S.modulus_spec fun j hj => ?_
  have c := hd.counts
  have l : d.counts.val.length = 2 := d.counts.property
  obtain ⟨x, y, e⟩ := List.length_eq_two.1 l
  rw [e] at c
  simp only [nats, List.map_cons, List.map_nil, List.cons.injEq, and_true] at c
  cases h
  · rw [if_pos (UScalar.eq_of_val_eq (hj.trans hi.symm)), bind_tc_ok]
    step as ⟨r, er⟩
    simp [er, e, c.1, side]
  · rw [if_neg fun a => by rw [a, hi] at hj; exact absurd hj (by decide), bind_tc_ok]
    step as ⟨r, er⟩
    simp [er, e, c.2, side]
theorem width_facts (s : Sound t) : t.width + t.f = t.dealers.length ∧ 0 < t.width ∧ t.dealers.length ≤ 128 := by
  have := width_eq s.setup s.task
  have := s.olds_le
  have : t.dealers.length ≤ t.partyList.length := by
    rw [← List.toFinset_card_of_nodup (dealers_nodup t), Task.partyList, length_sort]; exact card_le_card (dealers_subset t)
  omega
theorem side_dealings (h : Bool) (t : MoulinHelped.Task G) (b : Bool) : side h (dealings t b) = MoulinMajority.Check.ceilDiv (side h (t.plan.count t b)) t.width := by cases h <;> rfl
theorem dealings_spec (S : Side L h) (hd : DealIs d t b) (hg : GroupIs g t) : deal.Deal.dealings I d g ⦃ r => r.val = side h (dealings t b) ⦄ := by
  have w := width_facts hg.sound
  unfold deal.Deal.dealings deal.per
  refine spec_bind (deal_count_spec S hd) fun c hc => spec_bind hg.dealers_spec fun v hv => ?_
  have l : v.val.length = t.dealers.length := by simpa [placesOf] using congrArg List.length hv
  have f := hg.f
  step as ⟨k, ek⟩
  have : k.val = t.width := by scalar_tac
  exact spec_mono (core.num.Usize.div_ceil_spec c k (by omega)) fun r e => by rw [e, hc, this, side_dealings]; rfl
theorem take_rotate {α : Type} (l : List α) (s n : ℕ) (hn : n ≤ l.length) (z : α) :
    (l.rotate s).take n = (List.range n).map fun k => l.getD ((s + k) % l.length) z := by
  refine List.ext_getElem (by simp [hn]) fun k h1 h2 => ?_
  have hk : k < n := by simpa using h2
  rw [List.getElem_take, List.getElem_rotate, List.getElem_map, List.getElem_range,
    List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))]
  simp only [Nat.add_comm]
/-- The circle from which the seeded parties are taken, and their count. -/
theorem circle_eq (s : Sound t) (hi : i ∈ t.dealers) (b : Bool) (hd : b = true ∨ t.receivers = ∅) :
    (if i ∈ t.dealtTo b then t.dealers else t.dealtTo b) = (if b ∧ t.receivers ≠ ∅ then t.receiverList else t.dealers) ∧
      t.degree b + 1 ≤ (if b ∧ t.receivers ≠ ∅ then t.receiverList else t.dealers).length := by
  have m := dealer_mem_seats s.task hi b
  have c := seeded_card s.setup s.task b hd hi
  have e : (if i ∈ t.dealtTo b then t.dealers else t.dealtTo b) = (if b ∧ t.receivers ≠ ∅ then t.receiverList else t.dealers) := by
    by_cases a : b = false ∨ t.receivers = ∅
    · rw [if_pos (m.2 a), if_neg (by rcases a with a | a <;> simp [a])]
    · rw [if_neg (mt m.1 a)]
      obtain ⟨rfl, a'⟩ : b = true ∧ t.receivers ≠ ∅ := by simpa using a
      rw [if_pos ⟨rfl, a'⟩, Task.dealtTo, if_pos rfl, if_neg a']; rfl
  refine ⟨e, ?_⟩
  rw [List.toFinset_card_of_nodup (seeded_nodup s.setup s.task b hi), Task.seeded, e, List.length_take, List.length_rotate] at c
  omega
theorem deal_seeded_spec (hd : DealIs d t b) (hg : GroupIs g t) (hi : i ∈ t.dealers) {p : Usize} (e : p.val = placeOf t i) :
    deal.Deal.seeded d g p ⦃ r => nats r.val = placesOf t (t.seeded b i) ⦄ := by
  obtain ⟨c1, c2⟩ := circle_eq hg.sound hi b hd.real
  have w := width_facts hg.sound
  have nl := hg.sound.news_le
  have big := usize_big
  unfold deal.Deal.seeded
  refine spec_bind hg.dealers_spec fun v hv => ?_
  refine spec_bind (Pₘ := fun x : Bool => x = true ↔ b ∧ t.receivers ≠ ∅) ?_ fun x hx => ?_
  · unfold deal.Deal.to_new; rw [hd.kept]
    cases b
    · simp
    · simp only [if_true, spec_ok, decide_eq_true_eq, true_and]; exact new_pos hg
  refine spec_bind (Pₘ := fun c : alloc.vec.Vec Usize => nats c.val = placesOf t (if b ∧ t.receivers ≠ ∅ then t.receiverList else t.dealers)) ?_ fun c hc => ?_
  · by_cases a : b ∧ t.receivers ≠ ∅
    · rw [if_pos (hx.2 a), if_pos a]; exact hg.news_spec
    · rw [if_neg (mt hx.1 a), if_neg a]; exact hg.dealers_spec
  refine spec_bind (position_spec v.deref p (by rw [deref_val, hv]; exact placesOf_nodup dealers_sub (dealers_nodup t))) fun q hq => ?_
  rw [deref_val, hv, e, idxOf_places (dealers_sub hi)] at hq
  have ql : q.val < t.dealers.length := hq ▸ List.idxOf_lt_length_of_mem hi
  step as ⟨start, es⟩
  refine spec_bind (Pₘ := fun n : Usize => n.val = t.degree b + 1) ?_ fun n hn => ?_
  · have f := hg.f
    by_cases a : b ∧ t.receivers ≠ ∅
    · obtain ⟨S, k, ρ, rfl⟩ : ∃ S k ρ, t = .reshare S k ρ := by
        by_contra u; exact a.2 ((new_eq_empty hg.sound.task).2 fun S k ρ e => u ⟨S, k, ρ, e⟩)
      obtain ⟨rfl, -⟩ := id a
      have nf : g.new_f.val = Task.degree (.reshare S k ρ) true := hg.newF
      rw [if_pos a] at c2
      rw [if_pos (hx.2 a)]
      step as ⟨n, en⟩
      omega
    · rw [if_neg (mt hx.1 a), degree_of hg.sound.task b (by cases b <;> simp_all)]
      step as ⟨n, en⟩
      omega
  rw [Task.seeded, c1, take_rotate _ _ _ c2 i, ← hq]
  generalize hC : (if b ∧ t.receivers ≠ ∅ then t.receiverList else t.dealers) = C at *
  have cl : c.val.length = C.length := by simpa [placesOf] using congrArg List.length hc
  have c128 : C.length ≤ 128 := by rw [← hC]; split_ifs <;> omega
  unfold deal.Deal.seeded_loop
  refine index_loop _ (fun k (out : alloc.vec.Vec Usize) => nats out.val = placesOf t ((List.range k).map fun k => C.getD ((q.val + 1 + k) % C.length) i))
    _ _ _ _ (by simp) rfl ?_ ?_
  · intro k it it' out hk en I0
    have ol : out.val.length = k.val := by simpa [placesOf] using congrArg List.length I0
    simp only [deal.Deal.seeded_loop.body, en, bind_tc_ok]
    step as ⟨a, ea⟩
    step as ⟨m, em⟩
    have ml : m.val < c.val.length := by rw [em]; exact Nat.mod_lt _ (by simp; omega)
    step as ⟨y, ey⟩
    step as ⟨out', eo⟩
    refine ⟨_, rfl, ?_⟩
    rw [eo, nats_append, I0, List.range_succ, List.map_append, placesOf, placesOf, List.map_append]
    have := congrArg (·[m.val]?) hc
    simp only [nats, placesOf, List.getElem?_map, List.getElem?_eq_getElem ml, List.getElem?_eq_getElem (cl ▸ ml), Option.map_some,
      Option.some.injEq] at this
    have em' : (q.val + 1 + k.val) % C.length = m.val := by rw [em, ea, es, ← cl]; simp
    simp [nats, ey, this, em', List.getElem?_eq_getElem (cl ▸ ml)]
  · intro it it' out en I0
    simp only [deal.Deal.seeded_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ I0⟩
theorem seeded_sub (s : Sound t) (hi : i ∈ t.dealers) : t.seeded b i ⊆ t.dealtTo b := fun j hj => by
  simpa using seeded_subset s.setup s.task b hi (List.mem_toFinset.2 hj)
theorem unseeded_spec (hd : DealIs d t b) (hg : GroupIs g t) (hi : i ∈ t.dealers) {p : Usize} (e : p.val = placeOf t i) :
    deal.Deal.unseeded d g p ⦃ r => nats r.val = placesOf t ((Field.deal b).targets t i) ⦄ := by
  unfold deal.Deal.unseeded
  refine spec_bind (receivers_spec hd hg) fun v hv => spec_bind (deal_seeded_spec hd hg hi e) fun s hs => ?_
  have vl : v.val.length = (t.dealtTo b).length := by simpa [placesOf] using congrArg List.length hv
  unfold deal.Deal.unseeded_loop
  refine index_loop _ (fun k (out : alloc.vec.Vec Usize) => nats out.val = placesOf t (((t.dealtTo b).take k).filter (t.Unseeded b i ·)) ∧ out.val.length ≤ k)
    _ _ _ _ (by simp) ⟨rfl, le_rfl⟩ ?_ ?_
  · intro k it it' out hk en ⟨I0, ol⟩
    have hk : k.val < v.val.length := by simpa using hk
    have hk' : k.val < (t.dealtTo b).length := vl ▸ hk
    have at' : v.val[k.val].val = placeOf t (t.dealtTo b)[k.val] := by
      have := congrArg (·[k.val]?) hv
      simpa only [nats, placesOf, List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk', Option.map_some,
        Option.some.injEq] using this
    have mj := parties_sub b (List.getElem_mem hk')
    rw [List.take_succ_eq_append_getElem hk', List.filter_append]
    simp only [deal.Deal.unseeded_loop.body, en, bind_tc_ok]
    step as ⟨y, ey⟩
    by_cases a : (t.dealtTo b)[k.val] = i
    · rw [if_neg (by simp only [bne_iff_ne, ne_eq, not_not]; exact UScalar.eq_of_val_eq (by rw [ey, at', a, e]))]
      exact (spec_ok _).2 ⟨_, rfl, by simp [I0, Task.Unseeded, a], by omega⟩
    · rw [if_pos (by simp only [bne_iff_ne]; intro u; exact a (placeOf_inj mj (by rw [← at', ← ey, u, e])))]
      step as ⟨y1, ey1⟩
      refine spec_bind (has_spec _ _) fun q hq => ?_
      rw [deref_val, hs, ey1, at', placeOf_mem mj] at hq
      by_cases u : (t.dealtTo b)[k.val] ∈ t.seeded b i
      · rw [if_pos (hq.2 u)]
        exact (spec_ok _).2 ⟨_, rfl, by simp [I0, Task.Unseeded, u], by omega⟩
      · rw [if_neg (mt hq.1 u)]
        step as ⟨y2, ey2⟩
        step as ⟨out', eo⟩
        refine ⟨_, rfl, ?_, by simp [eo]; omega⟩
        rw [eo, nats_append, I0]
        simp [placesOf, nats, Task.Unseeded, u, a, hi, ey2, at']
  · intro it it' out en I0
    simp only [deal.Deal.unseeded_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [I0.1, List.take_of_length_le (by simp [vl])]; rfl⟩
end Refine.Helped
