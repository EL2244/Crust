import Refine.Yedoma.Proof.Script.ReadBase
/-! # Living attempts, marks and the replies of Shift -/
noncomputable section
namespace Refine.Yedoma.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust yedoma Classical
open _root_.seed_engine.program (Wire Public)
open Refine.SeedEngine (Words64 bit)
open Common (Bytes Vec Fq q)
open Read
variable [X : Engine] {S : Type}

/-- Pairs of words as pairs of numbers. -/
abbrev pairs (l : List (Usize × Usize)) : List (ℕ × ℕ) := l.map fun x => (x.1.val, x.2.val)
@[step] theorem living_follows (c : sign.Script) (side : Usize) (h : c.tries.val.length ≤ 16) :
    sign.Script.living c side ⦃ r => pairs r.val = (Script.of c).living side.val ⦄ := by
  unfold sign.Script.living sign.Script.living_loop
  let g (k : ℕ) : List (ℕ × ℕ) := ((List.range k).filter ((Script.of c).tries[·]!.alive)).flatMap
    fun a => if side.val = 1 then [(a, 1), (a, 2)] else [(a, side.val)]
  refine index_loop _ (fun k out => pairs out.val = g k ∧ out.val.length ≤ 2 * k) _ _ _ _ (by simp) (by simp [g]) ?_ ?_
  · rintro i it it' out hi e ⟨h1, h2⟩
    have hi : i.val < c.tries.val.length := by simpa using hi
    have al : (Script.of c).tries[i.val]!.alive = c.tries.val[i.val].alive := by
      simp [Script.of, Try.of, hi]
    have big := usize_big
    have gs : g (i.val + 1) = g i.val ++ if c.tries.val[i.val].alive then
        (if side.val = 1 then [(i.val, 1), (i.val, 2)] else [(i.val, side.val)]) else [] := by
      simp only [g, List.range_succ, List.filter_append, List.flatMap_append, List.filter_singleton, al]
      cases c.tries.val[i.val].alive <;> simp
    rw [gs, ← h1]
    simp only [sign.Script.living_loop.body, e, bind_tc_ok]
    step as ⟨t, ht⟩
    cases ha : c.tries.val[i.val].alive
    · simp only [ht, ha, Bool.false_eq_true, if_false, bind_tc_ok]
      step as ⟨t1, ht1⟩
      simp only [ht1, ha, Bool.false_eq_true, if_false]
      exact (spec_ok _).2 ⟨_, rfl, by simp, by omega⟩
    · simp only [ht, ha, if_true]
      step as ⟨o1, ho1⟩
      step as ⟨t1, ht1⟩
      simp only [ht1, ha, if_true]
      have l1 : o1.val.length = out.val.length + 1 := by simp [ho1]
      split
      · next hs =>
        step as ⟨o2, ho2⟩
        try refine ⟨_, rfl, ?_⟩
        refine ⟨?_, by simp [ho2, ho1]; omega⟩
        simp [ho2, ho1, hs]
      · next hs =>
        have : side.val ≠ 1 := fun e => hs (by scalar_tac)
        exact (spec_ok _).2 ⟨_, rfl, by simp [ho1, this], by omega⟩
  · rintro it it' out e ⟨h1, -⟩
    simp only [sign.Script.living_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [h1]; simp [g, Script.living, Script.of]
@[step] theorem single_follows (c : sign.Script) : sign.Script.single c ⦃ b => (b = true ↔ (Script.of c).single) ⦄ := by
  unfold sign.Script.single
  simp only [spec_ok, Script.single, Script.of, List.length_map, decide_eq_true_eq]
  constructor <;> intro h <;> scalar_tac
omit X in
@[step] theorem in_doubt_follows (k : count.Count) :
    sign.in_doubt k ⦃ r => r.map (·.val) = match Tally.of k with | .band _ d => some d.length | _ => none ⦄ := by
  cases k <;> simp [sign.in_doubt, Tally.of, nats]

omit X in
theorem clear_follows (I : sign.Shown S) (t : sign.Try) (part : Usize) (x : S) {y : Places} {w : U64}
    (hy : (Try.of t).parts[part.val]? = some y) (hw : Script.marksOf (shownBy I x) y = some w) :
    sign.Try.clear I t part x ⦃ b => b = decide (w = 0#u64) ⦄ := by
  simp only [Try.of, List.getElem?_map, Option.map_eq_some_iff] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨hp, rfl⟩ := List.getElem?_eq_some_iff.1 hz
  unfold sign.Try.clear
  step as ⟨p, hp⟩
  rw [← hp] at hw
  simp only [Script.marksOf, Places.of] at hw
  split
  · next hm => simp only [hm, Option.elim_none, Option.some.injEq] at hw; simp [← hw]
  · next u hm =>
    simp only [hm, Option.elim_some, Option.bind_eq_some_iff] at hw
    obtain ⟨l, hl, hw⟩ := hw
    obtain ⟨s, es, rfl, -⟩ := shown_bits hl
    obtain ⟨h0, rfl⟩ := List.getElem?_eq_some_iff.1 hw
    rw [es, bind_tc_ok]
    step as ⟨i, hi⟩
    simp [hi]
theorem filter_follows (I : sign.Shown S) (c : sign.Script) (side : Usize) (x : S) (h : c.tries.val.length ≤ 16) :
    Follows (sign.Script.filter I c side x) (Script.filter (shownBy I x) side.val (.of c)) Eq IsScript := by
  intro b t hb
  simp only [Script.filter, run_bind, run_get, Option.some.injEq, Prod.mk.injEq, run_pure, forM_as_fold] at hb
  obtain ⟨_, _, ⟨rfl, rfl⟩, ⟨⟩, s, run, _, _, ⟨rfl, rfl⟩, rfl, rfl⟩ := hb
  unfold sign.Script.filter
  step as ⟨all, hall⟩
  rw [← hall] at run
  have : sign.Script.filter_loop I ⟨0#usize, all.len⟩ c x all ⦃ c' => Script.of c' = s ∧ c'.tries.val.length ≤ 16 ⦄ := by
    unfold sign.Script.filter_loop
    refine list_follows _ _ _ (fun _ c' _ s' => Script.of c' = s' ∧ c'.tries.val.length ≤ 16) _ _ _ _ (by simp) run ⟨rfl, h⟩ ?_ ?_
    · rintro i it it' c' ⟨⟩ _ ⟨⟩ u - hi e ⟨rfl, hl⟩ h' hz
      have hi : i.val < all.val.length := by simpa using hi
      simp only [run_bind, run_places, run_reply, run_attempt, run_setTry] at hz
      obtain ⟨_, _, ⟨h1, h2, e1⟩, w, _, ⟨_, hw, e2⟩, _, _, ⟨_, e3⟩, e4⟩ := hz
      cases e1; cases e2; cases e3; cases e4
      simp only [pairs, List.getElem_map, UScalar.ofNatCore_val_eq, Nat.sub_zero] at h1 h2 hw ⊢
      have h1' : all.val[i.val].1.val < c'.tries.val.length := by simpa [Script.of] using h1
      simp only [sign.Script.filter_loop.body, e, bind_tc_ok]
      step as ⟨a, part, ha⟩
      have ea : all.val[i.val].1 = a := by rw [← ha]
      have ep : all.val[i.val].2 = part := by rw [← ha]
      subst ea ep
      step as ⟨t, ht⟩
      have et : (Script.of c').tries[all.val[i.val].1.val] = Try.of t := by simp [Script.of, ht]
      step with clear_follows I t _ x (by rw [← et]; exact List.getElem?_eq_getElem h2) hw as ⟨cl, hcl⟩
      step as ⟨t1, back, ht1, hback⟩
      try refine ⟨_, rfl, ?_⟩
      refine ⟨?_, by simp [hback, hl]⟩
      simp [Script.of, hback, List.map_set, Try.of, ht1, hcl]
    · rintro it it' c' e hJ
      simp only [sign.Script.filter_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hJ⟩
  step with this as ⟨c', h1, h2⟩
  step as ⟨v, hv⟩
  simp only [alloc.vec.Vec.is_empty, bind_tc_ok, spec_ok]
  subst h1
  refine ⟨?_, rfl⟩
  simp [← hv]

omit X in
theorem kind_reads (part : Usize) (h : part.val < 3) : Array.index_usize sign.PARTS part ⦃ k => k = partKind part.val ⦄ := by
  step as ⟨k, hk⟩
  rw [hk]
  obtain e | e | e : part.val = 0 ∨ part.val = 1 ∨ part.val = 2 := by omega
  all_goals simp [sign.PARTS, e, partKind]
omit X in
theorem put_held_reads (v : Slice U32) (held : Slice Usize) (values : Slice U32) (h : held.val.length ≤ values.val.length)
    (hv : ∀ j ∈ held.val, j.val < v.val.length) : sign.put_held v held values ⦃ r => r.val.length = v.val.length ∧
      nats r.val = ((nats held.val).zip (nats values.val)).foldl (fun v e => v.set e.1 e.2) (nats v.val) ⦄ := by
  unfold sign.put_held sign.put_held_loop
  refine index_loop _ (fun k r => r.val.length = v.val.length ∧
    nats r.val = (((nats held.val).zip (nats values.val)).take k).foldl (fun v e => v.set e.1 e.2) (nats v.val)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    have hi : i.val < held.val.length := by simpa using hi
    have := hv _ (List.getElem_mem hi)
    simp only [sign.put_held_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨j, hj⟩
    step as ⟨s, hs⟩
    try refine ⟨_, rfl, ?_⟩
    refine ⟨by simp [hs, h1], ?_⟩
    rw [List.take_add_one, List.foldl_append, ← h2, List.getElem?_eq_getElem (by simp [nats]; omega)]
    simp [hs, nats, ha, hj, List.map_set]
  · rintro it it' r e ⟨h1, h2⟩
    simp only [sign.put_held_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, ?_⟩
    rw [h2, List.take_of_length_le (by simp [nats])]
omit X in
theorem shifted_follows (h64 : Words64) (I : sign.Shown S) (p : profile.Profile) (f : sign.Facts) (part : Usize) (shift : Slice Public) (x : S)
    (hp : (Profile.of p).Valid) (hpart : part.val < 3) (hf : (Facts.of f).Fits (.of p)) :
    Tells (sign.shifted I p f part shift x) (Script.shifted (shownBy I x) (.of p) (.of f) part.val shift.val) (nats ·.val = ·) := by
  intro b hb
  have hx : (Facts.of f).index[part.val]! < 2 ^ 32 := by
    rw [getElem!_pos _ _ (by rw [hf.1]; exact hpart)]
    exact (hf.2.2.1 _ (List.getElem_mem _)).trans (by norm_num)
  unfold sign.shifted
  step with kind_reads part hpart as ⟨k, hk⟩
  step with _root_.Refine.Yedoma.Proof.shape_spec as ⟨z, hz⟩
  have hz : z.slots.val = (partShape part.val).slots := by rw [partShape, ← hk, ← hz]; rfl
  step as ⟨v, hv⟩
  unfold sign.shifted_loop
  refine list_follows _ _ _ (fun _ r y _ => nats r.val = y ∧ r.val.length = z.slots.val) _ _ _ _ (by simp) (lift_foldlM _ _ _ _ hb)
    (by simp [nats, hv, hz]) ?_ ?_
  · rintro i it it' r _ ⟨⟩ y ⟨⟩ - hi e ⟨rfl, h2⟩ h' hy
    have hi : i.val < shift.val.length := by simpa using hi
    simp only [UScalar.ofNatCore_val_eq, Nat.sub_zero, List.getElem_zipIdx, Nat.zero_add, Option.map_eq_some_iff, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Prod.mk.injEq, and_true, exists_eq_right] at hy
    obtain ⟨l, hl, hy⟩ := hy
    split_ifs at hy with hc
    cases hy
    obtain ⟨s, es, rfl, -⟩ := shown_residues hl
    simp only [sign.shifted_loop.body, e, bind_tc_ok, alloc.vec.Vec.deref_mut, lift]
    step with held_in_spec h64 f p part i hp hpart hx as ⟨held, hh⟩
    step as ⟨u, hu⟩
    rw [hu, es, bind_tc_ok]
    rw [← hh] at hc ⊢
    step with put_held_reads as ⟨o, ho1, ho2⟩
    · simpa [nats] using hc
    · intro j hj
      have : j.val ∈ (Facts.of f).heldIn (.of p) part.val i.val := hh ▸ List.mem_map_of_mem (by simpa using hj)
      have := List.mem_range.1 (List.mem_filter.1 this).1
      simp only [partShape] at hz
      show j.val < r.val.length
      omega
    · exact ⟨_, rfl, by rw [show held.deref.val = held.val by simp] at ho2; exact ho2, ho1.trans h2⟩
  · rintro it it' r e ⟨h1, -⟩
    simp only [sign.shifted_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1⟩

end Refine.Yedoma.Sign
