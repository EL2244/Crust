import Refine.NunatakCores.Proof.Profile.Rows
import Refine.NunatakCores.Proof.Values.Places
/-! # The chain, groups, runs and words -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.profile (Profile Form Roles)
open Refine.SeedEngine.Proof
variable {p : Profile}

abbrev Cell := Array (Usize × I32) 4#usize
/-- The terms of a row of a table whose factor is not zero. -/
def liveTerms (row : Cell) : List (ℕ × ℤ) := (row.val.map fun t => (t.1.val, t.2.val)).filter (·.2 ≠ 0)

@[step] theorem terms_spec (row : Cell) : profile.terms row ⦃ r => terms r = liveTerms row ⦄ := by
  have big := @usize_big
  have len : row.val.length = 4 := by simp
  unfold profile.terms profile.terms_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec (Usize × I32)) => v.val.length ≤ k ∧
    terms v = ((row.val.take k).map fun t => (t.1.val, t.2.val)).filter (·.2 ≠ 0)) _ _ _ _ (by simp) (by simp [terms]) ?_ ?_
  · rintro i it it' v hi e ⟨h1, h2⟩
    have hi' : i.val < row.val.length := by simpa using hi
    simp only [profile.terms_loop.body, e, bind_tc_ok]
    step as ⟨a, b, hab⟩
    have eb : b = (row.val[i.val]).2 := by simpa using congrArg Prod.snd hab
    split
    · step as ⟨x, hx⟩
      step as ⟨w, hw⟩
      refine ⟨_, rfl, by simp [hw]; omega, ?_⟩
      have : (row.val[i.val]).2.val ≠ 0 := by rw [← eb]; scalar_tac
      rw [List.take_succ_eq_append_getElem hi', List.map_append, List.filter_append, ← h2]
      simp [terms, hw, hx, this]
    · have : (row.val[i.val]).2.val = 0 := by rw [← eb]; scalar_tac
      refine ⟨_, rfl, by omega, ?_⟩
      rw [List.take_succ_eq_append_getElem hi', List.map_append, List.filter_append, ← h2]
      simp [this]
  · rintro it it' v e ⟨-, h2⟩
    simp only [profile.terms_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    rw [h2, liveTerms, List.take_of_length_le (by simp)]

theorem rows_vec {N : Usize} (a : Array Cell N) : (do
    let s ← lift (Array.to_slice a)
    alloc.slice.Slice.to_vec (core.clone.CloneArray 4#usize (BuiltinClone (Usize × I32))) s) ⦃ v => v.val = a.val ⦄ := by
  simp only [lift, bind_tc_ok]
  step as ⟨v, hv⟩
  · intro x _
    obtain ⟨y, e, hy⟩ := spec_imp_exists (core.array.CloneArray.clone_spec (BuiltinClone (Usize × I32)) x (fun _ _ => rfl))
    rw [← hy] at e; exact e
  rw [show v.val = v.slice.val from rfl, ← hv]
  simp

theorem table_spec (h : Cores p) : Profile.table p ⦃ all k D => k.val = lines p ∧ all.val.length ≤ 16 ∧
    if lines p = 1 then all.val = [] ∧ chain p = ⟨p.f.val + 1, [], [(List.range (p.f.val + 1)).map (↑)]⟩
    else D.val = (chain p).D ∧ all.val.map liveTerms = ((chain p).inner ++ (chain p).lines).map (·.map term) ⦄ := by
  have one : ∀ {N : Usize} (a : Array Cell N) (k D : Usize) {post : alloc.vec.Vec Cell × Usize × Usize → Prop},
      (∀ v : alloc.vec.Vec Cell, v.val = a.val → post (v, k, D)) → (do
        let s ← lift (Array.to_slice a)
        let v ← alloc.slice.Slice.to_vec (core.clone.CloneArray 4#usize (BuiltinClone (Usize × I32))) s
        ok (v, k, D)) ⦃ post ⦄ := fun a k D post hp => by
    have := rows_vec a
    simp only [lift, bind_tc_ok] at this ⊢
    exact spec_bind this fun v hv => by simpa using hp v hv
  rcases h with h | h
  · have d := h.digits.1
    have m := (by decide : ∀ x ∈ allRows, (x.2.1, x.2.2.1) ∈ [(1, 1), (1, 2), (1, 3), (1, 4), (1, 6), (1, 8), (3, 2), (4, 3), (5, 4), (9, 8)]) _ h.mem
    unfold Profile.table lines
    rw [h.chain_eq]
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m
    by_cases ap : 0 < p.approvers.val
    all_goals
      rcases m with ⟨s, f⟩ | ⟨s, f⟩ | ⟨s, f⟩ | ⟨s, f⟩ | ⟨s, f⟩ | ⟨s, f⟩ | ⟨s, f⟩ | ⟨s, f⟩ | ⟨s, f⟩ | ⟨s, f⟩
    all_goals
      simp only [UScalar.le_equiv, UScalar.eq_equiv, gt_iff_lt, UScalar.lt_equiv, UScalar.ofNatCore_val_eq, s, f, ap,
        if_neg (show ¬ p.nonce_digits.val = 0 by omega)]
      norm_num [chainOf]
    all_goals
      refine one _ _ _ fun v hv => ?_
      simp [hv, liveTerms, term, profile.FOUR, profile.SIX, profile.EIGHT, profile.SPARE_TWO, profile.SPARE_THREE, profile.SPARE_FOUR,
        profile.SPARE_EIGHT, profile.NONE]
  · have m := h.numbers.1
    obtain ⟨d, -, ap⟩ := h.bare
    unfold Profile.table lines
    rw [h.chain_eq]
    simp only [wideRows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m
    rcases m with ⟨s, f⟩ | ⟨s, f⟩ | ⟨s, f⟩ | ⟨s, f⟩ | ⟨s, f⟩ | ⟨s, f⟩ | ⟨s, f⟩ | ⟨s, f⟩
    all_goals
      simp only [UScalar.le_equiv, UScalar.eq_equiv, gt_iff_lt, UScalar.lt_equiv, UScalar.ofNatCore_val_eq, s, f, ap, d]
      norm_num [chainOf, wideChain]
    all_goals
      refine one _ _ _ fun v hv => ?_
      simp [hv, liveTerms, term, profile.FOUR, profile.WIDE_EIGHT, profile.SPARE_THREE, profile.NONE]

theorem chain_loop (all : alloc.vec.Vec Cell) (k : Usize) (hk : k.val ≤ 5) (ha : all.val.length ≤ 16) :
    Profile.chain_loop0 ⟨0#usize, all.len⟩ all k (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) ⦃ v w =>
      v.val.map terms = (all.val.map liveTerms).take (all.val.length - k.val) ∧
      w.val.map terms = (all.val.map liveTerms).drop (all.val.length - k.val) ⦄ := by
  have big := @usize_big
  unfold Profile.chain_loop0
  refine index_loop _ (fun i (x : alloc.vec.Vec (alloc.vec.Vec (Usize × I32)) × alloc.vec.Vec (alloc.vec.Vec (Usize × I32))) =>
    x.1.val.length ≤ i ∧ x.2.val.length ≤ i ∧ x.1.val.map terms = ((all.val.map liveTerms).take i).take (all.val.length - k.val) ∧
    x.2.val.map terms = ((all.val.map liveTerms).take i).drop (all.val.length - k.val)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨v, w⟩ hi e ⟨h1, h2, h3, h4⟩
    have hi' : i.val < all.val.length := by simpa using hi
    have hl : ((all.val.map liveTerms).take i.val).length = i.val := by simp; omega
    dsimp only at h1 h2 h3 h4
    simp only [Profile.chain_loop0.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    split
    · have c : i.val < all.val.length - k.val := by scalar_tac
      step as ⟨a, ha⟩
      step as ⟨t, ht⟩
      step as ⟨v', hv⟩
      refine ⟨_, rfl, by simp [hv]; omega, by dsimp only; omega, ?_, ?_⟩
      · rw [List.take_succ_eq_append_getElem (by simpa), List.take_of_length_le (by simp; omega)]
        rw [List.take_of_length_le (by omega)] at h3
        simp [hv, h3, ht, ha]
      · rw [List.drop_of_length_le (by simp; omega)]
        rw [List.drop_of_length_le (by omega)] at h4
        exact h4
    · have c : all.val.length - k.val ≤ i.val := by scalar_tac
      step as ⟨a, ha⟩
      step as ⟨t, ht⟩
      step as ⟨w', hw⟩
      refine ⟨_, rfl, by dsimp only; omega, by simp [hw]; omega, ?_, ?_⟩
      · rw [List.take_succ_eq_append_getElem (by simpa), List.take_append_of_le_length (by omega)]
        exact h3
      · rw [List.take_succ_eq_append_getElem (by simpa), List.drop_append_of_le_length (by omega)]
        simp only [hw, List.map_append, h4]
        simp [ht, ha]
  · rintro it it' ⟨v, w⟩ e ⟨-, -, h3, h4⟩
    simp only [Profile.chain_loop0.body, e, bind_tc_ok]
    rw [List.take_of_length_le (l := all.val.map liveTerms) (by simp)] at h3 h4
    exact ⟨_, rfl, h3, h4⟩

theorem line_loop (n : Usize) (hn : n.val ≤ 9) : Profile.chain_loop1 ⟨0#usize, n⟩ (alloc.vec.Vec.new _)
    ⦃ v => terms v = ((List.range n.val).map ((↑) : ℕ → ℤ)).map term ⦄ := by
  have big := @usize_big
  unfold Profile.chain_loop1
  refine index_loop _ (fun i (v : alloc.vec.Vec (Usize × I32)) => v.val.length = i ∧
    terms v = ((List.range i).map ((↑) : ℕ → ℤ)).map term) _ _ _ _ (by simp) (by simp [terms]) ?_ ?_
  · rintro i it it' v hi e ⟨h1, h2⟩
    simp only [Profile.chain_loop1.body, e, bind_tc_ok]
    step as ⟨w, hw⟩
    refine ⟨_, rfl, by simp [hw, h1], ?_⟩
    rw [List.range_succ, List.map_append, List.map_append, ← h2]
    simp [terms, hw, term]
  · rintro it it' v e ⟨-, h2⟩
    simp only [Profile.chain_loop1.body, e, bind_tc_ok]
    exact ⟨_, rfl, h2⟩

theorem chain_spec' (h : Cores p) : Profile.chain p ⦃ c => IsChain c (chain p) ⦄ := by
  have big := @usize_big
  have hf := h.f_le
  have hl := h.lines_le
  unfold Profile.chain
  refine spec_bind (table_spec h) ?_
  rintro ⟨all, k, D⟩ ⟨hk, ha, hc⟩
  show (do let (v, v1) ← Profile.chain_loop0 ⟨0#usize, all.len⟩ all k (alloc.vec.Vec.new _) (alloc.vec.Vec.new _); _) ⦃ _ ⦄
  refine spec_bind (chain_loop all k (by omega) ha) ?_
  rintro ⟨v, w⟩ ⟨hv, hw⟩
  show (if k = 1#usize then _ else _) ⦃ _ ⦄
  split
  · have one : lines p = 1 := by scalar_tac
    rw [if_pos one] at hc
    obtain ⟨e, ec⟩ := hc
    simp only [e, List.map_nil, List.take_nil, List.drop_nil, List.map_eq_nil_iff] at hv hw
    step as ⟨i, hi⟩
    refine spec_bind (line_loop i (by omega)) fun line hline => ?_
    step as ⟨j, hj⟩
    step as ⟨w', hw'⟩
    rw [ec]
    exact ⟨hj, by simp [hv], by simp [hw', hw, hline, hi]⟩
  · have one : lines p ≠ 1 := by scalar_tac
    rw [if_neg one] at hc
    obtain ⟨e, ec⟩ := hc
    have len : all.val.length - k.val = ((chain p).inner.map (·.map term)).length := by
      have := congrArg List.length ec
      simp only [List.length_map, List.length_append] at this ⊢
      unfold lines at hk
      omega
    rw [ec, len, List.map_append] at hv hw
    exact ⟨e, by simpa using hv, by simpa using hw⟩
@[step] theorem chain_spec (h : Row p) : Profile.chain p ⦃ c => IsChain c (chain p) ⦄ :=
  chain_spec' (.inl h)
theorem _root_.Refine.NunatakCores.IsChain.lines_length {c : profile.Chain} (hc : IsChain c (chain p)) : c.lines.val.length = lines p := by
  simpa [lines] using congrArg List.length hc.2.2
theorem groups_spec' (_ : Words64) (n : Usize) (h : Cores p) : Profile.groups p n ⦃ r => r.val = groups p n.val ⦄ := by
  have hl := h.lines_le
  unfold Profile.groups
  step with chain_spec' as ⟨c, hc⟩
  have := hc.lines_length
  step as ⟨r, hr⟩
  simp [hr, groups, this]
@[step] theorem groups_spec (W : Words64) (n : Usize) (h : Row p) : Profile.groups p n ⦃ r => r.val = groups p n.val ⦄ :=
  groups_spec' W n (.inl h)
theorem runs_spec' (W : Words64) (n s : Usize) (h : Cores p) (hn : Sized p n.val) (hs : s.val < p.slots.val) :
    Profile.runs p n s ⦃ r => pairs r = runs p n.val s.val ⦄ := by
  have M := Copy.usize_max W
  have hl := h.lines_le
  have hk := h.slots_le
  have hf := h.f_le
  have n2 : n.val ≤ 1536 := by
    have := hn.mem h
    simp at this
    omega
  have g2 : groups p n.val ≤ 2000 := (Nat.div_le_self ..).trans (by omega)
  have e2 : each p n.val ≤ 3000 := (Nat.div_le_self ..).trans (by omega)
  unfold Profile.runs
  step with groups_spec' as ⟨g, hg⟩
  step as ⟨e', he⟩
  replace he : e'.val = each p n.val := by rw [he, hg, each]
  step with chain_spec' as ⟨c, hc⟩
  have len := hc.lines_length
  unfold Profile.runs_loop
  refine index_loop _ (fun i (v : alloc.vec.Vec (Usize × Usize)) => v.val.length = i ∧ pairs v = (runs p n.val s.val).take i)
    _ _ _ _ (by simp) (by simp [pairs]) ?_ ?_
  · rintro r it it' v hr e ⟨h1, h2⟩
    have hr' : r.val < lines p := by simpa [len] using hr
    have b1 : r.val * g.val ≤ 5 * 2000 := Nat.mul_le_mul (by omega) (by omega)
    have b2 : (s.val + 1) * each p n.val ≤ 10 * 3000 := Nat.mul_le_mul (by omega) (by omega)
    have b3 : s.val * each p n.val ≤ 10 * 3000 := Nat.mul_le_mul (by omega) (by omega)
    have fl := h.first_le hn hs hr'
    simp only [Profile.runs_loop.body, e, bind_tc_ok]
    step as ⟨i0, hi0⟩
    step as ⟨i1, hi1⟩
    rw [he] at hi1
    step as ⟨a, ha⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    have b4 : i3.val * e'.val ≤ 10 * 3000 := by rw [he, hi3]; exact b2
    step as ⟨i4, hi4⟩
    rw [he, hi3] at hi4
    step as ⟨i5, hi5⟩
    replace hi5 : i5.val = min ((s.val + 1) * each p n.val) (groups p n.val) := by rw [← hi4, ← hg, hi5]; simp
    step as ⟨b, hb⟩
    step as ⟨i6, hi6⟩
    replace hi6 : i6.val = min b.val n.val := by rw [hi6]; simp
    rw [hb, hi2, hi5, hg] at hi6
    rw [hi0, hi1, hg] at ha
    step as ⟨i7, hi7⟩
    step as ⟨w, hw⟩
    refine ⟨_, rfl, by simp [hw, h1], ?_⟩
    rw [List.take_succ_eq_append_getElem (by simpa [runs]), ← h2]
    simp [pairs, hw, runs, ha, hi7, hi6]
  · rintro it it' v e ⟨-, h2⟩
    simp only [Profile.runs_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    rw [h2, List.take_of_length_le (by simp [runs, len])]
@[step] theorem runs_spec (W : Words64) (n s : Usize) (h : Row p) (hn : Sized p n.val) (hs : s.val < p.slots.val) :
    Profile.runs p n s ⦃ r => pairs r = runs p n.val s.val ⦄ :=
  runs_spec' W n s (.inl h) hn hs
@[step] theorem count_spec (W : Words64) (runs : alloc.vec.Vec (Usize × Usize)) (h : (spread (pairs runs)).length < 2 ^ 32) :
    values.count runs ⦃ r => r.val = (spread (pairs runs)).length ⦄ := count_places W runs h
theorem words_spec' (W : Words64) (h : Cores p) : Profile.words p ⦃ r => nats r.val = (List.range (p.slots.val + 1)).map (words p) ⦄ := by
  have M := Copy.usize_max W
  have hb := h.block_eq
  have hk := h.slots_le
  have hf := h.f_le
  have hw := h.words_le.2
  unfold Profile.words Profile.words_loop
  simp only [lift, bind_tc_ok]
  refine index_loop _ (fun i (v : alloc.vec.Vec Usize) => nats v.val = (List.range (i + 1)).map (words p)) _ _ _ _ (by simp)
    (by simp [alloc.slice.Slice.into_vec, nats, words_zero]) ?_ ?_
  · intro s it it' v hs e hv
    have len : v.val.length = s.val + 1 := by simpa using congrArg List.length hv
    have cell : (v.val[s.val]'(by omega)).val = words p s.val := by
      have := congrArg (·[s.val]?) hv
      simpa [nats, len] using this
    have mono := words_mono p (show s.val ≤ p.slots.val by omega)
    simp only [Profile.words_loop.body, e, bind_tc_ok]
    refine spec_bind (block_spec' h) fun b eb => ?_
    refine spec_bind (runs_spec' W b s h (.inr eb) hs) fun r er => ?_
    have es : spread (pairs r) = inSlot p (block p) s.val := by rw [er, eb, h.spread_runs (.inr rfl) hs]
    have le := inSlot_length p (block p) s.val
    refine spec_bind (count_places W r (by rw [es]; omega)) fun c ec => ?_
    rw [es] at ec
    have b1 : p.stages.val * c.val ≤ 6 * 1536 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨a, ha⟩
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    have : z.val ≤ 40000 := by rw [hz]; omega
    step as ⟨u, hu⟩
    step as ⟨w, ew⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.range_succ, List.map_append, ← hv, ew, nats_append]
    simp only [nats, List.map_cons, List.map_nil, words_succ]
    rw [hu, hx, cell, hz, hy, ha, ec]
    rfl
  · intro it it' v e hv
    simp only [Profile.words_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, hv⟩
@[step] theorem words_spec (W : Words64) (h : Row p) : Profile.words p ⦃ r => nats r.val = (List.range (p.slots.val + 1)).map (words p) ⦄ :=
  words_spec' W (.inl h)

end Refine.NunatakCores.Proof
