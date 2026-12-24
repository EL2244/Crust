import Refine.Freshet.Proof.Prepare.Parts
import Refine.Freshet.Proof.Prepare.Lot
import Refine.Freshet.Proof.Prepare.Spares
import Refine.RangeKeys.Proof.Planning
/-! # The seeds of the spares, names and disputes -/
noncomputable section
namespace Refine.Freshet.Prepare.Judges
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare ControlFlow
open Refine.Nilas (Within modQ Words WordsK bodyBytes byteList branch_ok branch_err residual_eq)
open Refine.RangeKeys (fq Red AllRed rowsOf Wide Gives Moves A64 Strings vget sget vpush vfill vrange srange vfrom vto vmut umul uadd
  less more times nats_get rowsOf_get fq_get fq_cut fq_drop bytes_cut take_succ! get_mem set_get! small_cast8 yes no one_yes one_no
  upto_succ upto_get upto_ext owned_get list_ext! range_map_get aext dext cut_length)
open Refine.RangeKeys.Spec (Vals cut seedBytes shuffled robust bodyOf)
variable {O : Oracles} {g : Group} {grp : shape.Group} {sh : Shape}

instance noResult : Inhabited coordinator.Examined := ⟨⟨default, default, false, false, default, default⟩⟩
instance noLots : Inhabited lot.Sorted := ⟨⟨default, default, default⟩⟩
theorem tests_val : shape.SPOT_TESTS.val = 2 := by simp [shape.SPOT_TESTS]
theorem seed_val : shape.SEED.val = 17 := by simp [shape.SEED]
theorem rising_sizes {s : Setting} {S : List ℕ} (h : s.Rising S) : S.Nodup ∧ S.length ≤ s.n := by
  have nd : S.Nodup := h.1.imp ne_of_lt
  exact ⟨nd, by simpa [Setting.parties] using ((List.subperm_of_subset nd fun i hi => mem_parties.2 (h.2 i hi)).length_le)⟩
theorem opened_le (h : sh.Fits g) (hs : g.s.Ok) : 17 * sh.spares ≤ sh.opened ∧ sh.opened ≤ 34 * 2 ^ 15 := by
  have := (h.sizes hs).2.2.2.2.2.2.2.2.2.2.2.1
  unfold Shape.opened
  unfold Shape.spares at this ⊢
  omega
theorem map_get {α β : Type} [Inhabited α] [Inhabited β] (f : α → β) {l : List α} {j : ℕ} (h : j < l.length) :
    (l.map f)[j]! = f l[j]! := by simp [h]
theorem filter_map_range {α β : Type} [Inhabited α] (l : List α) (p : α → Bool) (f : α → β) :
    (l.filter p).map f = ((List.range l.length).filter fun j => p l[j]!).map fun j => f l[j]! := by
  conv_lhs => rw [show l = (List.range l.length).map (l[·]!) from list_ext! (by simp) fun i hi => (range_map_get _ hi).symm]
  rw [List.filter_map, List.map_map]; rfl
theorem ok_named {x : coordinator.Counted} (hx : (countedOf x).Ok g) {v : alloc.vec.Vec U8} (h : (nats v.val).Nodup) :
    (countedOf { x with dealt := { x.dealt with named := v } }).Ok g := by
  obtain ⟨⟨a, b, c, d, e, f, -, k⟩, r⟩ := hx
  exact ⟨⟨a, b, c, d, e, f, h, k⟩, r⟩

theorem noted_spec (v liars : alloc.vec.Vec U8) (h : (nats v.val).Nodup) :
    coordinator.Counted.spares_loop ⟨0#usize, liars.len⟩ v liars ⦃ r =>
      nats r.val = (nats liars.val).foldl note (nats v.val) ∧ (nats r.val).Nodup ⦄ := by
  unfold coordinator.Counted.spares_loop
  refine index_loop _ (fun k (s : alloc.vec.Vec U8) => nats s.val = ((nats liars.val).take k).foldl note (nats v.val) ∧
    (nats s.val).Nodup) _ 0#usize liars.len v (by simp) ⟨rfl, h⟩ ?_ ?_
  · rintro j it it' s hj e ⟨h1, h2⟩
    have hj' : j.val < liars.val.length := by simpa using hj
    unfold coordinator.Counted.spares_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, vget liars rfl hj']
    apply spec_bind (note_spec s _ h2)
    rintro r ⟨r1, r2⟩
    refine (spec_ok _).2 ⟨_, rfl, ?_, r2⟩
    rw [r1, h1, take_succ! _ (by simpa using hj'), List.foldl_concat, nats_get]
  · rintro it it' s e h'
    unfold coordinator.Counted.spares_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h'⟩

theorem ordered_spec [X : Ext] (hX : Runs X O) (x : coordinator.Judging) (es : Slice coordinator.Examined) :
    x.ordered es = ok (decide (Matches x es.val)) := by
  refine Refine.RangeKeys.eq_ok ?_
  unfold coordinator.Judging.ordered coordinator.Judging.ordered_loop
  refine index_loop _ (fun k (b : Bool) => b = true ↔ es.val.length = x.counted.dealers.val.length ∧
    ∀ j < k, es.val[j]!.dealer = x.counted.dealers.val[j]! ∧ es.val[j]!.deal = x.counted.deal) _ _ _ _ (by simp) ?_ ?_ ?_
  · simp only [decide_eq_true_eq, show (0#usize).val = 0 from rfl, Nat.not_lt_zero, false_imp_iff, implies_true, and_true]
    exact ⟨fun c => by scalar_tac, fun c => by scalar_tac⟩
  · intro i it it' b hi e h
    have hi' : i.val < es.val.length := by simpa using hi
    simp only [coordinator.Judging.ordered_loop.body, e, bind_tc_ok, uncurry_apply_pair, Nat.forall_lt_succ_right, ← and_assoc, ← h]
    split
    swap
    · exact (spec_ok _).2 ⟨_, rfl, nofun, fun c => absurd c.1.1 ‹_›⟩
    have l := (h.1 ‹_›).1
    have hd : i.val < x.counted.dealers.val.length := l ▸ hi'
    simp only [sget es rfl hi', vget x.counted.dealers rfl hd, bind_tc_ok, lift, uncurry_apply_pair]
    split
    swap
    · exact (spec_ok _).2 ⟨_, rfl, nofun, fun c => absurd c.1.2 ‹_›⟩
    refine spec_bind (Refine.RangeKeys.equal_spec hX.range _ _) fun r hr => (spec_ok _).2 ⟨_, rfl, hr.trans ?_⟩
    rw [to_slice_val, to_slice_val, and_iff_right ⟨‹_›, ‹_›⟩]
    exact ⟨fun c => Aeneas.Std.Array.ext _ _ (bytes_injective c), fun c => c ▸ rfl⟩
  · intro it it' b e h
    simp only [coordinator.Judging.ordered_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, eq_decide (h.trans ⟨fun c => ⟨List.ext_getElem (by simp [c.1]) fun j h1 h2 => ?_, fun z hz => ?_⟩, fun c => ?_⟩)⟩
    · have h1' : j < es.val.length := by simpa using h1
      simpa [h1', h2] using (c.2 j (by simpa using h1')).1
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
      simpa [hj] using (c.2 j (by simpa using hj)).2
    · refine ⟨by simpa using congrArg List.length c.1, fun j hj => ?_⟩
      have hj' : j < es.val.length := by simpa using hj
      rw [← c.1, getElem!_pos es.val j hj']
      exact ⟨by simp [hj'], c.2 _ (List.getElem_mem hj')⟩
theorem counted_spares_spec [X : Ext] (U : At X O grp g) (x : coordinator.Counted) (rs : Strings) (seed : A64)
    (hx : (countedOf x).Ok g) (began : (checkingOf x.dealt).Began g O) : x.spares grp rs seed ⦃ r =>
      Gives faultOf judgingOf (JudgingGood g) r ((countedOf x).spares O g (owned rs.val) (bytes seed.val)) ⦄ := by
  have ok := U.group.setting.ok
  obtain ⟨-, s2, -⟩ := ok.sizes
  have n2 := ok.2
  have ef := U.group.setting.f
  have w : 2 ^ 62 ≤ Usize.max := U.wide
  have hf : (shapeOf x.dealt.shape).Fits g := hx.1.1
  obtain ⟨-, ld⟩ := rising_sizes (show g.s.Rising (nats x.dealers.val) from hx.2.1)
  rw [nats_length] at ld
  have b0 := Nat.mul_le_mul (opened_le hf ok).2 (ld.trans n2)
  have tv := tests_val
  generalize hS : Counted.spares O g _ _ _ = S
  unfold Counted.spares at hS
  dsimp only at hS
  rw [show (countedOf x).dealers = nats x.dealers.val from rfl, show (countedOf x).dealt.shape = shapeOf x.dealt.shape from rfl,
    nats_length] at hS
  unfold coordinator.Counted.spares
  rw [began_on U hx.1 began, bind_tc_ok, if_pos rfl]
  apply spec_bind (opened_spec U.wide U.group hf)
  intro i hi
  apply spec_bind (umul i _ (by rw [vec_len_val, hi]; omega))
  intro len hl
  rw [vec_len_val, hi] at hl
  apply spec_bind (umul _ _ (by rw [vec_len_val, tv]; omega))
  intro i3 h3
  rw [vec_len_val, tv] at h3
  apply spec_bind (uadd len i3 (by omega))
  intro i4 h4
  apply spec_bind (vectors_spec U.group rs i4 len (by omega) (by omega))
  rintro ⟨pts, rows, sums⟩ ⟨v1, v2, v3, v4, v5, v6, v7⟩
  rw [h4, h3] at v1 v2 v5 v6 v7
  rw [← hl, ← v1, ← v5, ← v6] at hS
  rw [← v1] at v2 v7
  obtain ⟨i5, e5, h5⟩ := times 2#usize 2 len (by omega)
  simp only [uncurry_apply_pair, e5, bind_tc_ok, lift]
  apply spec_bind (label_coins_spec U.runs U.wide _ i5)
  rintro dr ⟨d1, d2, d3⟩
  rw [h5, to_slice_val] at d3
  have lr : rows.val.length = pts.val.length := by simpa [v7.1] using congrArg List.length v5
  apply spec_bind (Refine.RangeKeys.robust_spec _ _ grp.setting.f _ len.val
    (by rw [deref_val]; exact ⟨v2.1, fun p hp => ⟨(v2.2 p hp).1, (v2.2 p hp).2.trans n2⟩⟩) (by rwa [deref_val]) (by rwa [deref_val])
    (by omega) (by rwa [deref_val, deref_val]) ?_ (by rw [deref_val, d2, h5]))
  · rintro o ⟨o1, o2⟩
    rw [deref_val, deref_val, deref_val, d3, ef] at o1
    rw [← o1] at hS
    rcases o with _ | ⟨op, liars⟩
    · simp only [core.option.Option.ok_or, bind_tc_ok, branch_err, residual_eq]
      exact (spec_ok _).2 hS.symm
    obtain ⟨r1, r2, -⟩ := o2 _ rfl
    dsimp only [Option.map] at hS r1 r2
    simp only [core.option.Option.ok_or, bind_tc_ok, branch_ok, uncurry_apply_pair]
    apply spec_bind (noted_spec x.dealt.named liars hx.1.2.2.2.2.2.2.1)
    rintro nm ⟨n1, nd⟩
    apply spec_bind (slots_new_spec U.group)
    intro t ht
    refine (spec_ok _).2 ⟨?_, ⟨ok_named hx nd, ?_, v2, ?_, fun r hr => ?_⟩, r1, v4, ht⟩
    · rw [← hS]
      simp only [judgingOf, countedOf, checkingOf, Counted.noted, n1]
    · simpa [judgingOf, countedOf, checkingOf, r2] using hl
    · simpa [judgingOf, v7.1] using congrArg List.length v6
    · replace hr : r ∈ rowsOf sums.val := hr
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (v6 ▸ hr)
      simp [judgingOf, countedOf, v7.2 u hu]
  · intro r hr
    rw [deref_val] at hr
    have m : fq r.val ∈ rowsOf rows.val := List.mem_map_of_mem hr
    obtain ⟨u, hu, e⟩ := List.mem_map.1 (v5 ▸ m)
    simpa [v7.2 u hu] using (congrArg List.length e).symm

theorem named_spec [X : Ext] (hX : Runs X O) (x : coordinator.Judging) (es : Slice coordinator.Examined)
    (h : (nats x.counted.dealt.named.val).Nodup) (hm : Matches x es.val) :
    x.named es ⦃ r => nats r.val = (judgingOf x).named (es.val.map examinedOf) ∧ (nats r.val).Nodup ⦄ := by
  unfold coordinator.Judging.named coordinator.Judging.named_loop
  rw [vec_clone, bind_tc_ok, ordered_spec hX, bind_tc_ok, if_pos (decide_eq_true hm)]
  refine index_loop _ (fun k (s : alloc.vec.Vec U8) => nats s.val = (judgingOf x).named ((es.val.take k).map examinedOf) ∧
    (nats s.val).Nodup) _ 0#usize es.len _ (by simp) ⟨rfl, h⟩ ?_ ?_
  · rintro j it it' s hj e ⟨h1, h2⟩
    have hj' : j.val < es.val.length := by simpa using hj
    unfold coordinator.Judging.named_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, sget es rfl hj']
    rw [take_succ! _ hj', List.map_append, List.map_singleton, Judging.named, List.filter_append]
    split
    · apply spec_bind (note_spec s _ h2)
      rintro r ⟨r1, r2⟩
      refine (spec_ok _).2 ⟨_, rfl, ?_, r2⟩
      rw [one_yes (by assumption), List.map_append, List.map_singleton, List.foldl_concat, r1, h1]; rfl
    · exact (spec_ok _).2 ⟨_, rfl, by rw [one_no (by assumption), List.append_nil]; exact h1, h2⟩
  · rintro it it' s e h'
    unfold coordinator.Judging.named_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h'⟩

theorem disputes_spec (x : coordinator.Judging) (es : Slice coordinator.Examined) (l : Usize) (h : l.val < 256)
    (low : 1 ≤ l.val) (high : l.val ≤ x.counted.dealt.keys.val.length) :
    x.disputes es l ⦃ r => nats r.val = disputes (es.val.map examinedOf) l.val ⦄ := by
  have big : es.val.length ≤ Usize.max := es.property
  unfold coordinator.Judging.disputes coordinator.Judging.disputes_loop
  rw [if_neg (by scalar_tac), if_neg (by scalar_tac)]
  refine spec_mono (Refine.RangeKeys.filter_loop _ (fun y : U8 => y.val)
    (fun j => (examinedOf es.val[j]!).passes = true ∧ l.val ∈ (examinedOf es.val[j]!).misfits)
    (fun j => (examinedOf es.val[j]!).dealer) es.len ?_ ?_) fun r hr => ?_
  · intro j it it' v hj e hv
    have hj' : j.val < es.val.length := by simpa using hj
    unfold coordinator.Judging.disputes_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, sget es rfl hj', lift]
    split
    · apply spec_bind (place_some _ _)
      rintro o ⟨ho, -⟩
      rw [deref_val, small_cast8 l h] at ho
      split
      · apply spec_bind (vpush v _ (by omega))
        rintro v1 ⟨b1, -⟩
        exact (spec_ok _).2 ⟨_, rfl, Or.inl ⟨decide_eq_true ⟨‹_›, ho.1 ‹_›⟩, _, b1, rfl⟩⟩
      · exact (spec_ok _).2 ⟨_, rfl, Or.inr ⟨decide_eq_false fun c => ‹¬ _› (ho.2 c.2), rfl⟩⟩
    · exact (spec_ok _).2 ⟨_, rfl, Or.inr ⟨decide_eq_false fun c => ‹¬ _› c.1, rfl⟩⟩
  · intro it it' v e
    unfold coordinator.Judging.disputes_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 rfl
  · rw [disputes, List.filter_map, List.map_map, filter_map_range]
    exact hr

end Refine.Freshet.Prepare.Judges
