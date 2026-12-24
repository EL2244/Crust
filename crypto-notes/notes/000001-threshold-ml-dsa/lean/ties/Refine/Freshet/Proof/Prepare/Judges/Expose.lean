import Refine.Freshet.Proof.Prepare.Judges.Examine
import Refine.Freshet.Proof.Prepare.Judges.Settle
import Refine.Freshet.Proof.Prepare.Checks.Relay
/-! # The hearing on dealers that too few senders fit -/
noncomputable section
namespace Refine.Freshet.Prepare.Judges
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare ControlFlow
open Refine.RangeKeys (fq Red AllRed rowsOf Strings vget sget vpush vempty less nats_get rowsOf_get take_succ! get_mem small_cast8 owned_get)
variable {O : Oracles} {g : Group} {grp : shape.Group}

theorem short_spec [X : Ext] (U : At X O grp g) (x : coordinator.Judging) (hx : JudgingGood g x)
    (began : (checkingOf x.counted.dealt).Began g O) (es : Slice coordinator.Examined) (hm : Matches x es.val) :
    x.short grp es ⦃ r => nats r.val = (judgingOf x).short g (es.val.map examinedOf) ⦄ := by
  have big : es.val.length ≤ Usize.max := es.property
  have h := U.group
  have ef := h.setting.f
  unfold coordinator.Judging.short coordinator.Judging.short_loop
  rw [began_on U hx.1.1.1 began, bind_tc_ok, if_pos rfl, ordered_spec U.runs, bind_tc_ok, if_pos (decide_eq_true hm)]
  apply spec_bind (Refine.RangeKeys.filter_loop _ (fun y : U8 => y.val)
    (fun j => (examinedOf es.val[j]!).caught = false ∧ ¬ (judgingOf x).Fixed g (examinedOf es.val[j]!))
    (fun j => (examinedOf es.val[j]!).dealer) es.len ?_ ?_)
  · intro r hr
    have e : nats r.val = ((es.val.map examinedOf).filter fun e => e.caught = false ∧ ¬ (judgingOf x).Fixed g e).map (·.dealer) := by
      rw [nats, hr, Slice.len_val]
      conv_rhs => rw [show es.val.map examinedOf = (List.range es.val.length).map fun j => examinedOf es.val[j]! from
        Refine.RangeKeys.list_ext! (by simp) fun k hk => by
          rw [List.length_map] at hk; rw [map_get _ hk, Refine.RangeKeys.range_map_get _ hk], List.filter_map, List.map_map]
      rfl
    unfold Judging.short
    dsimp only
    rw [← e, nats_length]
    split
    · exact (spec_ok _).2 (if_pos (by scalar_tac)).symm
    · exact (spec_ok _).2 (if_neg (by scalar_tac)).symm
  · intro j it it' v hj e hv
    have hj' : j.val < es.val.length := by simpa using hj
    unfold coordinator.Judging.short_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, sget es rfl hj', fixed_eq h]
    split
    · exact (spec_ok _).2 ⟨_, rfl, Or.inr ⟨decide_eq_false fun c => Bool.false_ne_true (c.1.symm.trans ‹_›), rfl⟩⟩
    split
    · exact (spec_ok _).2 ⟨_, rfl, Or.inr ⟨decide_eq_false fun c => c.2 (of_decide_eq_true ‹_›), rfl⟩⟩
    · apply spec_bind (vpush v _ (by omega))
      rintro v1 ⟨b1, -⟩
      exact (spec_ok _).2 ⟨_, rfl, Or.inl ⟨decide_eq_true ⟨Bool.eq_false_iff.2 ‹_›, fun c => ‹¬ decide _ = true› (decide_eq_true c)⟩,
        _, b1, rfl⟩⟩
  · intro it it' v e
    unfold coordinator.Judging.short_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 rfl

theorem name_all_spec (v : alloc.vec.Vec U8) (S : Slice U8) (h : (nats v.val).Nodup) :
    coordinator.name_all v S ⦃ r => nats r.val = (nats S.val).foldl note (nats v.val) ∧ (nats r.val).Nodup ⦄ := by
  unfold coordinator.name_all coordinator.name_all_loop
  refine index_loop _ (fun k (s : alloc.vec.Vec U8) => nats s.val = ((nats S.val).take k).foldl note (nats v.val) ∧
    (nats s.val).Nodup) _ 0#usize S.len v (by simp) ⟨rfl, h⟩ ?_ ?_
  · rintro j it it' s hj e ⟨h1, h2⟩
    have hj' : j.val < S.val.length := by simpa using hj
    unfold coordinator.name_all_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, sget S rfl hj']
    apply spec_bind (note_spec s _ h2)
    rintro r ⟨r1, r2⟩
    refine (spec_ok _).2 ⟨_, rfl, ?_, r2⟩
    rw [r1, h1, take_succ! _ (by simpa using hj'), List.foldl_concat, nats_get]
  · rintro it it' s e h'
    unfold coordinator.name_all_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h'⟩

theorem standing_spec [X : Ext] (U : At X O grp g) (x : coordinator.Judging) (hx : JudgingGood g x) (j : Usize) (rs : Strings)
    (hj : j.val < x.counted.dealers.val.length) : x.standing grp j rs ⦃ S A F => let y := judgingOf x; let W := owned rs.val
      nats S.val = ((y.came g W).filter fun l => y.Stands O g j.val l W[l - 1]!) ∧ AllRed A.val ∧
        rowsOf A.val = (y.narrowed (nats S.val)).sums ∧ nats F.val = (y.came g W).filter fun l => ¬ y.Stands O g j.val l W[l - 1]! ⦄ := by
  have ok := U.group.setting.ok
  have n2 := ok.2
  have big := usize_big
  have hf : (shapeOf x.counted.dealt.shape).Fits g := hx.1.1.1.1
  have rise : g.s.Rising (nats x.senders.val) := hx.1.2.2.1
  have le := (rising_sizes rise).2
  rw [nats_length] at le
  have ls : x.sums.val.length = x.senders.val.length := by simpa [judgingOf] using hx.1.2.2.2.1
  have pos : 0 < (shapeOf x.counted.dealt.shape).showingLen g := by
    have := hf.sizes ok; have := hf.2.2.2; unfold Shape.showingLen Shape.lots Shape.keyLots; omega
  unfold coordinator.Judging.standing coordinator.Judging.standing_loop
  apply spec_bind (showing_len_spec U.wide U.group hf)
  intro each he
  let y := judgingOf x
  let W := owned rs.val
  let C (k : ℕ) := (y.senders.take k).filter fun l => W[l - 1]!.length = y.counted.dealt.shape.showingLen g
  refine index_loop _ (fun k (s : alloc.vec.Vec U32 × alloc.vec.Vec (alloc.vec.Vec U32) × alloc.vec.Vec U8) =>
    nats s.1.val = ((C k).filter fun l => y.Stands O g j.val l W[l - 1]!) ∧ AllRed s.2.1.val ∧
      rowsOf s.2.1.val = (y.narrowed (nats s.1.val)).sums ∧ nats s.2.2.val = ((C k).filter fun l => ¬ y.Stands O g j.val l W[l - 1]!) ∧
      s.1.val.length ≤ k ∧ s.2.1.val.length ≤ k ∧ s.2.2.val.length ≤ k) _ 0#usize x.senders.len _ (by simp)
    ⟨rfl, nofun, rfl, rfl, le_rfl, le_rfl, le_rfl⟩ ?_ ?_
  · rintro k it it' ⟨S, A, F⟩ hk e ⟨h1, h2, h3, h4, l1, l2, l3⟩
    dsimp only at h1 h2 h3 h4 l1 l2 l3
    rw [vec_len_val] at hk
    have hk' : k.val < y.senders.length := by simpa [y, judgingOf] using hk
    generalize hl : x.senders.val[k.val]! = l
    have el : y.senders[k.val]! = l.val := hl ▸ nats_get _ _
    have ml := rise.2 l.val (el ▸ get_mem hk')
    have cl : (UScalar.cast .Usize l).val = l.val := by scalar_tac
    have step : C (k.val + 1) = C k.val ++ if W[l.val - 1]!.length = y.counted.dealt.shape.showingLen g then [l.val] else [] := by
      simp only [C, take_succ! _ hk', List.filter_append, el, List.filter_singleton]
      by_cases c : W[l.val - 1]!.length = y.counted.dealt.shape.showingLen g <;> simp [c]
    unfold coordinator.Judging.standing_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, vget x.senders rfl hk, hl, lift]
    apply spec_bind (Check.length_spec rs _ (k := l.val - 1) (by omega))
    intro m hm
    split
    swap
    · refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [step, if_neg fun c => ‹¬ m = each› (UScalar.eq_of_val_eq (hm.trans (c.trans he.symm))), List.append_nil]
      exact ⟨h1, h2, h3, h4, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
    have len : W[l.val - 1]!.length = y.counted.dealt.shape.showingLen g := by rw [← hm, ‹m = each›, he]; rfl
    rw [if_pos len] at step
    have inside := Check.inside (l := rs.val) (k := l.val - 1) (by rw [len]; exact pos.ne')
    obtain ⟨p, ep, hp⟩ := less (UScalar.cast .Usize l) (k := l.val - 1) (by omega)
    simp only [ep, bind_tc_ok, sget rs hp inside]
    apply spec_bind (stands_spec U x hx j _ _ hj (cl ▸ mem_parties.2 ml) (by rw [deref_val, ← bytes_length, ← owned_get]; exact len))
    intro b hb
    rw [deref_val, ← owned_get, cl] at hb
    split
    · have st := hb.1 ‹_›
      apply spec_bind (vpush S l (by omega))
      rintro S' ⟨s1, s2⟩
      simp only [vget x.sums rfl (ls ▸ hk), Refine.RangeKeys.clone32, bind_tc_ok]
      apply spec_bind (vpush A _ (by omega))
      rintro A' ⟨a1, a2⟩
      have eS : nats S'.val = nats S.val ++ [l.val] := by rw [s1, nats_append]; rfl
      refine (spec_ok _).2 ⟨_, rfl, ?_, a1 ▸ AllRed.push h2 (hx.2.2.1.get _), ?_, ?_, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩ <;> dsimp only
      · rw [eS, h1, step, List.filter_append, List.filter_singleton, decide_eq_true st]; rfl
      · have at' : y.senders.idxOf l.val = k.val := by
          rw [← el, getElem!_pos y.senders k.val hk']; exact List.Nodup.idxOf_getElem (rise.1.imp Nat.ne_of_lt) ..
        rw [a1, eS, rowsOf, List.map_append, ← rowsOf, h3]
        simp only [Judging.narrowed, List.map_append, List.map_singleton, at']
        rw [← rowsOf_get]; rfl
      · rw [h4, step, List.filter_append, List.filter_singleton, decide_eq_false (not_not.2 st)]; simp
    · have st : ¬ y.Stands O g j.val l.val W[l.val - 1]! := fun c => ‹¬ b = true› (hb.2 c)
      apply spec_bind (vpush F _ (by omega))
      rintro F' ⟨f1, f2⟩
      refine (spec_ok _).2 ⟨_, rfl, ?_, h2, h3, ?_, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩ <;> dsimp only
      · rw [h1, step, List.filter_append, List.filter_singleton, decide_eq_false st]; simp
      · rw [f1, nats_append, h4, step, List.filter_append, List.filter_singleton, decide_eq_true st]
        exact congrArg (_ ++ [·]) ((small_cast8 _ (by omega)).trans cl)
  · rintro it it' ⟨S, A, F⟩ e ⟨h1, h2, h3, h4, -⟩
    unfold coordinator.Judging.standing_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    have all : C x.senders.len.val = y.came g W := by
      simp only [C]; rw [List.take_of_length_le (by simp [y, judgingOf])]; rfl
    exact (spec_ok _).2 ⟨_, rfl, all ▸ h1, h2, h3, all ▸ h4⟩

theorem narrowed_ok {j : Judging} (ok : j.Ok g) {S : List ℕ} (sub : S.Sublist j.senders) : (j.narrowed S).Ok g := by
  refine ⟨ok.1, ok.2.1, ⟨ok.2.2.1.1.sublist sub, fun p hp => ok.2.2.1.2 p (sub.subset hp)⟩, List.length_map _, fun r hr => ?_⟩
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
  exact ok.2.2.2.2 _ (get_mem (ok.2.2.2.1 ▸ List.idxOf_lt_length_of_mem (sub.subset hl)))

theorem expose_spec [X : Ext] (U : At X O grp g) (x : coordinator.Judging) (hx : JudgingGood g x) (j : Usize) (rs : Strings)
    (began : (checkingOf x.counted.dealt).Began g O) (hj : j.val < x.counted.dealers.val.length) :
    x.expose grp j rs ⦃ y => judgingOf y = (judgingOf x).expose O g j.val (owned rs.val) ∧ JudgingGood g y ⦄ := by
  have ef := U.group.setting.f
  have hc : (countedOf x.counted).Ok g := hx.1.1
  unfold coordinator.Judging.expose
  rw [began_on U hc.1 began, bind_tc_ok, if_pos rfl, if_neg (by scalar_tac)]
  apply spec_bind (standing_spec U x hx j rs hj)
  rintro ⟨S, A, F⟩ ⟨h1, h2, h3, h4⟩
  simp only [uncurry_apply_pair]
  apply spec_bind (name_all_spec _ _ hc.1.2.2.2.2.2.2.1)
  rintro v ⟨v1, v2⟩
  rw [deref_val] at v1
  unfold Judging.expose
  dsimp only
  rw [← h1, ← h4, nats_length]
  have keeps {v : alloc.vec.Vec U8} (nd : (nats v.val).Nodup) :
      JudgingGood g { x with counted := { x.counted with dealt := { x.counted.dealt with named := v } } } := ⟨⟨ok_named hc nd, hx.1.2⟩, hx.2⟩
  have same {N : List ℕ} {v : alloc.vec.Vec U8} (e : nats v.val = N.foldl note (nats x.counted.dealt.named.val)) :
      judgingOf { x with counted := { x.counted with dealt := { x.counted.dealt with named := v } } } =
        { judgingOf x with counted := (judgingOf x).counted.noted N } := by
    simp only [judgingOf, countedOf, checkingOf, Counted.noted, e]
  split
  swap
  · exact (spec_ok _).2 ⟨same (by rw [if_neg fun c => ‹¬ _› (by scalar_tac), List.append_nil, v1]), keeps v2⟩
  have many : g.s.f < S.val.length := by scalar_tac
  let z : coordinator.Judging := { x with counted := { x.counted with dealt := { x.counted.dealt with named := v } }, senders := S, sums := A }
  have near := narrowed_ok hx.1 (S := nats S.val) (h1 ▸ List.filter_sublist.trans List.filter_sublist)
  have good : JudgingGood g z := ⟨⟨ok_named hc v2, hx.1.2.1, near.2.2.1, by show Sized (rowsOf A.val) _ _; rw [h3]; exact near.2.2.2⟩, hx.2.1, h2, hx.2.2.2⟩
  simp only [core.mem.replace]
  apply spec_bind (examine_spec U z good j began hj)
  rintro e ⟨e1, -⟩
  have ez : (judgingOf z).examine O g j.val = ((judgingOf x).narrowed (nats S.val)).examine O g j.val := by
    rw [show judgingOf z = { (judgingOf x).narrowed (nats S.val) with counted := countedOf z.counted } by
      simp only [z, judgingOf, Judging.narrowed, h3]]
    rfl
  rw [ez] at e1
  have mis : (((judgingOf x).narrowed (nats S.val)).examine O g j.val).misfits = nats e.misfits.val := by rw [← e1]; rfl
  have dl : e.dealer.val = (judgingOf x).counted.dealers[j.val]! := congrArg Examined.dealer e1
  simp only [vempty, bind_tc_ok, decide_eq_true_eq, mis]
  split
  · exact (spec_ok _).2 ⟨same (by rw [if_neg fun c => c.2 (by rw [‹e.misfits.val = []›]; rfl), List.append_nil, v1]), keeps v2⟩
  · apply spec_bind (note_spec v _ v2)
    rintro v' ⟨n1, n2⟩
    refine (spec_ok _).2 ⟨same ?_, keeps n2⟩
    rw [if_pos ⟨many, fun c => ‹¬ _› (List.map_eq_nil_iff.1 c)⟩, List.foldl_concat, n1, v1, dl]

end Refine.Freshet.Prepare.Judges
