import Refine.Freshet.Proof.Prepare.Judges.Names
/-! # Showings -/
noncomputable section
namespace Refine.Freshet.Prepare.Judges
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare ControlFlow
open Refine.Nilas (Within modQ Words WordsK bodyBytes byteList branch_ok branch_err residual_eq)
open Refine.RangeKeys (fq Red AllRed rowsOf Wide Gives Moves A64 Strings vget sget vpush vfill vrange srange vfrom vto vmut umul uadd
  less more times nats_get rowsOf_get fq_get fq_cut fq_drop bytes_cut take_succ! get_mem set_get! small_cast8 yes no one_yes one_no
  upto_succ upto_get upto_ext owned_get list_ext! range_map_get aext dext cut_length)
open Refine.RangeKeys.Spec (Vals cut seedBytes shuffled robust bodyOf)
variable {O : Oracles} {g : Group} {grp : shape.Group} {sh : Shape}

theorem lots_of {x : coordinator.Counted} (hx : (countedOf x).Ok g) {i : ℕ} (hi : i ∈ nats x.dealers.val) :
    1 ≤ i ∧ i ≤ g.s.n ∧ i - 1 < x.sorted.val.length ∧ (countedOf x).sorted[i - 1]! = sortedOf x.sorted.val[i - 1]! ∧
      (sortedOf x.sorted.val[i - 1]!).Ok g (shapeOf x.dealt.shape) := by
  obtain ⟨h1, h2⟩ := hx.2.1.2 i hi
  have l : x.sorted.val.length = g.s.n := by simpa [countedOf] using hx.2.2.2.2.1
  have e : (countedOf x).sorted[i - 1]! = sortedOf x.sorted.val[i - 1]! := map_get _ (by omega)
  exact ⟨h1, h2, by omega, e, e ▸ hx.2.2.2.2.2 i hi⟩
theorem spare_lt {t : Sorted} (h : t.Ok g sh) : ∀ a ∈ t.spare, a < sh.lots g := fun a ha => by
  rw [← List.take_append_drop (sh.keys * sh.spareKeys) t.spare, List.mem_append] at ha
  rcases ha with c | c
  · have := h.2.2.2.2.1 a c
    unfold Shape.lots; omega
  · exact (h.2.2.2.2.2 a (List.mem_append_left _ c)).2
theorem wide8 (i : U8) : (UScalar.cast .Usize i).val = i.val := by scalar_tac
theorem smut {T : Type} [Inhabited T] (v : Slice T) (i : Usize) (h : i.val < v.val.length) :
    v.index_mut_usize i ⦃ x back => x = v.val[i.val]! ∧ ∀ y, (back y).val = v.val.set i.val y ⦄ := by
  step as ⟨x, back, hx, hb⟩
  exact ⟨by rw [hx, getElem!_pos v.val i.val h], fun y => by rw [hb]; simp⟩

theorem first_spec (v : alloc.vec.Vec U32) (l : Usize) (h : l.val < 256) :
    coordinator.Judging.stands_loop v l 0#usize ⦃ k => k.val = (nats v.val).idxOf l.val ⦄ := by
  have big : v.val.length ≤ Usize.max := v.property
  have top : (nats v.val).idxOf l.val ≤ v.val.length := nats_length v.val ▸ List.idxOf_le_length
  unfold coordinator.Judging.stands_loop
  refine loop.spec_decr_nat (fun k => v.val.length - k.val) (fun k => k.val ≤ (nats v.val).idxOf l.val) _ _ _ ?_ (by simp)
  intro k hk
  unfold coordinator.Judging.stands_loop.body
  dsimp only
  split
  swap
  · exact (spec_ok _).2 (by scalar_tac)
  have hk' : k.val < v.val.length := by scalar_tac
  have kn : k.val < (nats v.val).length := by rwa [nats_length]
  have c32 := Refine.RangeKeys.small_cast32 l h
  have ek : (nats v.val)[k.val] = (v.val[k.val]!).val := by rw [← nats_get, getElem!_pos (nats v.val) k.val kn]
  simp only [vget v rfl hk', bind_tc_ok, lift]
  split
  · obtain ⟨k1, e1, h1⟩ := more k (by omega)
    have ne : (v.val[k.val]!).val ≠ l.val := by scalar_tac
    have : k.val ≠ (nats v.val).idxOf l.val := fun c => ne (by rw [← ek]; simp only [c]; exact List.getElem_idxOf _)
    simp only [e1, bind_tc_ok]
    exact (spec_ok _).2 ⟨by omega, by omega⟩
  · have eq : (v.val[k.val]!).val = l.val := by scalar_tac
    refine (spec_ok _).2 (le_antisymm hk (not_lt.1 fun c => ?_))
    have := List.not_of_lt_findIdx (p := (· == l.val)) c
    rw [ek, eq, beq_self_eq_true] at this
    cases this

theorem stands_spec [X : Ext] (U : At X O grp g) (x : coordinator.Judging) (hx : JudgingGood g x) (j l : Usize) (showing : Slice U8)
    (hj : j.val < x.counted.dealers.val.length) (hl : l.val ∈ g.s.parties)
    (hs : showing.val.length = (shapeOf x.counted.dealt.shape).showingLen g) :
    x.stands grp j l showing ⦃ b => b = true ↔ (judgingOf x).Stands O g j.val l.val (bytes showing.val) ⦄ := by
  have ok := U.group.setting.ok
  have n2 := ok.2
  have big := usize_big
  obtain ⟨l1, l2⟩ := mem_parties.1 hl
  obtain ⟨⟨hc, -, -, ls, lr⟩, -, rs, -⟩ := hx
  replace hc : (countedOf x.counted).Ok g := hc
  have hf : (shapeOf x.counted.dealt.shape).Fits g := hc.1.1
  have ld := (rising_sizes (show g.s.Rising (nats x.counted.dealers.val) from hc.2.1)).2
  rw [nats_length] at ld
  have ei : (nats x.counted.dealers.val)[j.val]! = _ := nats_get _ _
  generalize hi : x.counted.dealers.val[j.val]! = i at ei
  have mi : i.val ∈ nats x.counted.dealers.val := ei ▸ get_mem (by rwa [nats_length])
  obtain ⟨i1, i2, i3, i4, i5⟩ := lots_of hc mi
  have lf : x.counted.dealt.fronts.val.length = g.s.n := by simpa [countedOf, checkingOf] using hc.1.2.2.2.2.1
  have ef : (countedOf x.counted).dealt.fronts[i.val - 1]! = _ := owned_get _ _
  have lf' := (hc.1.2.2.2.2.2.2.2 _ (hc.2.2.2.1 _ mi)).1
  rw [ef, bytes_length, Shape.frontLen, Group.headerLen, Group.scoresAt] at lf'
  have ra : g.rootsAt = 128 + 64 * g.s.n := rfl
  obtain ⟨u, eu, hu⟩ := less l (k := l.val - 1) (by omega)
  obtain ⟨a, ea, ha⟩ := times shape.LEAF_LEN 48 u (by omega) (by simp [shape.LEAF_LEN])
  obtain ⟨p, ep, hp⟩ := less (UScalar.cast .Usize i) (k := i.val - 1) (by rw [wide8]; omega)
  have lv : shape.LEAF_LEN.val = 48 := by simp [shape.LEAF_LEN]
  unfold coordinator.Judging.stands Judging.Stands
  dsimp only
  rw [show (judgingOf x).counted = countedOf x.counted from rfl, show (countedOf x.counted).dealers[j.val]! = i.val from ei, i4, ef]
  simp only [vget x.counted.dealers rfl hj, hi, bind_tc_ok, eu, ea, lift, ep, vget x.counted.dealt.fronts hp (by omega),
    vget x.counted.sorted hp i3]
  apply spec_bind (roots_at_spec U.group)
  intro r hr
  apply spec_bind (uadd r a (by omega))
  intro t ht
  apply spec_bind (uadd t _ (by omega))
  intro t' ht'
  apply spec_bind (vrange _ t t' 48 (by omega) (by omega))
  rintro rt ⟨hrt, -⟩
  apply spec_bind (label_pair_spec _ _ _)
  intro pr hpr
  rw [small_cast8 l (by omega)] at hpr
  apply spec_bind (shown_spec U hf _ rt _ showing (by rw [Short, Refine.RangeKeys.alen]; decide)
    (by rw [deref_val, ← nats_length]; exact i5.2.1) (by rw [deref_val]; exact spare_lt i5) hs)
  rintro o ⟨o1, o2⟩
  rw [to_slice_val, hpr, hrt, bytes_cut, deref_val, ht, hr, ha, hu] at o1
  rw [show shown O g (countedOf x.counted).dealt.shape (pair (countedOf x.counted).dealt.sid _ _) _ (sortedOf _).spare _ = _
    from o1.symm]
  apply spec_bind (first_spec x.senders l (by omega))
  intro k hk
  rw [show (judgingOf x).senders = nats x.senders.val from rfl, ← hk]
  rcases o with _ | v
  · exact (spec_ok _).2 (by simp)
  obtain ⟨v1, v2⟩ := o2 v rfl
  have mem : l.val ∈ nats x.senders.val ↔ k.val < x.senders.val.length := by
    rw [hk, ← nats_length, List.idxOf_lt_length_iff]
  dsimp only
  split
  swap
  · exact (spec_ok _).2 ⟨nofun, fun c => absurd (mem.1 c.1) (by scalar_tac)⟩
  have hk' : k.val < x.senders.val.length := by scalar_tac
  have ls' : x.sums.val.length = x.senders.val.length := by simpa [judgingOf] using ls
  have lk : (x.sums.val[k.val]!).val.length = 2 * x.counted.dealers.val.length := by
    simpa [judgingOf, countedOf] using lr _ (List.mem_map_of_mem (get_mem (ls' ▸ hk')))
  apply spec_bind (spot_weights_spec U hf _ i)
  rintro ws ⟨w1, w2⟩
  apply spec_bind (sums_spec U.wide U.group hf _ _ _ (by rwa [deref_val]) (by rwa [deref_val]) (by exact Refine.RangeKeys.Red.nil)
    (by rwa [deref_val]) (by rw [deref_val]; exact w2) (by simp))
  rintro sm ⟨s1, s2, s3⟩
  obtain ⟨b, eb, hb⟩ := times shape.SPOT_TESTS 2 j (by omega) tests_val
  obtain ⟨j1, ej, hj1⟩ := more j (by omega)
  obtain ⟨c, ec, hc'⟩ := times shape.SPOT_TESTS 2 j1 (by omega) tests_val
  simp only [vget x.sums rfl (ls' ▸ hk'), bind_tc_ok, eb, ej, ec]
  apply spec_bind (vrange _ b c 2 (by omega) (by omega))
  rintro y ⟨y1, y2⟩
  have s2' : sm.val.length = 2 := s2
  refine spec_mono (same_spec _ y (by rwa [deref_val]) (y1 ▸ (rs.get _).cut _ _) (by rw [deref_val]; omega)) fun z hz => ?_
  rw [hz, deref_val, s3, List.take_of_length_le (by simp [y2, s2']), y1, fq_cut, hb, deref_val, ← rowsOf_get]
  simp only [mem.2 hk', true_and, Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left']
  rfl

/-- One turn of the hearing on a showing. -/
def turn (O : Oracles) (g : Group) (x : Judging) (l : ℕ) (asked : List ℕ) (showing : Bytes) (r : Bool × List ℕ × List Examined) (j : ℕ) :
    Bool × List ℕ × List Examined :=
  let each := x.counted.dealt.shape.showingLen g
  let e := r.2.2[j]!
  if r.1 = true ∧ e.dealer ∈ asked ∧ l ∈ e.misfits then
    if x.Stands O g j l (cut showing (each * (asked.length - 1 - asked.reverse.idxOf e.dealer)) each) then
      (true, r.2.1 ++ x.blamed g e, r.2.2.set j { e with passes := false }) else (false, r.2.1 ++ [l], r.2.2)
  else r
theorem settle_eq (x : Judging) (es : List Examined) (l : ℕ) (asked : List ℕ) (showing : Bytes) : x.settle O g es l asked showing =
    if l ∉ g.s.parties ∨ showing.length ≠ x.counted.dealt.shape.showingLen g * asked.length then (x, es) else
    ({ x with counted := x.counted.noted ((List.range es.length).foldl (turn O g x l asked showing) (true, [], es)).2.1 },
      ((List.range es.length).foldl (turn O g x l asked showing) (true, [], es)).2.2) := rfl
theorem showing_lt (h : sh.Fits g) (hs : g.s.Ok) : sh.showingLen g < 2 ^ 27 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, a, b, -⟩ := h.sizes hs
  have c : 32 + g.s.shareLen ≤ 2240 := by have := hs.sizes.2.2.2.2.2.2.2.2.2.2.2.1; unfold Setting.shareLen; omega
  have := Nat.mul_le_mul c b.le
  unfold Shape.showingLen; omega

theorem fixed_eq (h : GroupIs grp g) (x : coordinator.Judging) (e : coordinator.Examined) :
    x.fixed grp e = ok (decide ((judgingOf x).Fixed g (examinedOf e))) := by
  obtain ⟨d, ed, hd⟩ := times 2#usize 2 grp.setting.f (by have := h.setting.f; have := h.setting.ok.sizes; have := usize_big; omega)
  unfold coordinator.Judging.fixed
  simp only [lift, ed, bind_tc_ok]
  refine congrArg ok (decide_eq_decide.2 ?_)
  rw [Judging.Fixed, ge_iff_le, UScalar.le_equiv, hd, h.setting.f, sat_sub]
  simp [judgingOf, examinedOf]

theorem settle_spec [X : Ext] (U : At X O grp g) (x : coordinator.Judging) (hx : JudgingGood g x) (es : Slice coordinator.Examined)
    (l : Usize) (asked showing : Slice U8) (began : (checkingOf x.counted.dealt).Began g O) (hm : Matches x es.val)
    (ha : asked.val.length < 2 ^ 32) : x.settle grp es l asked showing ⦃ y fs => (judgingOf y, fs.val.map examinedOf) =
      (judgingOf x).settle O g (es.val.map examinedOf) l.val (nats asked.val) (bytes showing.val) ∧
      JudgingGood g y ∧ Matches y fs.val ⦄ := by
  have ok := U.group.setting.ok
  have n2 := ok.2
  have en := U.group.setting.n
  have w : 2 ^ 62 ≤ Usize.max := U.wide
  have hc : (countedOf x.counted).Ok g := hx.1.1
  have hf : (shapeOf x.counted.dealt.shape).Fits g := hc.1.1
  have b0 := Nat.mul_le_mul (showing_lt hf ok).le ha.le
  generalize hS : Judging.settle O g _ _ _ _ _ = S
  rw [settle_eq, bytes_length, nats_length, List.length_map] at hS
  unfold coordinator.Judging.settle coordinator.Judging.settle_loop
  rw [began_on U hc.1 began, bind_tc_ok, if_pos rfl, ordered_spec U.runs, bind_tc_ok, if_pos (decide_eq_true hm)]
  apply spec_bind (showing_len_spec U.wide U.group hf)
  intro each he
  rw [show (judgingOf x).counted.dealt.shape.showingLen g = each.val from he.symm] at hS
  rw [← he] at b0
  split
  · exact (spec_ok _).2 ⟨(yes hS (by rw [mem_parties]; scalar_tac)).symm, hx, hm⟩
  split
  · exact (spec_ok _).2 ⟨(yes hS (by rw [mem_parties]; scalar_tac)).symm, hx, hm⟩
  have hl : 1 ≤ l.val ∧ l.val ≤ g.s.n := by scalar_tac
  have c8 := small_cast8 l (by omega)
  apply spec_bind (umul each _ (by simp only [Slice.len_val, Slice.length]; omega))
  intro all hall
  split
  · exact (spec_ok _).2 ⟨(yes hS (by rw [mem_parties]; scalar_tac)).symm, hx, hm⟩
  have ls : showing.val.length = each.val * asked.val.length := by scalar_tac
  replace hS := no hS (by rw [mem_parties]; omega)
  let I (k : ℕ) (hon : Bool) (v : alloc.vec.Vec U8) (ex : Slice coordinator.Examined) : Prop :=
    ∃ N, (List.range k).foldl (turn O g (judgingOf x) l.val (nats asked.val) (bytes showing.val)) (true, [], es.val.map examinedOf) =
      (hon, N, ex.val.map examinedOf) ∧ nats v.val = N.foldl note (nats x.counted.dealt.named.val) ∧ (nats v.val).Nodup ∧ Matches x ex.val
  have le : es.val.length = x.counted.dealers.val.length := by simpa using congrArg List.length hm.1
  apply spec_bind (index_loop _ (fun k (s : alloc.vec.Vec U8 × Slice coordinator.Examined × Bool) => I k s.2.2 s.1 s.2.1)
    (fun s => ∃ hon, I es.val.length hon s.1 s.2) 0#usize es.len (x.counted.dealt.named, es, true) (by simp)
    (by exact ⟨[], rfl, rfl, hc.1.2.2.2.2.2.2.1, hm⟩) ?_ ?_)
  · rintro ⟨v, ex⟩ ⟨hon, N, h1, h2, h3, h4⟩
    refine (spec_ok _).2 ⟨?_, ⟨⟨ok_named hc h3, hx.1.2⟩, hx.2⟩, h4⟩
    rw [← hS]
    simp only [h1]
    simp only [judgingOf, countedOf, checkingOf, Counted.noted, h2]
  · rintro j it it' ⟨v, ex, hon⟩ hj e ⟨N, h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    have lx : ex.val.length = x.counted.dealers.val.length := by simpa using congrArg List.length h4.1
    have hj' : j.val < ex.val.length := by scalar_tac
    unfold coordinator.Judging.settle_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, sget ex rfl hj', lift, I, List.range_succ, List.foldl_concat, h1]
    generalize hT : turn O g _ _ _ _ _ _ = T
    unfold turn at hT
    dsimp only at hT
    rw [map_get _ hj', show (judgingOf x).counted.dealt.shape.showingLen g = each.val from he.symm, nats_length] at hT
    apply spec_bind (place_some asked _)
    rintro o ⟨o1, o2⟩
    rcases o with _ | p
    · exact (spec_ok _).2 ⟨_, rfl, N, (no hT fun c => by simpa using o1.2 c.2.1).symm, h2, h3, h4⟩
    obtain ⟨p1, p2⟩ := o2 p rfl
    rcases hon with _ | _
    · exact (spec_ok _).2 ⟨_, rfl, N, (no hT (by simp)).symm, h2, h3, h4⟩
    simp only [if_true]
    apply spec_bind (place_some _ _)
    rintro o' ⟨q1, -⟩
    rw [deref_val, c8] at q1
    split
    swap
    · exact (spec_ok _).2 ⟨_, rfl, N, (no hT fun c => ‹¬ _› (q1.2 c.2.2)).symm, h2, h3, h4⟩
    replace hT := (yes hT ⟨rfl, o1.1 rfl, q1.1 ‹_›⟩).symm
    have b1 := Nat.mul_le_mul_left each.val (show p.val + 1 ≤ _ from p1)
    obtain ⟨p', ep, hp⟩ := more p (by omega)
    simp only [ep, bind_tc_ok]
    rw [Nat.mul_succ] at b1
    apply spec_bind (umul each p (by omega))
    intro a ha'
    apply spec_bind (umul each p' (by rw [hp, Nat.mul_succ]; omega))
    intro b hb
    rw [hp, Nat.mul_succ] at hb
    apply spec_bind (srange showing a b each.val (by omega) (by omega))
    rintro t ⟨t1, t2⟩
    apply spec_bind (stands_spec U { x with counted := { x.counted with dealt := { x.counted.dealt with named := v } } }
      ⟨⟨ok_named hc h3, hx.1.2⟩, hx.2⟩ j l t (lx ▸ hj') (mem_parties.2 hl) (t2.trans he))
    intro z hz
    rw [t1, bytes_cut, ha', p2] at hz
    rw [fixed_eq U.group, bind_tc_ok]
    have fix : decide ((judgingOf { x with counted := { x.counted with dealt := { x.counted.dealt with named := v } } }).Fixed g
        (examinedOf ex.val[j.val]!)) = true ↔ (judgingOf x).Fixed g (examinedOf ex.val[j.val]!) := decide_eq_true_iff
    apply spec_bind (smut ex j hj')
    rintro ⟨e2, back⟩ ⟨rfl, hb'⟩
    unfold coordinator.convict
    rcases z with _ | _
    · simp only [Bool.false_eq_true, if_false, bind_tc_ok, uncurry_apply_pair, ite_self]
      apply spec_bind (note_spec v _ h3)
      rintro v' ⟨n1, n3⟩
      have eb : (back ex.val[j.val]!).val = ex.val := by rw [hb', getElem!_pos ex.val j.val hj', List.set_getElem_self]
      refine (spec_ok _).2 ⟨_, rfl, N ++ [l.val], ?_, by rw [List.foldl_concat, ← h2, n1, c8], n3, by rw [eb]; exact h4⟩
      rw [eb]
      exact (no hT fun c => nomatch hz.2 c).symm
    · simp only [if_true, bind_tc_ok, uncurry_apply_pair]
      replace hT := (yes hT (hz.1 rfl)).symm
      have same : Matches x (back { ex.val[j.val]! with passes := false }).val := by
        rw [Matches, hb', List.map_set, ← h4.1, getElem!_pos ex.val j.val hj']
        refine ⟨(List.map_set (a := ex.val[j.val])).symm.trans (by rw [List.set_getElem_self]), fun z hz => ?_⟩
        exact (List.mem_or_eq_of_mem_set hz).elim (h4.2 z) fun c => (congrArg (·.deal) c).trans (h4.2 ex.val[j.val] (List.getElem_mem hj'))
      unfold Judging.blamed at hT
      split
      · rw [if_pos (fix.1 ‹_›)] at hT
        apply spec_bind (note_spec v _ h3)
        rintro v' ⟨n1, n3⟩
        refine (spec_ok _).2 ⟨_, rfl, N ++ [_], ?_, by rw [List.foldl_concat, ← h2, n1], n3, same⟩
        rw [hb', List.map_set]
        exact hT.symm
      · rw [if_neg (mt fix.2 ‹_›), List.append_nil] at hT
        refine (spec_ok _).2 ⟨_, rfl, N, ?_, h2, h3, same⟩
        rw [hb', List.map_set]
        exact hT.symm
  · rintro it it' ⟨v, ex, hon⟩ e h
    unfold coordinator.Judging.settle_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hon, h⟩

end Refine.Freshet.Prepare.Judges
