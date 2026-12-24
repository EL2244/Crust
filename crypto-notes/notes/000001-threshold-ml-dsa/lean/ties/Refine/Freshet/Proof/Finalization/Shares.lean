import Refine.Freshet.Proof.Finalization.Sift
/-! # Taking votes, ranking voters and taking pads off -/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical ControlFlow
open Refine.Nilas (label first field Within modQ IsMat Words WordsK)
open Refine.RangeKeys (fq Red rowsOf arrays Wide Gives A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack lagrange points numbers shuffled blend inner subVals)
open Refine.QuorumLock (Elem elem elemBytes Reduced AllReduced)
variable {O : Oracles} {s : Setting} {x : setting.Setting}
open Refine.RangeKeys (upto_succ mem_upto get_set! nats_get rowsOf_row vidx sidx vget sget vmut vmut' vpush sfrom times less more vfill
  push_loop yes no list_ext! get_values_spec sub_values_spec)
open Refine.Nilas (branch_ok branch_err residual_eq)
theorem rows_set (l : List (alloc.vec.Vec U32)) (i : ℕ) (v : alloc.vec.Vec U32) :
    rowsOf (l.set i v) = (rowsOf l).set i (fq v.val) := List.map_set
variable [Lock]

theorem shares_new_spec [X : Ext] (U : Under X O x s) (tab : A64) (M : Slice U8) (h : Short M.val) :
    finalization.Shares.new x tab M ⦃ y => sharesOf y = .new O s (bytes tab.val) (bytes M.val) ∧ SharesGood O s y ⦄ := by
  have hn := U.setting.n
  have big := usize_big
  have := U.setting.ok.2
  unfold finalization.Shares.new finalization.Shares.new_loop
  apply spec_bind (label_digest_spec U.runs U.wide tab M h)
  intro dig hd
  apply spec_bind (push_loop _ (fun _ (v : alloc.vec.Vec U32) => v.val = []) x.n _ rfl ?_ ?_)
  rotate_left
  · intro i it it' v hi e hl
    unfold finalization.Shares.new_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    apply spec_bind (vpush v _ (by omega))
    rintro v' ⟨hv, -⟩
    exact (spec_ok _).2 ⟨_, _, rfl, hv, rfl⟩
  · intro it it' v e
    unfold finalization.Shares.new_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 rfl
  rintro v ⟨l, hv⟩
  apply spec_bind (tally_new_spec (O := O) U.setting 1#u8 dig)
  rintro t ⟨t1, t2, t3⟩
  apply spec_bind (vfill _ false x.n rfl)
  intro c hc
  have ev : rowsOf v.val = .replicate s.n [] := list_ext! (by simp [rowsOf, l, hn]) fun i hi => by
    have hi' : i < x.n.val := by simpa [rowsOf, l] using hi
    rw [rowsOf_row, hv i hi', getElem!_pos _ _ (by simp; omega)]; simp
  have no (i : ℕ) : ¬ (tallyOf t).Has i := by
    rw [t1]; unfold Tally.Has Tally.ballot Tally.new
    by_cases c : i - 1 < s.n <;> simp [c]
    exact fun _ => rfl
  refine (spec_ok _).2 ⟨?_, by rw [t3]; rfl, t2, l.trans hn, fun i w hw => ⟨?_, fun c => absurd c (no _)⟩, by simp [hc, hn],
    fun i hi c => ?_, by simp, by simp⟩
  · simp only [sharesOf, Shares.new, t1, hd, ev, hc, hn]; rfl
  · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hw
    rw [← getElem!_pos v.val i hi, hv i (l ▸ hi)]; exact Red.nil
  · rw [hc, getElem!_pos _ _ (by simp; omega)] at c; simp at c

/-- A new ballot changes the place of its voter alone. -/
theorem add_facts {y z : Tally} {i : ℕ} {vote : Bytes} (h : y.add s i vote = .ok z) (hl : y.ballots.length = s.n) :
    1 ≤ i ∧ i ≤ s.n ∧ ¬ y.Has i ∧ (∀ j ≠ i, z.ballot j = y.ballot j) ∧ z.opened = y.opened ∧ z.dig = y.dig ∧ z.lock = y.lock := by
  unfold Tally.add at h
  split_ifs at h with c1 c2
  cases e : readBallot s y.lock vote with
  | error k => rw [e] at h; cases h
  | ok b =>
    rw [e] at h
    cases h
    refine ⟨by omega, by omega, c2, fun j hj => ?_, rfl, rfl, rfl⟩
    unfold Tally.ballot
    split
    · rfl
    · exact (get_set! _ _ _ _ (by omega)).trans (if_neg (by omega))

theorem shares_add_spec (h : SettingIs x s) {y : finalization.Shares} (hy : SharesGood O s y) (i : Usize) (vote : Slice U8) :
    y.add x i vote ⦃ r z => Changes sharesOf (SharesGood O s) y r z ((sharesOf y).add s i.val (bytes vote.val)) ⦄ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, g3, -⟩ := h.ok.sizes
  have hg := h.groups
  have big := usize_big
  generalize hS : Shares.add s _ _ _ = S
  unfold Shares.add at hS
  rw [bytes_length] at hS
  unfold finalization.Shares.add
  apply spec_bind (second_len_spec h)
  intro n hn
  split
  · exact (spec_ok _).2 ⟨by rw [yes hS (by scalar_tac)]; rfl, rfl⟩
  have ln : vote.val.length = s.secondLen := by scalar_tac
  replace hS := no hS (by omega)
  have ln' : vote.val.length = 40 + s.rowLen + 10 * s.n + s.shareLen := ln
  apply spec_bind (share_len_spec h)
  intro m hm
  step as ⟨a, ha⟩
  have ha' : a.val = vote.val.length - s.shareLen := by scalar_tac
  apply spec_bind (sfrom vote a (by omega))
  rintro b ⟨hb, -⟩
  obtain ⟨w, ew, hw⟩ := times 256#usize 256 x.groups (by omega)
  have hw' : w.val = s.width := by rw [hw, hg]; rfl
  rw [ew, bind_tc_ok]
  apply spec_bind (get_values_spec b w (by omega))
  rw [hb, bytes_drop, ha', hw']
  rintro (v | k) hv
  swap
  · rw [show unpack _ _ = _ from hv] at hS
    exact (spec_ok _).2 ⟨by rw [← hS]; rfl, rfl⟩
  obtain ⟨v1, v2, v3⟩ := hv
  rw [v1] at hS
  dsimp only at hS ⊢
  apply spec_bind (tally_add_spec h hy.tally i vote (by rw [hy.lock, if_neg (by decide)]; omega))
  rintro ⟨_ | k, t⟩ ht
  swap
  · obtain ⟨t1, rfl⟩ : (Prod.mk () <$> (tallyOf y.tally).add s i.val (bytes vote.val)) = .error k ∧ t = y.tally := ht
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_eq]
    refine (spec_ok _).2 ⟨?_, rfl⟩
    rw [← hS]
    dsimp only [sharesOf]
    cases e : (tallyOf y.tally).add s i.val (bytes vote.val) <;> rw [e] at t1 <;> cases t1
    rfl
  obtain ⟨t1, t2, t3⟩ : (Prod.mk () <$> (tallyOf y.tally).add s i.val (bytes vote.val)) = .ok ((), tallyOf t) ∧
    TallyGood O s t ∧ t.lock = y.tally.lock := ht
  have e : (tallyOf y.tally).add s i.val (bytes vote.val) = .ok (tallyOf t) := by
    cases e : (tallyOf y.tally).add s i.val (bytes vote.val) <;> rw [e] at t1 <;> cases t1
    rfl
  obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := add_facts e (by simp [tallyOf, hy.tally.length])
  obtain ⟨j, ej, hj⟩ := less i (k := i.val - 1) (by omega)
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, ej]
  have lv := hy.values
  apply spec_bind (vmut' y.values j (by omega))
  rintro ⟨u, back⟩ ⟨-, hb'⟩
  refine (spec_ok _).2 ⟨?_, t3 ▸ hy.lock, t2, by simp [hb', lv], fun k w hw => ?_, hy.clear, fun k hk c => ?_, hy.failed, hy.count⟩
  · rw [← hS]
    dsimp only [sharesOf]
    rw [e, hb', hj, rows_set]; rfl
  · rw [hb', hj, List.getElem?_set] at hw
    split at hw
    · rw [if_pos (by omega)] at hw
      cases hw
      exact ⟨v2, fun _ => v3⟩
    · refine ⟨(hy.shares k w hw).1, fun c => (hy.shares k w hw).2 ?_⟩
      unfold Tally.Has at c ⊢
      rwa [i4 _ (by omega)] at c
  · have f := hy.fits k hk c
    have : k + 1 ≠ i.val := fun c' => i3 (c' ▸ f.has)
    unfold Tally.Fits Tally.Passes at f ⊢
    dsimp only
    rwa [i4 _ this, i5, i6, i7]

theorem uncover_spec [X : Ext] (U : Under X O x s) {y : finalization.Shares} (hy : SharesGood O s y) (keys : Slice Elem)
    (P : Slice U32) (hk : keys.val = y.tally.opened.val) (hP : ∀ i ∈ nats P.val, (tallyOf y.tally).Fits O i) :
    y.uncover x keys P ⦃ z => sharesOf z = (nats P.val).foldl (Shares.uncover O s) (sharesOf y) ∧ SharesGood O s z ∧
      z.tally = y.tally ∧ z.met = y.met ∧ z.decodings = y.decodings ∧ nats P.val ⊆ (sharesOf z).inClear s ⦄ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, g3, -⟩ := U.setting.ok.sizes
  have hg := U.setting.groups
  have n128 := U.setting.ok.2
  have big := usize_big
  have red : ∀ a ∈ keys.val, Reduced a := by
    rw [hk]
    rcases hy.tally.opened with c | c
    · simp [c]
    · exact c.1.2
  unfold finalization.Shares.uncover finalization.Shares.uncover_loop
  let I (k : ℕ) (z : finalization.Shares) : Prop :=
    sharesOf z = ((nats P.val).take k).foldl (Shares.uncover O s) (sharesOf y) ∧ SharesGood O s z ∧ z.tally = y.tally ∧
      z.met = y.met ∧ z.decodings = y.decodings ∧ ∀ i ∈ (nats P.val).take k, z.clear.val[i - 1]! = true
  refine spec_mono (index_loop _ I (I P.val.length) 0#usize P.len y (by simp) ⟨rfl, hy, rfl, rfl, rfl, by simp⟩ ?_ ?_) ?_
  · rintro k it it' z hk' e ⟨z1, z2, z3, z4, z5, z6⟩
    have lk : k.val < P.val.length := by simpa using hk'
    have f := hP _ (word_mem lk)
    obtain ⟨p1, p2⟩ := mem_upto.1 (hy.tally.party f.has)
    obtain ⟨j, ej, hj⟩ := word_place _ p1
    obtain ⟨w, ew, hw⟩ := times 256#usize 256 x.groups (by omega)
    have hw' : w.val = s.width := by rw [hw, hg]; rfl
    have lc := z2.clear
    have lv := z2.values
    unfold finalization.Shares.uncover_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, sget P rfl lk, lift, ej, vget z.clear hj (by omega), ew]
    simp only [I, take_word lk, List.foldl_append, List.foldl_cons, List.foldl_nil, ← z1]
    generalize P.val[k.val]! = a at *
    have ca : (UScalar.cast .Usize a).val = a.val := by scalar_tac
    split
    · rename_i c
      refine (spec_ok _).2 ⟨_, rfl, (if_pos c).symm, z2, z3, z4, z5, fun i hi => ?_⟩
      rcases List.mem_append.1 hi with c' | c'
      · exact z6 i c'
      · rwa [List.mem_singleton.1 c']
    rename_i c
    apply spec_bind (value_at_spec keys _ red (by rw [ca]; exact lt_of_le_of_lt (p2.trans n128) (by decide)))
    rintro u ⟨u1, u2⟩
    apply spec_bind (label_pad_spec U.runs z.dig _ u w u1)
    rintro pd ⟨d1, d2, d3⟩
    rw [u2, ca, hw', hk, show (UScalar.cast .U8 (UScalar.cast .Usize a)).val = a.val by scalar_tac] at d3
    apply spec_bind (vmut z.values j (by omega))
    rintro ⟨v, back⟩ ⟨hv, hb⟩
    rw [hj] at hv hb
    obtain ⟨v1, v2⟩ := z2.share (i := a.val) (z3 ▸ f.has)
    rw [← hv] at v1 v2
    simp only [alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    apply spec_bind (sub_values_spec v.slice pd.deref v1 (by rwa [deref_val]) (by rw [deref_val, d2, hw']; exact v2.le))
    rintro r ⟨r1, r2, r3⟩
    apply spec_bind (vmut z.clear j (by omega))
    rintro ⟨b, back'⟩ ⟨-, hb'⟩
    rw [hj] at hb'
    have cl (i : ℕ) : (back' true).val[i]! = if i = a.val - 1 then true else z.clear.val[i]! := by
      rw [hb', get_set! _ _ _ _ (by omega)]
    refine (spec_ok _).2 ⟨_, rfl, ?_, ⟨z2.lock, z2.tally, by simp [hb, lv], fun i w hw => ?_, by simp [hb', lc], fun i hi h => ?_,
      z2.failed, z2.count⟩, z3, z4, z5, fun i hi => ?_⟩
    · unfold Shares.uncover
      rw [if_neg (show ¬ (sharesOf z).clear[a.val - 1]! = true from c)]
      simp only [sharesOf, hb, hb', rows_set, rowsOf_row, ← hv, vec_mk_val, r3, deref_val, d3, z3]
      rfl
    · rw [hb, List.getElem?_set] at hw
      split at hw
      · rw [if_pos (by omega)] at hw
        cases hw
        exact ⟨r1, fun _ => r2.trans v2⟩
      · exact z2.shares i w hw
    · rw [cl] at h
      split at h
      · rwa [show i + 1 = a.val by omega, z3]
      · exact z2.fits i hi h
    · rw [cl]
      split
      · rfl
      · rcases List.mem_append.1 hi with c' | c'
        · exact z6 i c'
        · exact absurd (congrArg (· - 1) (List.mem_singleton.1 c')) ‹_›
  · intro it it' z e h
    unfold finalization.Shares.uncover_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  · rintro z ⟨z1, z2, z3, z4, z5, z6⟩
    rw [List.take_of_length_le (by simp)] at z1 z6
    exact ⟨z1, z2, z3, z4, z5, fun i hi => mem_inClear.2 ⟨hy.tally.party (hP i hi).has, z6 i hi⟩⟩

omit [Lock] in
theorem firstOf_snoc (p : ℕ → Prop) (n : ℕ) (l : List ℕ) (a : ℕ) : firstOf p n (l ++ [a]) =
    if (firstOf p n l).length < n ∧ p a ∧ a ∉ firstOf p n l then firstOf p n l ++ [a] else firstOf p n l := by
  simp only [firstOf, List.foldl_append, List.foldl_cons, List.foldl_nil]
  congr
omit [Lock] in
theorem firstOf_meets (p : ℕ → Prop) (n : ℕ) (l : List ℕ) :
    (firstOf p n l).Nodup ∧ (∀ i ∈ firstOf p n l, p i) ∧ (firstOf p n l).length ≤ n := by
  induction l using List.reverseRecOn with
  | nil => simp [firstOf]
  | append_singleton l a ih =>
    rw [firstOf_snoc]
    split
    · rename_i c
      refine ⟨List.nodup_append.2 ⟨ih.1, by simp, fun i hi j hj e => c.2.2 ?_⟩, fun i hi => ?_, by simp; omega⟩
      · rwa [← List.mem_singleton.1 hj, ← e]
      · rcases List.mem_append.1 hi with h | h
        · exact ih.2.1 i h
        · rw [List.mem_singleton.1 h]; exact c.2.1
    · exact ih
/-- The ranked voters are those whose check fits, each once. -/
theorem ranked_perm (y : Shares) (hl : y.tally.ballots.length = s.n) (order : List ℕ) :
    (y.ranked O s order).Perm (s.parties.filter (y.tally.Fits O)) := by
  obtain ⟨h1, h2, -⟩ := firstOf_meets (y.tally.Fits O) s.n order
  unfold Shares.ranked
  refine (List.perm_ext_iff_of_nodup (List.nodup_append.2 ⟨h1, nodup_parties.filter _, fun i hi j hj e => ?_⟩)
    (nodup_parties.filter _)).2 fun i => ?_
  · exact (of_decide_eq_true (List.mem_filter.1 hj).2).2 (e ▸ hi)
  · simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
    refine ⟨?_, fun h => (Classical.em _).imp id fun c => ⟨h.1, h.2, c⟩⟩
    rintro (h | h)
    · exact ⟨(h2 i h).has.party hl, h2 i h⟩
    · exact ⟨h.1, h.2.1⟩

theorem ranked_spec [X : Ext] (U : Under X O x s) {y : finalization.Shares} (hy : SharesGood O s y) (order : Slice Usize) :
    y.ranked order ⦃ r z => nats r.val = (sharesOf y).ranked O s (nats order.val) ∧ sharesOf z = sharesOf y ∧
      SharesGood O s z ∧ z.tally.opened = y.tally.opened ⦄ := by
  have n128 := U.setting.ok.2
  have big := usize_big
  have lc := hy.clear
  unfold finalization.Shares.ranked finalization.Shares.ranked_loop0 finalization.Shares.ranked_loop1
    finalization.Shares.ranked_loop2
  let Y := tallyOf y.tally
  let I (k : ℕ) (u : lock.Tally × alloc.vec.Vec Bool) : Prop := tallyOf u.1 = Y ∧ TallyGood O s u.1 ∧ u.1.lock = y.tally.lock ∧
    u.1.opened = y.tally.opened ∧ u.2.val.length = k ∧ ∀ i < k, u.2.val[i]! = true ↔ Y.Fits O (i + 1)
  apply spec_bind (index_loop _ I (I s.n) 0#usize y.clear.len (y.tally, _) (by simp) ⟨rfl, hy.tally, rfl, rfl, rfl, by simp⟩ ?_ ?_)
  rotate_left
  · rintro k it it' ⟨t, l⟩ hk e ⟨t1, t2, t3, t4, t5, t6⟩
    have lk : k.val < s.n := by simpa [lc] using hk
    obtain ⟨j, ej, hj⟩ := more k (by omega)
    dsimp only at t1 t2 t3 t4 t5 t6
    unfold finalization.Shares.ranked_loop0.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, ej]
    apply spec_bind (tally_fits_spec U t2 j (mem_upto.2 (by omega)))
    rintro ⟨b, t'⟩ ⟨b1, b2, b3, b4, b5⟩
    simp only [uncurry_apply_pair]
    apply spec_bind (vpush l b (by omega))
    rintro l' ⟨l1, l2⟩
    refine (spec_ok _).2 ⟨_, rfl, b2.trans t1, b3, b4.trans t3, b5.trans t4, by dsimp only; omega, fun i hi => ?_⟩
    dsimp only
    rw [l1]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
    · rw [← t6 i c, getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos l.val i (by omega)]
    · rw [Refine.RangeKeys.get_last _ _ t5.symm, b1, t1, hj]
  · rintro it it' ⟨t, l⟩ e h
    unfold finalization.Shares.ranked_loop0.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [lc] using h⟩
  rintro ⟨t, l⟩ ⟨t1, t2, t3, t4, t5, t6⟩
  dsimp only at t1 t2 t3 t4 t5 t6
  simp only [uncurry_apply_pair]
  let J (k : ℕ) (u : alloc.vec.Vec Bool × alloc.vec.Vec U32) : Prop :=
    nats u.2.val = firstOf (Y.Fits O) s.n ((nats order.val).take k) ∧ u.1.val.length = s.n ∧
      ∀ i < s.n, u.1.val[i]! = true ↔ Y.Fits O (i + 1) ∧ i + 1 ∉ nats u.2.val
  apply spec_bind (index_loop _ J (J order.val.length) 0#usize order.len (l, _) (by simp) ⟨rfl, t5, by simpa [nats] using t6⟩ ?_ ?_)
  rotate_left
  · rintro k it it' ⟨l, o⟩ hk e ⟨o1, o2, o3⟩
    have lk : k.val < order.val.length := by simpa using hk
    dsimp only at o1 o2 o3
    obtain ⟨f1, f2, f3⟩ := firstOf_meets (Y.Fits O) s.n ((nats order.val).take k.val)
    rw [← o1] at f1 f2 f3
    unfold finalization.Shares.ranked_loop1.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, sget order rfl lk, J, take_word lk, firstOf_snoc, ← o1]
    generalize order.val[k.val]! = a
    have skip (c : ¬ (Y.Fits O a.val ∧ a.val ∉ nats o.val)) : nats o.val =
        if (nats o.val).length < s.n ∧ Y.Fits O a.val ∧ a.val ∉ nats o.val then nats o.val ++ [a.val] else nats o.val :=
      (if_neg fun c' => c c'.2).symm
    have party (c : Y.Fits O a.val) := mem_upto.1 (hy.tally.party c.has)
    split
    swap
    · exact (spec_ok _).2 ⟨_, rfl, skip fun c => by have := party c.1; scalar_tac, o2, o3⟩
    split
    swap
    · exact (spec_ok _).2 ⟨_, rfl, skip fun c => by have := party c.1; scalar_tac, o2, o3⟩
    have a1 : 1 ≤ a.val := by scalar_tac
    have a2 : a.val ≤ s.n := by scalar_tac
    obtain ⟨j, ej, hj⟩ := less a (k := a.val - 1) (by omega)
    have o4 := o3 (a.val - 1) (by omega)
    rw [show a.val - 1 + 1 = a.val by omega] at o4
    simp only [ej, bind_tc_ok, vget l hj (by omega)]
    split
    swap
    · exact (spec_ok _).2 ⟨_, rfl, skip fun c => ‹¬ _› (o4.2 c), o2, o3⟩
    have c := o4.1 ‹_›
    have lt : (nats o.val).length < s.n := by
      have := ((List.nodup_cons.2 ⟨c.2, f1⟩).subperm (l₂ := s.parties) fun i hi => by
        rcases List.mem_cons.1 hi with rfl | h
        exacts [mem_upto.2 ⟨a1, a2⟩, hy.tally.party (f2 i h).has]).length_le
      rwa [parties_length] at this
    apply spec_bind (vmut l j (by omega))
    rintro ⟨b, back⟩ ⟨-, hb⟩
    simp only [uncurry_apply_pair, lift, bind_tc_ok]
    apply spec_bind (vpush o _ (by rw [nats_length] at lt; omega))
    rintro o' ⟨p1, -⟩
    have eo : nats o'.val = nats o.val ++ [a.val] := by
      rw [p1, nats_append, ← show (UScalar.cast .U32 a).val = a.val by scalar_tac]; rfl
    refine (spec_ok _).2 ⟨_, rfl, by rw [if_pos ⟨lt, c⟩]; exact eo, by simp [hb, o2], fun i hi => ?_⟩
    dsimp only
    rw [hb, hj, get_set! _ _ _ _ (by omega), eo, List.mem_append, List.mem_singleton]
    split
    · simp [show i + 1 = a.val by omega]
    · rw [o3 i hi]; simp [show i + 1 ≠ a.val by omega]
  · rintro it it' ⟨l, o⟩ e h
    unfold finalization.Shares.ranked_loop1.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  rintro ⟨l', o⟩ ⟨o1, o2, o3⟩
  dsimp only at o1 o2 o3
  rw [List.take_of_length_le (by simp)] at o1
  have lo : o.val.length ≤ s.n := by rw [← nats_length, o1]; exact (firstOf_meets ..).2.2
  simp only [uncurry_apply_pair]
  apply spec_bind (sift_loop _ (fun i => Y.Fits O i ∧ i ∉ nats o.val) l'.len o ?_ ?_)
  · intro r hr
    refine (spec_ok _).2 ⟨?_, ?_, ⟨t3 ▸ hy.lock, t2, hy.values, ?_, lc, ?_, hy.failed, hy.count⟩, t4⟩
    · rw [hr, vec_len_val, o2, o1]; rfl
    · simp only [sharesOf, t1]; rfl
    · dsimp only; rw [t1]; exact hy.shares
    · dsimp only; rw [t1]; exact hy.fits
  · intro i it it' u hi e hu
    have li : i.val < s.n := by simpa [o2] using hi
    obtain ⟨j, ej, hj⟩ := place_word i (by omega)
    unfold finalization.Shares.ranked_loop2.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, vget l' rfl (by omega : i.val < l'.val.length), lift, ej, ← o3 i li]
    split
    · apply spec_bind (vpush u j (by omega))
      rintro u' ⟨p1, -⟩
      exact (spec_ok _).2 ⟨_, rfl, by rw [if_pos (decide_eq_true ‹_›), p1, nats_append, ← hj]; rfl⟩
    · exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg fun c => ‹¬ _› (of_decide_eq_true c), List.append_nil]⟩
  · intro it it' u e
    unfold finalization.Shares.ranked_loop2.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 rfl

end Refine.Freshet
