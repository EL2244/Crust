-- Copied by test/flat-copies.py. Do not edit.
import Refine.Flat.Proof.PointParts
import Refine.FlatRegistered.Proof.Same.Rounds
import Rust.FlatVerifyRegistered.Funs.LinkTree
/-! # The product trees -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Finset Rust Aggregate.Iop Aggregate.Iop.Inner Refine.Aggregate Refine.Flat Refine.Flat.Tape aggregate_flat_verify_registered
open Aggregate.Flat (cat eqR)
variable [X : Ext] {c : Ctx} {a k k' : ℕ} {tr : Reader} {s : St c} {m : Prop}
variable {cl : e.E} {y : L} {n nr np w : ℕ} {p : ℕ → L} {lv : link.tree.Level} {st : L × (ℕ → L)}

omit X in
theorem product_spec (v : Slice e.E) (hv : Pt IsL v.val n p) : link.tree.product v ⦃ r => toL r = ∏ i ∈ range n, p i ⦄ := by
  unfold link.tree.product link.tree.product_loop
  step as ⟨one, h1⟩
  refine range_loop _ n (fun i x => toL x = ∏ j ∈ range i, p j) _ _ _ (by simpa using hv.1) (by simp) (by simp [h1]) ?_ ?_
  · intro i it it' x hi h hx
    simp only [link.tree.product_loop.body, h, bind_tc_ok]
    step with slice_get hv i hi as ⟨u, hu⟩
    step as ⟨z, hz⟩
    exact ⟨z, rfl, by rw [hz, hu, hx, prod_range_succ]⟩
  · intro it x h hx
    simp only [link.tree.product_loop.body, h, bind_tc_ok]
    exact ⟨x, rfl, hx⟩
omit X in
theorem drop_update {off i : ℕ} (x : L) : drop off (Function.update p (off + i) x) = Function.update (drop off p) i x := by
  funext j
  by_cases e : j = i
  · subst e; simp [drop]
  · simp [drop, e]
omit X in
theorem drop_zero : drop 0 p = p := funext fun j => by simp [drop]
omit X in
theorem Pt.to0 {v : List e.E} (h : Pt IsL v n p) : Pt IsL v n (drop 0 p) := by rwa [drop_zero]
omit X in
theorem Pt.of0 {v : List e.E} (h : Pt IsL v n (drop 0 p)) : Pt IsL v n p := by rwa [drop_zero] at h
omit X in
theorem tree_joined {q : ℕ → L} (u v : Slice e.E) (hu : Pt IsL u.val n p) (hv : Pt IsL v.val w q) (h : n + w ≤ 2 ^ 31) :
    joined e.E.Insts.CoreMarkerCopy u v ⦃ r => Pt IsL r.val (n + w) (cat n p q) ⦄ := by
  have := usize_big
  have := hu.1
  have := hv.1
  step with joined_spec e.E.Insts.CoreMarkerCopy clone_eq u v (by scalar_tac) as ⟨r, hr⟩
  exact hr ▸ hu.append hv
omit X in
theorem tree_extended {q : ℕ → L} (u : alloc.vec.Vec e.E) (v : Slice e.E) (hu : Pt IsL u.val n p) (hv : Pt IsL v.val w q)
    (h : n + w ≤ 2 ^ 31) : alloc.vec.Vec.extend_from_slice e.E.Insts.CoreCloneClone u v ⦃ r => Pt IsL r.val (n + w) (cat n p q) ⦄ := by
  have := usize_big
  have := hu.1
  have := hv.1
  step with extend_spec' e.E.Insts.CoreCloneClone clone_eq u v (by scalar_tac) as ⟨r, hr⟩
  exact hr ▸ hu.append hv
omit X in
theorem caps : wMap + wE * 2 ≤ cap := by decide
/-- What stays true in a loop of rounds on a slice: its values, the claim, and the coordinates that it leaves alone. -/
abbrev Turn (c : Ctx) (a k k' n off : ℕ) (P : ℕ → Prop) (p : ℕ → L) (i : ℕ) (st : Reader × Slice e.E × e.E) (z : L × (ℕ → L))
    (s : St c) (m : Prop) : Prop :=
  Rep c a (if i = 0 then k else k') st.1 s m ∧ Pt IsL st.2.1.val n (drop off z.2) ∧ IsL st.2.2 z.1 ∧ ∀ j, P j → z.2 j = p j
theorem Rep.ended {i : ℕ} (h : Rep c a (if i = 0 then k else k') tr s m) (h0 : i = 0 → k' ≤ k) : Rep c a k' tr s m := by
  split at h
  · exact h.mono le_rfl (h0 ‹_›)
  · exact h
/-- The slice holds the n coordinates from off on, and the rounds take them rising. -/
theorem eq_rounds_at (D : Usize) (h1 : 1 ≤ D.val) (hD : D.val ≤ 64) (off : ℕ) (v : Slice e.E) (h : Rep c a k tr s m)
    (hv : Pt IsL v.val n (drop off p)) (hc : IsL cl y) (hk : k' + wE ≤ cap) (h0 : n = 0 → k' ≤ k) :
    link.tree.eq_rounds D tr v cl ⦃ o => Agrees (Rep c a k') m
      (fun _ z => Pt IsL o.2.2.1.val n (drop off z.2) ∧ IsL o.2.2.2 z.1 ∧ ∀ j < off, z.2 j = p j) o.1 o.2.1
      (along ((tape c).eqRound D.val) ((List.range n).map (off + ·)) (y, p) s) ⦄ := by
  unfold link.tree.eq_rounds link.tree.eq_rounds_loop
  have hl : v.len.val = n := by simpa using hv.1
  refine packed_loop (put3 _ _ _) _ v.len (fun i => roundAt ((tape c).eqRound D.val) (off + i))
    (fun i => along ((tape c).eqRound D.val) (((List.range n).map (off + ·)).drop i)) (Turn c a k k' n off (· < off) p) (tr, v, cl)
    (fun i hi z => along_map_drop _ _ (hl ▸ hi) z) ?_ ?_ ?_
  · rintro i it it' ⟨tr, v, cl⟩ z s m hi e ⟨h, hv, hc, hp⟩
    simp only [link.tree.eq_rounds_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step with slice_get hv i (by omega) as ⟨u, hu⟩
    refine WP.spec_bind (eq_round_spec D h1 hD h hu hc hk) ?_
    rintro ⟨r, tr1, cl1⟩ hr
    cases r with
    | Ok x =>
      obtain ⟨o, s', m', e1, ⟨h1, h2⟩, h3⟩ := Agrees.ok.1 hr
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      have : i.val < v.val.length := by have := hv.1; dsimp only at this; omega
      step as ⟨w, hw⟩
      refine .inl ⟨(tr1, w, cl1), _, s', m', rfl, roundAt_some _ e1, by simpa using h3, ?_, h2, fun j hj => ?_⟩
      · rw [hw, Slice.set_val_eq, drop_update]; exact hv.set h1
      · exact (Function.update_of_ne (by omega) _ _).trans (hp j hj)
    | Err err =>
      simp only [uncurry_apply_pair, branch_err, residual_err, bind_tc_ok, WP.spec_ok]
      exact .inr ⟨_, _, rfl, rfl, roundAt_none _ (Agrees.err.1 hr)⟩
  · rintro it it' ⟨tr, v, cl⟩ z s m e ⟨h, hv, hc, hp⟩
    simp only [link.tree.eq_rounds_loop.body, e, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [List.drop_of_length_le (by rw [hl]; simp)]
    exact Agrees.pure ⟨hv, hc, hp⟩ (h.ended (by omega))
  · exact ⟨h, hv, hc, fun _ _ => rfl⟩
theorem eq_rounds_spec (D : Usize) (h1 : 1 ≤ D.val) (hD : D.val ≤ 64) (v : Slice e.E) (h : Rep c a k tr s m)
    (hv : Pt IsL v.val n p) (hc : IsL cl y) (hk : k' + wE ≤ cap) (h0 : n = 0 → k' ≤ k) :
    link.tree.eq_rounds D tr v cl ⦃ o => Agrees (Rep c a k') m (fun _ z => Pt IsL o.2.2.1.val n z.2 ∧ IsL o.2.2.2 z.1)
      o.1 o.2.1 (along ((tape c).eqRound D.val) (List.range n) (y, p) s) ⦄ := by
  refine WP.spec_mono (eq_rounds_at D h1 hD 0 v h (Pt.to0 hv) hc hk h0) fun o ho => ?_
  simp only [Nat.zero_add, List.map_id', drop_zero] at ho
  exact ho.mono (fun _ _ h => ⟨h.1, h.2.1⟩) fun _ _ => id
/-- The slice holds the first n coordinates, and the rounds take them from high - 1 down to low. -/
theorem tree_falling_spec (D : Usize) (h1 : 1 ≤ D.val) (hD : D.val ≤ 64) (v : Slice e.E) (low high : Usize) (h : Rep c a k tr s m)
    (hv : Pt IsL v.val n p) (hc : IsL cl y) (hl : low.val ≤ high.val) (hh : high.val ≤ n) (hk : k' + wE ≤ cap)
    (h0 : high.val - low.val = 0 → k' ≤ k) :
    link.tree.falling D tr v low high cl ⦃ o => Agrees (Rep c a k') m
      (fun _ z => Pt IsL o.2.2.1.val n z.2 ∧ IsL o.2.2.2 z.1 ∧ ∀ j, n ≤ j → z.2 j = p j) o.1 o.2.1
      (along ((tape c).eqRound D.val) ((List.range (high.val - low.val)).map (high.val - 1 - ·)) (y, p) s) ⦄ := by
  unfold link.tree.falling link.tree.falling_loop
  step as ⟨cnt, hcnt⟩
  refine packed_loop (put3 _ _ _) _ cnt (fun i => roundAt ((tape c).eqRound D.val) (0 + (high.val - 1 - i)))
    (fun i => along ((tape c).eqRound D.val) (((List.range (high.val - low.val)).map (high.val - 1 - ·)).drop i))
    (Turn c a k k' n 0 (n ≤ ·) p) (tr, v, cl) (fun i hi z => by rw [Nat.zero_add]; exact along_map_drop _ _ (by omega) z) ?_ ?_ ?_
  · rintro i it it' ⟨tr, v, cl⟩ z s m hi e ⟨h, hv, hc, hp⟩
    simp only [link.tree.falling_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨i1, hi1⟩
    step as ⟨j, hj⟩
    have hj' : high.val - 1 - i.val = j.val := by omega
    step with slice_get hv j (by omega) as ⟨u, hu⟩
    refine WP.spec_bind (eq_round_spec D h1 hD h hu hc hk) ?_
    rintro ⟨r, tr1, cl1⟩ hr
    cases r with
    | Ok x =>
      obtain ⟨o, s', m', e1, ⟨h1, h2⟩, h3⟩ := Agrees.ok.1 hr
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      have : j.val < v.val.length := by have := hv.1; dsimp only at this; omega
      step as ⟨w, hw⟩
      refine .inl ⟨(tr1, w, cl1), _, s', m', rfl, roundAt_some _ (hj' ▸ e1), by simpa using h3, ?_, h2, fun j hj => ?_⟩
      · rw [hw, Slice.set_val_eq, hj', drop_update]; exact hv.set h1
      · exact (Function.update_of_ne (by omega) _ _).trans (hp j hj)
    | Err err =>
      simp only [uncurry_apply_pair, branch_err, residual_err, bind_tc_ok, WP.spec_ok]
      exact .inr ⟨_, _, rfl, rfl, roundAt_none _ (hj' ▸ Agrees.err.1 hr)⟩
  · rintro it it' ⟨tr, v, cl⟩ z s m e ⟨h, hv, hc, hp⟩
    simp only [link.tree.falling_loop.body, e, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [List.drop_of_length_le (by simp; omega)]
    exact Agrees.pure ⟨Pt.of0 hv, hc, hp⟩ (h.ended (by omega))
  · exact ⟨h, Pt.to0 hv, hc, fun _ _ => rfl⟩
theorem diff_rounds_spec (v : Slice e.E) (h : Rep c a k tr s m) (hv : Pt IsL v.val n p) (hc : IsL cl y)
    (hk : k' + wE ≤ cap) (h0 : n = 0 → k' ≤ k) :
    link.tree.diff_rounds tr v cl ⦃ o => Agrees (Rep c a k') m (fun _ z => Pt IsL o.2.2.1.val n z.2 ∧ IsL o.2.2.2 z.1)
      o.1 o.2.1 (along (tape c).eqDiff (List.range n) (y, p) s) ⦄ := by
  unfold link.tree.diff_rounds link.tree.diff_rounds_loop
  have hl : v.len.val = n := by simpa using hv.1
  refine packed_loop (put3 _ _ _) _ v.len (fun i => roundAt (tape c).eqDiff (0 + i))
    (fun i => along (tape c).eqDiff ((List.range n).drop i)) (Turn c a k k' n 0 (n ≤ ·) p) (tr, v, cl)
    (fun i hi z => by rw [Nat.zero_add]; exact along_range_drop _ (hl ▸ hi) z) ?_ ?_ ?_
  · rintro i it it' ⟨tr, v, cl⟩ z s m hi e ⟨h, hv, hc, hp⟩
    simp only [link.tree.diff_rounds_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step with slice_get hv i (by omega) as ⟨u, hu⟩
    refine WP.spec_bind (eq_diff_spec h hu hc hk) ?_
    rintro ⟨r, tr1, cl1⟩ hr
    cases r with
    | Ok x =>
      obtain ⟨o, s', m', e1, ⟨h1, h2⟩, h3⟩ := Agrees.ok.1 hr
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      have : i.val < v.val.length := by have := hv.1; dsimp only at this; omega
      step as ⟨w, hw⟩
      refine .inl ⟨(tr1, w, cl1), _, s', m', rfl, roundAt_some _ e1, by simpa using h3, ?_, h2, fun j hj => ?_⟩
      · rw [hw, Slice.set_val_eq, drop_update]; exact hv.set h1
      · exact (Function.update_of_ne (by omega) _ _).trans (hp j hj)
    | Err err =>
      simp only [uncurry_apply_pair, branch_err, residual_err, bind_tc_ok, WP.spec_ok]
      exact .inr ⟨_, _, rfl, rfl, roundAt_none _ (Agrees.err.1 hr)⟩
  · rintro it it' ⟨tr, v, cl⟩ z s m e ⟨h, hv, hc, hp⟩
    simp only [link.tree.diff_rounds_loop.body, e, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [List.drop_of_length_le (by rw [hl]; simp)]
    exact Agrees.pure ⟨Pt.of0 hv, hc⟩ (h.ended (by omega))
  · exact ⟨h, Pt.to0 hv, hc, fun _ _ => rfl⟩
omit X in
theorem coords_eq (h3 : 3 ≤ nr) : Trees.layerCoords nr np = (List.range (nr - 3)).map (nr - 1 - ·) ++
    ((List.range np).map (nr + ·) ++ (List.range (3 - 0)).map (3 - 1 - ·)) := by
  rw [Trees.layerCoords, List.append_assoc]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 _ => ?_
  simp only [List.length_map, List.length_reverse, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range]
  omega
theorem layer_spec (D : Usize) {d : ℕ} (hd : d = 1 ∨ d = 2) (hD : D.val = 2 ^ d) (h : Rep c a k tr s m) (hl : LevelIs lv nr np st)
    (h3 : 3 ≤ nr) (hs : np ≤ 64) (hm : wMap ≤ k) (hk : k' + wE * 2 ≤ cap) :
    link.tree.layer D tr lv ⦃ o => Agrees (Rep c a k') m (fun v z => LevelIs v nr (np + d) z) o.1 o.2
      ((tape c).layer nr np d st s) ⦄ := by
  obtain ⟨hrow, hpos, hval⟩ := hl
  have hD1 : 1 ≤ D.val ∧ D.val ≤ 64 ∧ D.val / 2 = d := by rcases hd with rfl | rfl <;> omega
  have hc := caps
  have hlen : lv.row.len.val = nr := by simpa using hrow.1
  unfold link.tree.layer Tape.layer
  rw [coords_eq h3, ← hD]
  simp only [along_append, bind_assoc]
  refine Returns.pair (draw_map_spec (k := 0) (h.mono le_rfl (by omega))) ?_
  rintro mp tr1 f s1 m1 hf h1
  simp only [uncurry_apply_pair]
  step with hf lv.value as ⟨c0, hc0⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  rw [show toL lv.value = st.1 from hval] at hc0
  refine Agrees.seq (hlen ▸ tree_falling_spec (k' := 0) D hD1.1 hD1.2.1 _ 3#usize lv.row.len h1 hrow hc0 (by scalar_tac)
    hlen.le (by omega) fun _ => le_rfl) ?_ ?_
  swap
  · rintro ⟨r, tr2, s2, c2⟩ err (rfl : r = _)
    simp [branch_err, residual_err]
  rintro ⟨r, tr2, v2, c2⟩ _ ⟨y2, p2⟩ s2 m2 (rfl : r = _) ⟨hv2, hc2, hp2⟩ h2
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Agrees.seq (eq_rounds_at (k' := 0) D hD1.1 hD1.2.1 nr _ h2 (hpos.congr fun i _ => (hp2 _ (Nat.le_add_right _ _)).symm)
    hc2 (by omega) fun _ => le_rfl) ?_ ?_
  swap
  · rintro ⟨r, tr2, s2, c2⟩ err (rfl : r = _)
    simp [branch_err, residual_err]
  rintro ⟨r, tr3, v3, c3⟩ _ ⟨y3, p3⟩ s3 m3 (rfl : r = _) ⟨hv3, hc3, hp3⟩ h3'
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Agrees.seq (tree_falling_spec (k' := 0) D hD1.1 hD1.2.1 _ 0#usize 3#usize h3' (hv2.congr fun i hi => (hp3 i hi).symm) hc3
    (by decide) h3 (by omega) fun _ => le_rfl) ?_ ?_
  swap
  · rintro ⟨r, tr2, s2, c2⟩ err (rfl : r = _)
    simp [branch_err, residual_err]
  rintro ⟨r, tr4, v4, c4⟩ _ ⟨y4, p4⟩ s4 m4 (rfl : r = _) ⟨hv4, hc4, hp4⟩ h4
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Agrees.seq (read_whole_spec h4 D hD1.1 hD1.2.1) ?_ ?_
  swap
  · rintro ⟨r, tr2⟩ err (rfl : r = _)
    simp [branch_err, residual_err]
  rintro ⟨r, tr5⟩ x q s5 m5 (rfl : r = _) hx h5
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  step as ⟨i, hi⟩
  obtain rfl : d = i.val := by omega
  have hwd : wE * i.val ≤ wE * 2 := Nat.mul_le_mul_left _ (by omega)
  refine Returns.pair (draw_es_spec (k := k') i (h5.coins (by omega))) ?_
  rintro join tr6 z s6 m6 hz h6
  have hx' : Pt IsL x.to_slice.val D.val q := by simpa using hx
  simp only [uncurry_apply_pair]
  step with product_spec _ hx' as ⟨e1, he1⟩
  step with hf e1 as ⟨e2, he2⟩
  step as ⟨b, hb⟩
  simp only [need_eq, bind_tc_ok]
  refine Agrees.test (by rw [hb, he2, he1, show toL c4 = y4 from hc4]) (fun _ => ?_) (by simp [residual_err])
  dsimp only
  step with tree_joined (q := drop nr p3) join.deref (alloc.vec.Vec.deref ⟨v3⟩) (by simpa using hz) (by simpa using hv3) (by omega) as ⟨v, hv⟩
  step with mle_spec _ join.deref hx' (by simpa using hz) hD.le (by omega) as ⟨e3, he3⟩
  refine Agrees.pure ⟨hv4.congr fun j hj => by simp [Trees.shiftIn, hj], hv.cast (by omega) fun j hj => ?_, ?_⟩ h6
  · simp only [drop, Trees.shiftIn, cat, Nat.add_sub_cancel_left, Nat.add_lt_add_iff_left, Nat.not_lt.2 (Nat.le_add_right nr j), if_false]
    split
    · rfl
    · exact ((hp4 _ (by omega)).trans (congrArg p3 (by omega))).symm
  · rw [IsL, he3, hD]; rfl
theorem tree_fours_spec (count : Usize) (h : Rep c a k tr s m) (hl : LevelIs lv nr np st) (h3 : 3 ≤ nr)
    (hs : np + 2 * count.val ≤ 64) (hm : wMap ≤ k) (hk : k' + wE * 2 ≤ cap) (h0 : count.val = 0 → k' ≤ k) :
    link.tree.fours tr count lv ⦃ o => Agrees (Rep c a k') m (fun v z => LevelIs v nr (np + 2 * count.val) z) o.1 o.2
      ((tape c).dense nr (List.replicate count.val 2) np st s) ⦄ := by
  have hc := caps
  unfold link.tree.fours link.tree.fours_loop
  refine packed_loop (put2 _ _) _ count (fun i => (tape c).layer nr (np + 2 * i) 2)
    (fun i => (tape c).dense nr (List.replicate (count.val - i) 2) (np + 2 * i))
    (fun i (x : Reader × link.tree.Level) z s m => Rep c a (if i = 0 then k else max k' wMap) x.1 s m ∧
      LevelIs x.2 nr (np + 2 * i) z) (tr, lv) (fun i hi z => ?_) ?_ ?_ ?_
  · rw [show count.val - i = count.val - (i + 1) + 1 by omega, List.replicate_succ]; rfl
  · rintro i it it' ⟨tr, lv⟩ z s m hi e ⟨h, hl⟩
    simp only [link.tree.fours_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine WP.spec_bind (layer_spec (k' := max k' wMap) 4#usize (.inr rfl) rfl h hl h3 (by omega) (by split <;> omega) (by omega)) ?_
    rintro ⟨r, tr1⟩ hr
    cases r with
    | Ok x =>
      obtain ⟨o, s', m', e1, h1, h2⟩ := Agrees.ok.1 hr
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, WP.spec_ok]
      exact .inl ⟨(tr1, x), o, s', m', rfl, e1, by simpa using h2, h1⟩
    | Err err =>
      simp only [uncurry_apply_pair, branch_err, residual_err, bind_tc_ok, WP.spec_ok]
      exact .inr ⟨_, _, rfl, rfl, Agrees.err.1 hr⟩
  · rintro it it' ⟨tr, lv⟩ z s m e ⟨h, hl⟩
    simp only [link.tree.fours_loop.body, e, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [Nat.sub_self]
    refine Agrees.pure hl (h.mono le_rfl ?_)
    split <;> omega
  · exact ⟨h, hl⟩
theorem dense_spec (height : Usize) (h : Rep c a k tr s m) (hl : LevelIs lv nr np st) (h3 : 3 ≤ nr)
    (hs : np + height.val ≤ 64) (hm : wMap ≤ k) (hk : k' + wE * 2 ≤ cap) (h0 : height.val = 0 → k' ≤ k) :
    link.tree.dense tr height lv ⦃ o => Agrees (Rep c a k') m (fun v z => LevelIs v nr (np + height.val) z) o.1 o.2
      ((tape c).dense nr (Trees.layers height.val) np st s) ⦄ := by
  have hc := caps
  unfold link.tree.dense Trees.layers
  step as ⟨i, hi⟩
  split
  · have h1 : height.val % 2 = 1 := by scalar_tac
    rw [h1, List.replicate_one, List.singleton_append, Tape.dense]
    refine Agrees.seq (layer_spec (k' := max k' wMap) 2#usize (.inl rfl) rfl h hl h3 (by omega) hm (by omega)) ?_ ?_
    · rintro ⟨r, tr1⟩ x z s1 m1 (rfl : r = _) hx h2
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      step as ⟨j, hj⟩
      rw [← hj, show np + height.val = np + 1 + 2 * j.val by omega]
      exact tree_fours_spec j h2 hx h3 (by omega) (by omega) hk fun _ => by omega
    · rintro ⟨r, tr1⟩ err (rfl : r = _)
      simp [branch_err, residual_err]
  · have h1 : height.val % 2 = 0 := by scalar_tac
    step as ⟨j, hj⟩
    rw [h1, List.replicate_zero, List.nil_append, ← hj, show np + height.val = np + 2 * j.val by omega]
    exact tree_fours_spec j h hl h3 (by omega) hm hk fun _ => h0 (by omega)
omit X in
theorem in_order_spec {row nib word : ℕ → L} (u v x : Slice e.E) (hu : Pt IsL u.val nr row) (hv : Pt IsL v.val 4 nib)
    (hx : Pt IsL x.val w word) (h3 : 3 ≤ nr) (h2 : 2 ≤ w) (hs : nr + w ≤ 64) :
    link.tree.in_order u v x ⦃ r => Pt IsL r.val (nr + w + 4) fun i => if i < nr - 3 then row (3 + i)
      else if i < nr + w - 5 then word (2 + (i - (nr - 3))) else if i < nr + w - 5 + 4 then nib (i - (nr + w - 5))
      else if i < nr + w - 5 + 6 then word (i - (nr + w - 5 + 4)) else row (i - (nr + w - 5 + 6)) ⦄ := by
  unfold link.tree.in_order
  step with slice_from hu 3#usize h3 as ⟨s0, h0⟩
  step with slice_from hx 2#usize h2 as ⟨s1, h1⟩
  step with tree_joined _ _ h0 h1 (by scalar_tac) as ⟨p0, hp0⟩
  step with tree_extended _ _ hp0 hv (by scalar_tac) as ⟨p1, hp1⟩
  step with slice_to hx 2#usize h2 as ⟨s2, hs2⟩
  step with tree_extended _ _ hp1 hs2 (by scalar_tac) as ⟨p2, hp2⟩
  step with slice_to hu 3#usize h3 as ⟨s3, hs3⟩
  refine WP.spec_mono (tree_extended _ _ hp2 hs3 (by scalar_tac)) fun r hr => hr.cast (by scalar_tac) fun i hi => ?_
  simp only [cat]
  split_ifs <;> first | omega | rfl | (congr 1; omega)
omit X in
theorem pt_four {x0 x1 x2 x3 : e.E} (h0 : toL x0 = p 0) (h1 : toL x1 = p 1) (h2 : toL x2 = p 2) (h3 : toL x3 = p 3) :
    Pt IsL (Array.make 4#usize [x0, x1, x2, x3]).val 4 p :=
  ⟨rfl, fun i hi => by interval_cases i; exacts [h0, h1, h2, h3]⟩
/-- The two passes on the bits. -/
def onBits (T : Tape (St c) L) (nr w : ℕ) (rb : ℕ → L) (st : L × (ℕ → L)) : Soft (St c) ((ℕ → L) × (ℕ → L) × (ℕ → L)) := do
  let a ← along T.eqDiff (List.range (nr + w + 4)) st
  let v ← T.readEs 2
  let y ← many T.drawE 1
  Soft.need (v 0 * v 1 = a.1)
  let c ← along T.eqDiff (List.range (nr + w + 4)) (v 0 + y 0 * (v 0 + v 1), a.2)
  let x ← T.readEs 4
  let f : ℕ → L := fun b => 1 + rb b + rb b * x b
  Soft.need (y 0 * (f 0 * f 1 + f 2 * f 3) = c.1 + f 0 * f 1)
  let ν ← many T.drawE 2
  pure (c.2, x, ν)
theorem on_bits_spec {rb : ℕ → L} (rows : Usize) (v : alloc.vec.Vec e.E) (wt : Array e.E 4#usize) (h : Rep c a k tr s m)
    (hr : rows.val = nr) (hv : Pt IsL v.val (nr + w + 4) p) (hc : IsL cl y) (hw : Pt IsL wt.val 4 rb) (h3 : 3 ≤ nr) (h2 : 2 ≤ w)
    (hs : nr + w ≤ 64) (hk : k' + wE * 2 ≤ cap) :
    link.tree.on_bits tr rows v cl wt ⦃ o => Agrees (Rep c a k') m (fun b z =>
      Pt IsL b.row.val nr (fun t => if t < 3 then z.1 (nr + w - 5 + 6 + t) else z.1 (t - 3)) ∧
      Pt IsL b.word.val w (fun t => if t < 2 then z.1 (nr + w - 5 + 4 + t) else z.1 (nr - 3 + (t - 2))) ∧
      Pt IsL b.bit.val 6 (cat 2 z.2.2 (drop (nr + w - 5) z.1)) ∧ IsL b.value (ext 2 z.2.1 z.2.2)) o.1 o.2
      (onBits (tape c) nr w rb (y, p) s) ⦄ := by
  have hc' := caps
  unfold link.tree.on_bits onBits
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair, steps_many_one, bind_assoc, pure_bind, Function.update_self]
  refine Agrees.seq (diff_rounds_spec (k' := 0) _ h hv hc (by omega) fun _ => Nat.zero_le _) ?_ ?_
  swap
  · rintro ⟨r, tr2, s2, c2⟩ err (rfl : r = _)
    simp [branch_err, residual_err]
  rintro ⟨r, tr1, v1, c1⟩ _ ⟨y1, p1⟩ s1 m1 (rfl : r = _) ⟨hv1, hc1⟩ h1
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Agrees.seq (read_es_spec h1 2#usize (by decide) (by decide)) ?_ ?_
  swap
  · rintro ⟨r, tr2⟩ err (rfl : r = _)
    simp [branch_err, residual_err]
  rintro ⟨r, tr2⟩ x q s2 m2 (rfl : r = _) hx h2'
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  step with array_at hx 0#usize (by decide) as ⟨x0, hx0⟩
  step with array_at hx 1#usize (by decide) as ⟨x1, hx1⟩
  refine Returns.pair (draw_e_spec (k := 0) (h2'.coins (by omega))) ?_
  rintro z tr3 zz s3 m3 (hz : toL z = zz) h3'
  simp only [uncurry_apply_pair]
  step as ⟨e1, he1⟩
  step as ⟨b, hb⟩
  simp only [need_eq, bind_tc_ok]
  refine Agrees.test (by rw [hb, he1, hx0, hx1, show toL c1 = y1 from hc1]) (fun _ => ?_) (by simp [residual_err])
  dsimp only
  step as ⟨e2, he2⟩
  step as ⟨e3, he3⟩
  step as ⟨c2, hc2⟩
  refine Agrees.seq (diff_rounds_spec (k' := 0) _ h3' hv1 (y := q 0 + zz * (q 0 + q 1)) (by rw [IsL, hc2, he3, he2, hx0, hx1, hz])
    (by omega) fun _ => le_rfl) ?_ ?_
  swap
  · rintro ⟨r, tr2, s2, c2⟩ err (rfl : r = _)
    simp [branch_err, residual_err]
  rintro ⟨r, tr4, v4, c4⟩ _ ⟨y4, p4⟩ s4 m4 (rfl : r = _) ⟨hv4, hc4⟩ h4
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Agrees.seq (read_es_spec h4 4#usize (by decide) (by decide)) ?_ ?_
  swap
  · rintro ⟨r, tr2⟩ err (rfl : r = _)
    simp [branch_err, residual_err]
  rintro ⟨r, tr5⟩ u g s5 m5 (rfl : r = _) hu h5
  have w0 := hw.2 0 (by decide); have w1 := hw.2 1 (by decide); have w2 := hw.2 2 (by decide); have w3 := hw.2 3 (by decide)
  have u0 := hu.2 0 (by decide); have u1 := hu.2 1 (by decide); have u2 := hu.2 2 (by decide); have u3 := hu.2 3 (by decide)
  simp (disch := decide) only [uncurry_apply_pair, branch_ok, bind_tc_ok, index_eq]
  iterate 18 step
  refine Agrees.test (by
    rw [b2_post, e29_post, e30_post, e28_post, high_post, low_post, e27_post, e26_post, e23_post, e21_post, e20_post, e17_post,
      e15_post, e14_post, e11_post, e9_post, e8_post, e5_post, w0, w1, w2, w3, u0, u1, u2, u3, hz, show toL c4 = y4 from hc4])
    (fun _ => ?_) (by simp [residual_err])
  dsimp only
  refine Returns.pair (draw_es_spec (k := k') 2#usize (h5.coins hk)) ?_
  rintro join tr6 ν s6 m6 hν h6
  simp only [uncurry_apply_pair]
  have hl4 : v4.val.length = nr + w + 4 := hv4.1
  have hp4 : Pt IsL (⟨v4⟩ : alloc.vec.Vec e.E).val (nr + w + 4) p4 := hv4
  have hν' : Pt IsL join.deref.val 2 ν := by simpa using hν
  step as ⟨g3, hg3⟩
  step as ⟨mm, hmm⟩
  have hm5 : mm.val = nr + w - 5 := by simp at hmm; omega
  step as ⟨i1, hi1⟩
  step with vec_from hp4 i1 (by omega) as ⟨t4, ht4⟩
  step with vec_to hp4 g3 (by omega) as ⟨t5, ht5⟩
  step with tree_joined _ _ ht4 ht5 (by omega) as ⟨ro, hro⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step with vec_part hp4 i2 i3 (by omega) (by omega) as ⟨t6, ht6⟩
  step with vec_part hp4 g3 mm (by omega) (by omega) as ⟨t7, ht7⟩
  step with tree_joined _ _ ht6 ht7 (by omega) as ⟨wo, hwo⟩
  step as ⟨i4, hi4⟩
  step with vec_part hp4 mm i4 (by omega) (by omega) as ⟨t9, ht9⟩
  step with tree_joined _ _ hν' ht9 (by omega) as ⟨bi, hbi⟩
  step with mle_spec u.to_slice _ (m := 4) (by simpa using hu) hν' (by decide) (by decide) as ⟨val, hval⟩
  refine Agrees.pure ⟨hro.cast (by omega) fun t ht => ?_, hwo.cast (by omega) fun t ht => ?_,
    hbi.cast (by omega) fun t ht => by simp only [cat, drop, hm5], hval⟩ h6
  · simp only [cat]; split_ifs <;> first | omega | (congr 1; omega)
  · simp only [cat]; split_ifs <;> first | omega | (congr 1; omega)
set_option maxHeartbeats 1000000 in
theorem bot_spec (h : Rep c a k tr s m) (hl : LevelIs lv nr (w + 4) st) (h3 : 3 ≤ nr) (h2 : 2 ≤ w) (hs : nr + w ≤ 64)
    (hm : wMap ≤ k) (hk : k' + wE * 2 ≤ cap) :
    link.tree.bot tr lv ⦃ o => Agrees (Rep c a k') m (fun v z => BottomIs v nr w z) o.1 o.2 ((tape c).bot nr w st s) ⦄ := by
  obtain ⟨hrow, hpos, hval⟩ := hl
  have hc := caps
  have hlen : lv.position.len.val = w + 4 := by simpa using hpos.1
  have hrl : lv.row.len.val = nr := by simpa using hrow.1
  have e : (tape c).bot nr w st = (tape c).drawMap >>= fun map => (tape c).plains (w + 8) (map (st.1 + 1)) >>= fun o =>
      (tape c).readWholes 1 >>= fun table => (tape c).readE >>= fun data => Soft.need (map (table 0 * data) = o.1) >>= fun _ =>
      onBits (tape c) nr w o.2 (data + ∏ b ∈ range 4, (1 + o.2 b), fun i => if i < nr - 3 then st.2 (3 + i)
        else if i < nr + w - 5 then o.2 (5 + (2 + (i - (nr - 3))))
        else if i < nr + w - 5 + 4 then (if i - (nr + w - 5) < 3 then o.2 (w + 5 + (i - (nr + w - 5))) else o.2 4)
        else if i < nr + w - 5 + 6 then o.2 (5 + (i - (nr + w - 5 + 4))) else st.2 (i - (nr + w - 5 + 6))) >>= fun z =>
      pure ⟨fun t => if t < 3 then z.1 (nr + w - 5 + 6 + t) else z.1 (t - 3),
        fun t => if t < 2 then z.1 (nr + w - 5 + 4 + t) else z.1 (nr - 3 + (t - 2)), cat 2 z.2.2 (drop (nr + w - 5) z.1),
        ext 2 z.2.1 z.2.2, o.2, drop nr st.2, cat 4 (fun k => if k < 3 then o.2 (w + 5 + k) else o.2 4) fun k => o.2 (5 + k),
        table 0⟩ := by
    simp only [Tape.bot, onBits, bind_assoc, pure_bind]
  rw [e]
  unfold link.tree.bot
  step as ⟨ww, hww⟩
  obtain rfl : w = ww.val := by omega
  refine Returns.pair (draw_map_spec (k := 0) (h.mono le_rfl (by omega))) ?_
  rintro mp tr1 f s1 m1 hf h1
  simp only [uncurry_apply_pair]
  step as ⟨e1, he1⟩
  step with hf e1 as ⟨c0, hc0⟩
  step as ⟨i1, hi1⟩
  rw [he1, show toL lv.value = st.1 from hval, add_comm] at hc0
  rw [← hi1]
  refine Agrees.seq (plains_spec (k' := 0) i1 h1 hc0 (by omega) fun _ => le_rfl) ?_ ?_
  swap
  · rintro ⟨r, tr2, c2⟩ err (rfl : r = _)
    simp [branch_err, residual_err]
  rintro ⟨r, tr2, c2⟩ v ⟨y2, rb⟩ s2 m2 (rfl : r = _) ⟨hv, hc2⟩ h2'
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  have lt8 : ∀ i : Usize, i.val < 8 → i.val < i1.val := fun _ h => by omega
  have e5 : (5#usize : Usize).val = 5 := rfl
  step with vec_at hv 0#usize (lt8 _ (by decide)) as ⟨r0, hr0⟩
  step with vec_at hv 1#usize (lt8 _ (by decide)) as ⟨r1, hr1⟩
  step with vec_at hv 2#usize (lt8 _ (by decide)) as ⟨r2, hr2⟩
  step with vec_at hv 3#usize (lt8 _ (by decide)) as ⟨r3, hr3⟩
  step as ⟨j5, hj5⟩
  step with vec_at hv j5 (by omega) as ⟨n0, hn0⟩
  step as ⟨j6, hj6⟩
  step with vec_at hv j6 (by omega) as ⟨n1, hn1⟩
  step as ⟨j7, hj7⟩
  step with vec_at hv j7 (by omega) as ⟨n2, hn2⟩
  step with vec_at hv 4#usize (lt8 _ (by decide)) as ⟨n3, hn3⟩
  refine Agrees.seq (read_whole_spec h2' 1#usize (by decide) (by decide)) ?_ ?_
  swap
  · rintro ⟨r, tr2⟩ err (rfl : r = _)
    simp [branch_err, residual_err]
  rintro ⟨r, tr3⟩ tb tq s3 m3 (rfl : r = _) htb h3'
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  step with array_at htb 0#usize (by decide) as ⟨t0, ht0⟩
  refine Agrees.seq (read_e_spec h3') ?_ ?_
  swap
  · rintro ⟨r, tr2⟩ err (rfl : r = _)
    simp [branch_err, residual_err]
  rintro ⟨r, tr4⟩ dt data s4 m4 (rfl : r = _) (hdt : toL dt = data) h4
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  step as ⟨e10, he10⟩
  step with hf e10 as ⟨e11, he11⟩
  step as ⟨b, hb⟩
  simp only [need_eq, bind_tc_ok]
  refine Agrees.test (by rw [hb, he11, he10, ht0, hdt, show toL c2 = y2 from hc2]) (fun _ => ?_) (by simp [residual_err])
  dsimp only
  step with vec_at hv 0#usize (lt8 _ (by decide)) as ⟨a0, ha0⟩
  step as ⟨b0, hb0⟩
  step with vec_at hv 1#usize (lt8 _ (by decide)) as ⟨a1, ha1⟩
  step as ⟨b1, hb1⟩
  step as ⟨d0, hd0⟩
  step with vec_at hv 2#usize (lt8 _ (by decide)) as ⟨a2, ha2⟩
  step as ⟨b2, hb2⟩
  step with vec_at hv 3#usize (lt8 _ (by decide)) as ⟨a3, ha3⟩
  step as ⟨b3, hb3⟩
  step as ⟨d1, hd1⟩
  step as ⟨ones, hones⟩
  simp only [lift, bind_tc_ok]
  have hnib : Pt IsL (Array.make 4#usize [n0, n1, n2, n3]).to_slice.val 4 fun k => if k < 3 then rb (ww.val + 5 + k) else rb 4 :=
    pt_four (hn0.trans (congrArg rb hj5)) (hn1.trans (congrArg rb hj6)) (hn2.trans (congrArg rb hj7)) hn3
  have hwt : Pt IsL (Array.make 4#usize [r0, r1, r2, r3]).val 4 rb := pt_four hr0 hr1 hr2 hr3
  step as ⟨i5, hi5⟩
  step with vec_part hv 5#usize i5 (by omega) (by omega) as ⟨wd, hwd⟩
  have hwd' : Pt IsL wd.val ww.val fun k => rb (5 + k) := hwd.cast (by omega) fun _ _ => rfl
  step with in_order_spec lv.row.deref _ wd (by simpa using hrow) hnib hwd' h3 h2 hs as ⟨pv, hpv⟩
  step as ⟨e22, he22⟩
  refine Agrees.seq (on_bits_spec lv.row.len pv _ h4 hrl hpv (y := data + ∏ b ∈ range 4, (1 + rb b))
    (by rw [IsL, he22, hones, hd0, hd1, hb0, hb1, hb2, hb3, ha0, ha1, ha2, ha3, hdt]; simp [prod_range_succ, mul_assoc]) hwt h3 h2 hs hk) ?_ ?_
  swap
  · rintro ⟨r, tr2⟩ err (rfl : r = _)
    simp [branch_err, residual_err]
  rintro ⟨r, tr5⟩ bits z s5 m5 (rfl : r = _) hz h5
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  step as ⟨i7, hi7⟩
  step with vec_part hv 5#usize i7 (by omega) (by omega) as ⟨wd2, hwd2⟩
  have hwd3 : Pt IsL wd2.val ww.val fun k => rb (5 + k) := hwd2.cast (by omega) fun _ _ => rfl
  step with tree_joined _ _ hnib hwd3 (by omega) as ⟨sec, hsec⟩
  exact Agrees.pure ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2, hwt, hpos, hsec.cast (by omega) fun _ _ => rfl, ht0⟩ h5

end Refine.FlatRegistered.Code
