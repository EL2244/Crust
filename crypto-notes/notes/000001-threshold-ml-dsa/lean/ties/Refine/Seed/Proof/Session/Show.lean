import Refine.Seed.Proof.Session.Spread

/-! # The step that builds the table and signs its root -/

namespace Refine.Seed.Session.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Session Classical
open Finset Refine.Seed.Proof Rust Result ControlFlow
open _root_.Seed (through hankel)
open _root_.Seed.Session (Member Point Pairs dom members dealers missing nodes runOf)
attribute [local irreducible] rising List.ofFn

open _root_.Seed.Session (echoCtx Shown Entries tag Table)

variable {st : setup.Setup}

theorem flatMap_fun (l : ℕ → F) {α : Type} (xs : List α) (a w : ℕ) (g : α → List F)
    (h : ∀ k (hk : k < xs.length), g xs[k] = (List.range w).map fun i => l (a + w * k + i)) :
    xs.flatMap g = (List.range (w * xs.length)).map fun i => l (a + i) := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs y ih =>
    have := h xs.length (by simp)
    rw [List.getElem_concat_length rfl] at this
    rw [List.flatMap_append, ih fun k hk => by rw [← h k (by simp; omega), List.getElem_append_left], List.flatMap_singleton, this,
      List.length_append, List.length_singleton, Nat.mul_succ, List.range_add, List.map_append, List.map_map]
    exact congrArg _ (List.map_congr_left fun i _ => by simp [Nat.add_assoc])

theorem ofFn_sub {n : ℕ} (a b : Fin n → F) : List.ofFn (a - b) = List.zipWith (· - ·) (List.ofFn a) (List.ofFn b) :=
  List.ext_getElem (by simp) fun _ _ _ => by simp

theorem ofFn_range {n : ℕ} (l : ℕ → F) : (List.ofFn fun i : Fin n => l i.val) = (List.range n).map l :=
  List.ext_getElem (by simp) fun _ _ _ => by simp

/-- The dealers' part of a leaf is a stretch of the opened list. -/
theorem own_entries {D : Finset F} (hD : st.t.val ≤ #D) (l : ℕ → F) (v : Rows st) :
    (rising D).flatMap (fun j => vals (maskAxes st v) (entriesOf st D l v j)) ++
      ((rising D).drop st.t.val).flatMap (fun j => vals (padAxes st v) (entriesOf st D l v j)) =
    (List.range (21 * #D + padLen st.plan (v.val + 1) * (#D - st.t.val))).map fun i => l (rowStart st #D v.val + i) := by
  have nd := (rising_rises D).nodup
  have := pad_ge st.plan (v.val + 1)
  rw [flatMap_fun l _ (rowStart st #D v.val) 21 _ fun k hk => ?_,
    flatMap_fun l _ (rowStart st #D v.val + 21 * #D) (padLen st.plan (v.val + 1)) _ fun k hk => ?_, List.length_drop, rising_length,
    List.range_add, List.map_append, List.map_map]
  · exact congrArg _ (List.map_congr_left fun i _ => by simp [Nat.add_assoc])
  · rw [List.getElem_drop, vals_pad, entriesOf, if_pos (mem_rising.1 (List.getElem_mem _)), nd.idxOf_getElem,
      if_neg (by omega), Nat.add_sub_cancel_left]
    conv_rhs => rw [show padLen st.plan (v.val + 1) = 21 + (padLen st.plan (v.val + 1) - 21) by omega, List.range_add,
      List.map_append, List.map_map, ← show padLen st.plan (v.val + 1) = 21 + (padLen st.plan (v.val + 1) - 21) by omega]
    exact congrArg₂ _ (ofFn_range fun i => l (_ + i)) ((ofFn_range fun i => l (_ + 21 + i)).trans
      (List.map_congr_left fun i _ => by simp [rowStart, Nat.add_assoc]))
  · rw [vals_mask, entriesOf, if_pos (mem_rising.1 (List.getElem_mem _)), nd.idxOf_getElem]
    exact ofFn_range fun i => l (_ + i)

theorem shown_slice (hp : PlanOk st.plan) (M : Finset F) (S : Shown (model st)) {k : ℕ} (hk : k < (rising M).length)
    (v : Rows st) : ∃ R, (shownList M S).drop (21 * (k * rowsOf st.plan + v.val)) =
      List.ofFn (fun i : Fin 21 => S (v, (rising M)[k], i)) ++ R := by
  have in1 : ∀ j, ((rows st).flatMap fun v => List.ofFn fun i : Fin 21 => S (v, j, i)).length = 21 * rowsOf st.plan := fun j => by
    rw [flatMap_const _ _ 21 fun _ _ => List.length_ofFn, rows_length hp]
  obtain ⟨R, e⟩ := flatMap_drop (fun j => (rows st).flatMap fun v => List.ofFn fun i : Fin 21 => S (v, j, i))
    ((rising M).getD · 0) (fun k => 21 * rowsOf st.plan * k) _ rfl (fun k _ => by rw [in1, Nat.mul_succ]) hk []
  obtain ⟨R', e'⟩ := flatMap_drop (fun v => List.ofFn fun i : Fin 21 => S (v, (rising M)[k], i)) (rowAt st) (fun k => 21 * k) _ rfl
    (fun k _ => by rw [List.length_ofFn]; omega) (row_lt hp v) R
  rw [← rows_eq hp, rowAt_self] at e'
  rw [List.append_nil, List.flatMap_map, ← flatMap_getD (rising M) 0 fun j => (rows st).flatMap fun v =>
    List.ofFn fun i : Fin 21 => S (v, j, i), List.getD_eq_getElem _ _ hk] at e
  exact ⟨R', by rw [← e', ← e, List.drop_drop, shownList]; congr 1; ring⟩

theorem helped_is (hp : PlanOk st.plan) (big : 2 ^ 63 ≤ Usize.max) (r : session.Member) (hd : table.Head) (u : Usize)
    (leaf : alloc.vec.Vec U16) (v : Rows st) (hu : u.val = v.val + 1) {M Lst : Finset F} {Fl : F → F → Pairs (model st)}
    {S : F → Shown (model st)} {g : (model st).Coin} {lo : List F} (hM : #M ≤ 128) (hL : #Lst ≤ 128)
    (h1 : hd.helpers.val.length = #Lst) (hc : Is hd.coin.val (List.ofFn (n := 246) g))
    (h2 : Are r.files.val ((rising M).flatMap fun j => (rising Lst).map fun i => pairsList (Fl i j)))
    (h3 : Are r.shown.val ((rising Lst).map fun i => shownList M (S i))) (ho : Is leaf.val lo) (hl : lo.length ≤ 2 ^ 40) :
    session.Member.helped r st hd u leaf ⦃ z => Is z.val (lo ++ (rising M).flatMap fun j => (rising Lst).flatMap fun i =>
      padList (Fl i j v).1 ++ List.ofFn (n := 21) ((fun l => S i (v, j, l)) - tag g (Fl i j v))) ⦄ := by
  have hW := width21
  have R := rows_le hp
  have vl := row_lt hp v
  have lM := rising_length M
  have lL := rising_length Lst
  let G (j k : ℕ) : List F := padList (Fl ((rising Lst).getD k 0) ((rising M).getD j 0) v).1 ++ List.ofFn (n := 21)
    ((fun l => S ((rising Lst).getD k 0) (v, (rising M).getD j 0, l)) - tag g (Fl ((rising Lst).getD k 0) ((rising M).getD j 0) v))
  have e1 := range_mul #M #Lst G
  have e2 := range_mul #M #Lst fun j k => [pairsList (Fl ((rising Lst).getD k 0) ((rising M).getD j 0))]
  rw [flatMap_getD (rising M) 0, lM, List.flatMap_congr fun j _ => (flatMap_getD (rising Lst) 0 _).trans (by rw [lL]), ← e1]
  rw [flatMap_getD (rising M) 0, lM, List.flatMap_congr fun j _ => (List.map_eq_flatMap.trans (flatMap_getD (rising Lst) 0 _)).trans
    (by rw [lL]), ← e2, ← List.map_eq_flatMap] at h2
  have lf := h2.len
  have ls := h3.len
  simp only [List.length_map, List.length_range] at lf ls
  have mm : #M * #Lst ≤ 128 * 128 := Nat.mul_le_mul hM hL
  have lG : ∀ j k, (G j k).length = padLen st.plan (v.val + 1) + 21 := fun j k => by
    rw [List.length_append, pad_length, tag_length]
  have := pad_le st.plan (v.val + 1)
  unfold session.Member.helped session.Member.helped_loop
  refine append_loop (List.range (#M * #Lst)) _ _ _ _ (by simp; omega) leaf ho ?_ ?_
  · intro a it it' w lw ha _ e hw c
    simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero, List.length_range, List.getElem_range] at ha c ⊢
    rw [flatMap_const _ _ _ fun _ _ => lG .., lG, List.length_range] at c
    have : (padLen st.plan (v.val + 1) + 21) * (#M * #Lst) ≤ 247 * (128 * 128) := Nat.mul_le_mul (by omega) mm
    have pos : 0 < #Lst := Nat.pos_of_ne_zero fun c => by rw [c] at ha; omega
    have q1 := Nat.mod_lt a.val pos
    have q2 : a.val / #Lst < #M := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    unfold session.Member.helped_loop.body
    simp only [e]
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    have ej : j.val = a.val / #Lst := by rw [hj]; simp [h1]
    have ek : k.val = a.val % #Lst := by rw [hk]; simp [h1]
    (try dsimp only); refine spec_bind (rows_call hp) ?_; rintro i2 hi2
    have : j.val * i2.val ≤ 128 * 2 ^ 21 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨f, hf⟩
    have ef : f.val = 21 * (j.val * rowsOf st.plan + v.val) := by rw [hf, hW, hi5, hi4, hi3, hi2, hu]; rfl
    step as ⟨sh, hsh⟩
    have ish := h3.at k.val (by omega)
    rw [List.getElem_map, ← hsh] at ish
    obtain ⟨Q, q⟩ := shown_slice hp M (S (rising Lst)[k.val]) (k := j.val) (by omega) v
    have lq := congrArg List.length q
    rw [List.length_drop, ← ish.len, List.length_append, List.length_ofFn, ← ef] at lq
    step as ⟨i6, hi6⟩
    have b6 : f.val ≤ i6.val ∧ i6.val ≤ sh.val.length := by omega
    step as ⟨s, e3, e4⟩
    (try dsimp only); refine spec_bind (to_vec16 s) ?_; rintro en hen
    have ien : Is en.val (List.ofFn fun i : Fin 21 => S (rising Lst)[k.val] (v, (rising M)[j.val], i)) := by
      have := ish.slice f.val i6.val
      rwa [← e3, ← hen, hi6, hW, Nat.add_sub_cancel_left, ef, q, List.take_left' List.length_ofFn] at this
    step as ⟨fl, hfl⟩
    have ifl := h2.at a.val (by omega)
    rw [List.getElem_map, List.getElem_range, ← hfl, ← ej, ← ek] at ifl
    (try dsimp only); refine spec_bind (tag_at_is hp hd.coin.slice fl.slice u v hu hc (Q := []) (by rwa [List.append_nil])) ?_; rintro t ht
    (try dsimp only); refine spec_bind (sub_is en.slice t.to_slice ien (by rw [to_slice_val]; exact ht) (by rw [List.length_ofFn, tag_length])) ?_; rintro s5 h5
    step as ⟨fl', hfl'⟩
    obtain ⟨p1, p2⟩ := pad_slice hp (w := fl'.val) (by rw [hfl', ← hfl, ← pairsList_eq]; exact ifl) v
    (try dsimp only); refine spec_bind (pad_at_call hp u (by omega) (by omega)) ?_; rintro i7 hi7
    step as ⟨i8, hi8⟩
    (try dsimp only); refine spec_bind (pad_at_call hp i8 (by omega) (by omega)) ?_; rintro i9 hi9
    rw [hi8, hu] at hi9
    rw [hu] at hi7
    have := padAt_mono hp (Nat.le_succ v.val)
    step as ⟨s6, e5, e6⟩
    rw [← hi7, ← hi9, ← e5] at p1
    have l6 := p1.len
    have l5 := h5.len
    rw [pad_length] at l6
    rw [List.length_zipWith, List.length_ofFn, tag_length] at l5
    (try dsimp only); refine spec_bind (extend16 w s6 (by rw [hw.len]; omega)) ?_; rintro w1 e7
    (try dsimp only); refine spec_bind (extend16 w1 s5 (by rw [e7, List.length_append, hw.len]; omega)) ?_; rintro w2 e8
    refine ret ⟨_, rfl, ?_⟩
    rw [e8, e7, List.append_assoc, ← ej, ← ek]
    refine hw.append (p1.append ?_)
    rw [List.getD_eq_getElem _ _ (show k.val < _ by omega), List.getD_eq_getElem _ _ (show j.val < _ by omega)] at h5 ⊢
    exact (ofFn_sub (n := 21) _ _).symm ▸ h5
  · intro it it' v e
    unfold session.Member.helped_loop.body
    simp only [e, bind_tc_ok]
    exact ret rfl

theorem leaf_length (hp : PlanOk st.plan) (t : Table (model st) (Dig × Finset F) (List ℕ)) (v : Rows st) :
    (leafList t v).length = 21 * #t.dealers + padLen st.plan (v.val + 1) * (#t.dealers - st.t.val) +
      (padLen st.plan (v.val + 1) + 21) * #(others t) * #t.listed := by
  rw [leafList, List.length_append, List.length_append, flatMap_const _ _ 21 fun _ _ => by rw [vals_mask, tag_length],
    flatMap_const _ _ _ fun _ _ => by rw [vals_pad, pad_length],
    flatMap_const _ _ ((padLen st.plan (v.val + 1) + 21) * #t.listed) fun _ _ => by
      rw [flatMap_const _ _ _ fun _ _ => by rw [vals_append, vals_pad, vals_mask, List.length_append, pad_length, tag_length],
        rising_length], List.length_drop, rising_length, rising_length]
  ring

theorem rows_is' [varve.Ext] (hs : SetupOk st) (big : 2 ^ 63 ≤ Usize.max) (r : session.Member) (hd : table.Head) (list : Slice U16)
    (t : Table (model st) (Dig × Finset F) (List ℕ)) {l : List F} (hl : Is list.val l) (sz : Sized st hd) {d} (ed : table.head_id hd = ok d)
    (h1 : hd.dealers.val.length = #t.dealers) (h2 : hd.missing.val.length = #(others t)) (h3 : hd.helpers.val.length = #t.listed)
    (h4 : l.length = entriesLen st #t.dealers) {G : Rows st → List F}
    (h5 : ∀ v, leafList t v = (l.drop (rowStart st #t.dealers v.val)).take
      (21 * #t.dealers + padLen st.plan (v.val + 1) * (#t.dealers - st.t.val)) ++ G v)
    (h6 : ∀ (u : Usize) leaf lo v, u.val = v.val + 1 → Is leaf.val lo → lo.length ≤ 2 ^ 40 →
      session.Member.helped r st hd u leaf ⦃ z => Is z.val (lo ++ G v) ⦄) :
    session.Member.rows r st hd list ⦃ o => ∃ z, o = some z ∧ (∀ x ∈ z.val, x.head = d) ∧
      z.val.map (fun x => (x.u.val, words x.values)) = (rows st).map fun v => (v.val + 1, residues (leafList t v)) ⦄ := by
  have hp := hs.2.2.2.2
  have R := rows_le hp
  have lr := rows_length hp
  have d128 : #t.dealers ≤ 128 := h1 ▸ sz.2.2.1
  have E := entriesLen_le hp d128
  have mono : ∀ k ≤ rowsOf st.plan, rowStart st #t.dealers k ≤ entriesLen st #t.dealers := fun k hk =>
    Nat.add_le_add (Nat.mul_le_mul_left _ hk) (Nat.mul_le_mul_right _ (padAt_mono hp hk))
  unfold session.Member.rows session.Member.rows_loop
  (try dsimp only); refine spec_bind (rows_call hp) ?_; rintro i hi
  step as ⟨i1, hi1⟩
  refine span_loop stepsSize _ (fun u (y : alloc.vec.Vec table.Row × Usize) => y.2.val = rowStart st #t.dealers (u - 1) ∧ (∀ x ∈ y.1.val, x.head = d) ∧
    y.1.val.map (fun x => (x.u.val, words x.values)) = ((rows st).take (u - 1)).map fun v => (v.val + 1, residues (leafList t v)))
    _ _ _ _ ⟨by simp [rowStart, padAt_one hp], by simp, rfl⟩ ?_ ?_
  · rintro u it it' ⟨z, a⟩ u1 hu e ⟨a1, a0, a2⟩
    have u1 : 1 ≤ u.val := u1
    dsimp only at a0 a1 a2
    have hk : u.val - 1 < (rows st).length := by omega
    have hv := rows_at hp u1 hk
    have lz := congrArg List.length a2
    simp only [List.length_map, List.length_take] at lz
    rw [show u.val + 1 - 1 = u.val - 1 + 1 by omega, take_succ _ hk]
    generalize (rows st)[u.val - 1] = v at *
    have s1 := rowStart_succ hp #t.dealers v.val
    have s2 := mono (v.val + 1) (row_lt hp v)
    rw [show u.val - 1 = v.val by omega] at a1 ⊢
    have ll := hl.len
    unfold session.Member.rows_loop.body
    simp only [e]
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    (try dsimp only); refine spec_bind (Refine.Seed.Proof.rows.1 st hd u sz) ?_; rintro n hn
    rw [ownLen, alloc.vec.Vec.length, h1, hv] at hn
    step as ⟨nx, hnx⟩
    step as ⟨s, e1, e2⟩
    (try dsimp only); refine spec_bind (to_vec16 s) ?_; rintro leaf hleaf
    have il := hl.slice a.val nx.val
    rw [← e1, ← hleaf, hnx, Nat.add_sub_cancel_left, a1, hn] at il
    (try dsimp only); refine spec_bind (h6 u leaf _ v hv il (by rw [List.length_take]; omega)) ?_; rintro leaf1 h7
    rw [← h5] at h7
    (try dsimp only); refine spec_bind (Refine.Seed.Proof.rows.2.2.1 st hd u leaf1 d sz ed) ?_; rintro o ho
    rw [if_pos ⟨u1, by omega, by
      rw [alloc.vec.Vec.length, h7.len, leaf_length hp, leafLen, ownLen]
      simp only [alloc.vec.Vec.length, h1, h2, h3, hv]⟩] at ho
    subst ho
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    step as ⟨z1, e3⟩
    refine .inl ⟨_, rfl, by dsimp only; omega, by simpa [e3, or_imp, forall_and] using a0, ?_⟩
    rw [e3, List.map_append, List.map_append, a2, show u.val - 1 = v.val by omega]
    exact congrArg (_ ++ [·]) (Prod.ext hv h7)
  · rintro it it' ⟨z, a⟩ e ⟨-, a0, a2⟩
    unfold session.Member.rows_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, z, rfl, a0, by rwa [List.take_of_length_le (by simp; omega)] at a2⟩

variable [varve.Ext] {H : Calls} {π : Process} {id : setup.Identity} {signer : ext.SigningKey}
  {m : Member (model st) (types st)} {r : session.Member} {x : F → Option Log.Message} {b : Slice U8} {ps : Slice log.Post}

/-- The root of the code's table is the machine's. -/
theorem root_is (hH : CallsAre H) (hs : SetupOk st) (nd : ℕ) {t : Table (model st) (Dig × Finset F) (List ℕ)} {z : table.Table}
    (h : TableIs H t z) (h1 : t.dealers ⊆ (model st).committee ()) (h2 : t.listed ⊆ (model st).committee ()) :
    table.Table.root z ⦃ d => dig d = (plan H st nd).root t ⦄ := by
  obtain ⟨a, -, -, e⟩ := h
  simp only [headOf, Prod.mk.injEq] at a
  obtain ⟨d1, d2, d3, -, d5, d6, d7⟩ := a
  have n := hs.2.1
  obtain ⟨v, e1, e2⟩ := spec_imp_exists (heads.1 z.head
    (fun j hj => by have := numbers_range n h1 _ (d3 ▸ List.mem_map_of_mem hj : j.val ∈ _); omega)
    (fun j hj => by have := numbers_range n h2 _ (d5 ▸ List.mem_map_of_mem hj : j.val ∈ _); omega) (Is.small d6)
    (by rw [alloc.vec.Vec.length, Is.len d6, coin_length]; norm_num))
  have lt := congrArg List.length e
  have : 1 ≤ widthOf (leaves H t).length := Nat.one_le_two_pow
  rw [List.length_map, nodesOf, List.length_map, List.length_range] at lt
  refine spec_mono ((tables H.toDigests (CallsAre.digests_is hH)).2.1 z v (by rw [alloc.vec.Vec.length]; omega) e1) fun d hd => ?_
  rw [hd, e, e2, nodesOf, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
  refine congrArg (H.root · _) ?_
  rw [Session.headBytes, ← d2, ← d7, bytesOf_dig, bytesOf_dig, setOfPoints, setOfPoints, ← numbers, ← numbers, ← d3, ← d5, packF, ← d6,
    ← dig_inj d1]
  rfl

theorem show_step  (w : World H st π id signer m r) (hl : m.last = some .gather)
    (h : Reads H st (dig r.context) 9 r.keys b ps.val x) :
    session.Member.show r st id ps b ⦃ o => Outcome H st π id signer m r x o ⦄ := by
  obtain ⟨vk, hk⟩ := w.keys
  have big := w.big
  have hH := w.calls
  have hp := w.plan
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := setup_sizes w.ok
  have L := pairsLen_le hp
  have R := rows_le hp
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := w.holds
  simp only [hl, number, Nat.reduceLeDiff, Nat.reduceEqDiff, le_refl, reduceIte, false_and, true_and, and_false, and_true, or_self,
    false_or, or_false, true_or, or_true, and_self] at h2 h4 h5 h7 h8 h10 h11 h12 h13 h14 h15 h16 h17 h18
  have n9 : number m.last = 9 := by rw [hl]; rfl
  have dl := w.inv.dealt (by omega)
  have d128 : #(dealers (env H st π) m) ≤ 128 := card_le a1 (dom_sub _)
  have m128 : #(missing (env H st π) m) ≤ 128 := card_le a1 missing_sub
  have l128 : #(dom (p := model st) () m.files) ≤ 128 := card_le a1 (dom_sub _)
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (show m.coin.isSome by rw [w.inv.coin, n9]; rfl)
  generalize hD : dealers (env H st π) m = D at *
  have E := entriesLen_le hp d128
  obtain ⟨w1, w2, w3⟩ := columnsOf_spec st.f.val (entriesLen st #D)
  rw [← width] at w1 w2 w3
  have en : next H st π m x = (decode st (width st #D) fun j => (x j).bind fun y => unpackF y.body (width st #D)).bind fun V =>
      let t := _root_.Seed.Session.tableOf (planOf H st π m) (env H st π) m g
        (unflat st D fun l c => (V (-((l.val : F) + 1))).getD c.val 0)
      _root_.Seed.Session.plain { m with last := some .show, table := some t } (.sid ()) (.show ((planOf H st π m).root t)) := by
    obtain ⟨P, c1, c2⟩ : ∃ P, next H st π m x = (decCol st D P).bind (fun W =>
        let t := _root_.Seed.Session.tableOf (planOf H st π m) (env H st π) m g (unflat st D fun l => W (-((l.val : F) + 1)))
        _root_.Seed.Session.plain { m with last := some .show, table := some t } (.sid ()) (.show ((planOf H st π m).root t))) ∧
        ∀ j, P j = (((x j).map (·.body)).bind (unpackF · (width st #D))).map (columns st) := by
      unfold next _root_.Seed.Session.round
      rw [hl, ← hD]
      refine ⟨_, congrArg (Option.bind _) (funext fun W => congrArg (Option.bind · _) hg), fun j => ?_⟩
      unfold inboxOf bodyOf
      cases x j with
      | none => rfl
      | some y => simp only [hl, Option.bind_some, Option.map_some]
    rw [c1, decCol, Option.bind_map, show (fun h => _) = _ from funext fun j => by
      rw [c2, keep_columns (by omega), Option.bind_map]]
    rfl
  obtain ⟨hd, e3, e4⟩ := Option.map_eq_some_iff.1 h14
  simp only [headOf, Prod.mk.injEq, hg, Option.map_some, Option.getD_some] at e4
  obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := e4
  have ld : hd.dealers.val.length = #D := by rw [← numbers_length, ← d3, words, Rust.nats_length]
  have lm : hd.missing.val.length = #(missing (env H st π) m) := by rw [← numbers_length, ← d4, words, Rust.nats_length]
  have lh : hd.helpers.val.length = #(dom (p := model st) () m.files) := by rw [← numbers_length, ← d5, words, Rust.nats_length]
  unfold session.Member.show
  rw [e3]
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind (entries_len_is w.ok hd (by omega) (by omega) big) ?_; rintro len hlen
  rw [ld] at hlen
  (try dsimp only); refine spec_bind (spreading.1 st.f len (by omega)) ?_; rintro wd hwd
  rw [hlen, ← width] at hwd
  (try dsimp only); refine spec_bind (of_bodies_is h a1 wd (by unfold packedLen; omega)) ?_; rintro p hp'
  rw [hwd] at hp'
  (try dsimp only); refine spec_bind (list_is hp' a3 len (by omega)) ?_; rintro o ho
  cases hV : decode st (width st #D) fun j => (x j).bind fun y => unpackF y.body (width st #D) with
  | none =>
    rw [hV] at ho en
    obtain rfl := Option.map_eq_none_iff.1 ho
    have := outcome_none (id := id) (signer := signer) (r := r) en
    rw [refusal, n9] at this
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    exact ret this
  | some V =>
  rw [hV] at ho en
  obtain ⟨list, rfl, il⟩ := Option.map_eq_some_iff.1 ho
  obtain ⟨t, ht⟩ : ∃ t, t = _root_.Seed.Session.tableOf (planOf H st π m) (env H st π) m g
    (unflat st D fun l c => (V (-((l.val : F) + 1))).getD c.val 0) := ⟨_, rfl⟩
  simp only [Option.bind_some, ← ht] at en
  have lV := decode_length hV
  have lall : ((List.range (st.f.val + 1)).flatMap fun k : ℕ => V (-((k : F) + 1))).length = width st #D * (st.f.val + 1) := by
    rw [flatMap_const _ _ _ fun _ _ => lV _, List.length_range]
  rw [Nat.mul_comm] at w2
  obtain ⟨l, hl'⟩ : ∃ l, l = ((List.range (st.f.val + 1)).flatMap fun k : ℕ => V (-((k : F) + 1))).take len.val := ⟨_, rfl⟩
  have ll : l.length = entriesLen st #D := by rw [hl', List.length_take, lall]; omega
  replace il : Is list.val l := hl' ▸ il
  have td : t.dealers = D := by rw [ht, ← hD]; rfl
  have tm : others t = missing (env H st π) m := by rw [ht, others_tableOf]
  have tl : t.listed = dom (p := model st) () m.files := by rw [ht]; rfl
  have val : ∀ a < entriesLen st #D, (List.ofFn fun c : Columns st => (V (-(((Fin.ofNat (st.f.val + 1) (a / width st #D)).val : F) + 1))).getD
      c.val 0).getD (a % width st #D) 0 = l.getD a 0 := fun a ha => by
    have pos : 0 < width st #D := Nat.pos_of_ne_zero fun c => by rw [c] at w2; omega
    have q1 := Nat.mod_lt a pos
    have q2 : a / width st #D < st.f.val + 1 := Nat.div_lt_of_lt_mul (by omega)
    have := width_le (st := st) (nd := #D) (by omega)
    obtain ⟨Q, q⟩ := flatMap_drop (fun k : ℕ => V (-((k : F) + 1))) _root_.id (width st #D * ·) _ rfl
      (fun k _ => by rw [lV, Nat.mul_succ]) q2 []
    rw [List.map_id, List.append_nil] at q
    rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; omega), List.getElem_ofFn, hl', List.getD_eq_getElem?_getD (l := List.take ..),
      List.getElem?_take_of_lt (by omega), ← List.getD_eq_getElem?_getD, Fin.val_ofNat, Nat.mod_eq_of_lt q2]
    conv_rhs => rw [← Nat.div_add_mod a (width st #D), ← getD_drop, q, List.getD_append _ _ _ _ (by rw [lV]; exact q1)]
    rfl
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  obtain ⟨v0, ev, ev'⟩ := spec_imp_exists (heads.1 hd
    (fun j hj => by have := numbers_range a1 (hD ▸ dom_sub _ : D ⊆ _) _ (d3 ▸ List.mem_map_of_mem hj : j.val ∈ _); omega)
    (fun j hj => by have := numbers_range a1 (dom_sub m.files) _ (d5 ▸ List.mem_map_of_mem hj : j.val ∈ _); omega) (Is.small d6)
    (by rw [alloc.vec.Vec.length, Is.len d6, coin_length]; norm_num))
  obtain ⟨d0, ed, ed'⟩ := spec_imp_exists (Trees.head_id_spec (CallsAre.digests_is hH) hd v0 ev)
  (try dsimp only); refine spec_bind (rows_is' w.ok big _ hd list.slice t il ⟨hp, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac⟩ ed (td ▸ ld) (tm ▸ lm)
    (tl ▸ lh) (td ▸ ll) (G := fun v => (rising (missing (env H st π) m)).flatMap fun j =>
      (rising (dom (p := model st) () m.files)).flatMap fun i =>
        padList ((((m.files i).bind (· j)).map (·.2)).getD 0 v).1 ++ List.ofFn (n := 21) ((fun l => m.shown i (v, j, l)) -
          tag g ((((m.files i).bind (· j)).map (·.2)).getD 0 v))) (fun v => by
      have s1 := rowStart_succ hp #D v.val
      have s2 : rowStart st #D (v.val + 1) ≤ entriesLen st #D :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (row_lt hp v)) (Nat.mul_le_mul_right _ (padAt_mono hp (row_lt hp v)))
      rw [leafList, tm, tl, td]
      refine congrArg₂ _ ?_ (List.flatMap_congr fun j _ => List.flatMap_congr fun i hi => ?_)
      · rw [ht, ← ofFn_getD _ _ _ (by omega), ofFn_range fun i => l.getD (rowStart st #D v.val + i) 0]
        simp only [_root_.Seed.Session.tableOf, if_true]
        refine (own_entries dl _ v).trans ?_
        exact List.map_congr_left fun i hi => val (rowStart st #D v.val + i) (by have := List.mem_range.1 hi; omega)
      · have : i ≠ 0 := fun c => by simpa [c] using (mem_committee a1).1 (mem_dom.1 (mem_rising.1 hi)).1
        rw [vals_append, vals_pad, vals_mask, ht]
        simp only [_root_.Seed.Session.tableOf, if_neg this]
        cases (m.files i).bind (· j) <;> rfl)
    fun u leaf lo v hu h1 h2 => helped_is hp big _ hd u leaf v hu m128 l128 lh d6 (by
      rw [Are, List.map_flatMap]; simpa only [List.map_map, Function.comp_def] using h16)
      (by rw [Are, List.map_map]; exact h17) h1 h2) ?_; rintro o ⟨rws, rfl, hr0, hr⟩
  have lr := congrArg List.length hr
  simp only [List.length_map, rows_length hp] at lr
  have pk : ∀ rw ∈ rws.val, ∃ v : Rows st, rw.u.val = v.val + 1 ∧ Is rw.values.val (leafList t v) := fun rw h => by
    obtain ⟨v, -, e⟩ := List.mem_map.1 (hr ▸ List.mem_map_of_mem h : (rw.u.val, words rw.values) ∈ List.map _ _)
    exact ⟨v, (Prod.mk.inj e).1.symm, (Prod.mk.inj e).2.symm⟩
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind ((tables H.toDigests (CallsAre.digests_is hH)).1 hd r.capsules rws (by scalar_tac) fun rw h => by
    obtain ⟨v, -, e⟩ := pk rw h
    have := pad_le st.plan (v.val + 1)
    have : padLen st.plan (v.val + 1) * (#D - st.t.val) ≤ 226 * 128 := Nat.mul_le_mul ‹_› (by omega)
    have : (padLen st.plan (v.val + 1) + 21) * #(missing (env H st π) m) * #(dom (p := model st) () m.files) ≤ 247 * 128 * 128 :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) m128) l128
    exact ⟨e.red, by rw [alloc.vec.Vec.length, e.len, leaf_length hp, td, tm, tl, packedLen]; omega⟩) ?_; rintro tb ⟨t1, t2, t3, t4⟩
  have ti : TableIs H t tb := by
    refine ⟨?_, ⟨by rw [t2, h15, ht]; rfl, fun x hx => by rw [hr0 x (t3 ▸ hx), ed', ev', t1]⟩, t3 ▸ hr, t4.trans (congrArg _ ?_)⟩
    · rw [t1, headOf, d1, d2, d3, d4, d5, d6, d7, td, tm, tl, ht]; rfl
    · have := congrArg (List.map fun y : ℕ × List ℕ => H.leaf (dig hd.run) (y.1 % 2 ^ 32) (pack12 y.2)) hr
      rw [List.map_map, List.map_map] at this
      refine this.trans (List.map_congr_left fun v _ => ?_)
      have := row_lt hp v
      rw [Function.comp, Nat.mod_eq_of_lt (by omega), d2, ht]; rfl
  (try dsimp only); refine spec_bind (root_is hH w.ok #(dealers (env H st π) m) ti (td ▸ hD ▸ dom_sub _) (tl ▸ dom_sub _)) ?_; rintro rt hrt
  refine spec_mono (w.say en _ .Show st.sid _ rfl rfl (by simp) rfl rfl (by rw [to_slice_val, ← bytesOf_dig, hrt]; rfl) rfl
    (by simp)) fun o ⟨b1, b2⟩ => b2 _ ?_
  rw [b1]
  unfold Holds
  simp only [number, Nat.reduceLeDiff, Nat.reduceEqDiff, le_refl, reduceIte, false_and, true_and, and_false, and_true, or_self,
    false_or, or_false, true_or, or_true, and_self]
  refine ⟨h1, rfl, rfl, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, rfl, rfl, rfl, rfl, ?_, tb, rfl, ti⟩
  split_ifs at h18 ⊢
  · obtain ⟨y, e, q⟩ := h18
    exact ⟨y, e, q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, by rw [q.2.2.2.2.2, n9]; rfl⟩
  · exact h18

end Refine.Seed.Session.Proof
