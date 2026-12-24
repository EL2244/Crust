import Refine.Seed.Proof.Session.Spread

/-! # The step that shows the tags and gathers the columns -/

namespace Refine.Seed.Session.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Session Classical
open Finset Refine.Seed.Proof Rust Result ControlFlow
open _root_.Seed (through hankel)
open _root_.Seed.Session (Member Point Pairs dom members dealers missing nodes runOf)
attribute [local irreducible] rising List.ofFn

open _root_.Seed.Session (echoCtx Shown)

theorem shownList_from {st : setup.Setup} (hp : PlanOk st.plan) (M : Finset F) {l : List F}
    (hl : l.length = 21 * rowsOf st.plan * #M) : shownList M (shownFrom st M l) = l := by
  have := (flatMap_slices l (21 * ·) (fun _ => 21) (#M * rowsOf st.plan) fun _ _ => Nat.mul_succ ..).1
  rw [Nat.mul_zero, List.drop_zero, Nat.sub_zero, List.take_of_length_le (by rw [hl]; ring_nf; exact le_rfl)] at this
  refine Eq.trans ?_ this
  have e := range_mul #M (rowsOf st.plan) fun j k => (l.drop (21 * (j * rowsOf st.plan + k))).take 21
  simp only [Nat.div_add_mod'] at e
  rw [e, ← rising_length, ← flatMap_idx (rising_rises M).nodup, shownList]
  refine List.flatMap_congr fun j hj => ?_
  rw [rows_eq hp, List.flatMap_map]
  refine List.flatMap_congr fun k hk => ?_
  have hk := List.mem_range.1 hk
  have lt := List.idxOf_lt_length_of_mem hj
  rw [rising_length] at lt
  have := Nat.mul_le_mul_right (rowsOf st.plan) (Nat.succ_le_of_lt lt)
  rw [← ofFn_getD _ _ _ (by rw [hl]; nlinarith)]
  exact congrArg List.ofFn (funext fun i => by simp only [shownFrom, if_pos (mem_rising.1 hj), rowAt_val hp hk])

variable [varve.Ext] {H : Calls} {st : setup.Setup} {π : Process} {id : setup.Identity} {signer : ext.SigningKey}
  {m : Member (model st) (types st)} {r : session.Member} {x : F → Option Log.Message} {b : Slice U8} {ps : Slice log.Post}
set_option maxHeartbeats 600000 in
theorem gather_step  (w : World H st π id signer m r) (hl : m.last = some .spread)
    (h : Reads H st (dig r.context) 8 r.keys b ps.val x) :
    session.Member.gather r st id ps b ⦃ o => Fits H π.me x → Outcome H st π id signer m r x o ⦄ := by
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
  have n8 : number m.last = 8 := by rw [hl]; rfl
  have hW := width21
  have dl := w.inv.dealt (by omega)
  have d128 : #(dealers (env H st π) m) ≤ 128 := card_le a1 (dom_sub _)
  have m128 : #(missing (env H st π) m) ≤ 128 := card_le a1 missing_sub
  have h3' : dig r.context = echoCtx (planOf H st π m) (env H st π) m := by rw [h3, _root_.Seed.Session.context, hl]; rfl
  obtain ⟨P1, P2, c1, c2, c3, c4⟩ : ∃ P1 P2,
      let out (W : F → Shown (model st)) := _root_.Seed.Session.plain { m with last := some .gather, shown := W }
        (.echoed (echoCtx (planOf H st π m) (env H st π) m)) (.gather ((decCol st (dealers (env H st π) m) P2).map (· 0)))
      (missing (env H st π) m = ∅ → next H st π m x = out 0) ∧
      (missing (env H st π) m ≠ ∅ → next H st π m x = (decShown st (missing (env H st π) m) P1).bind out) ∧
      (missing (env H st π) m ≠ ∅ → ∀ j, ((P1 j).filter fun y => ∀ i, i.2.1 ∉ missing (env H st π) m → y i = 0).map
        (shownList (missing (env H st π) m)) = (x j).bind fun y => unpackF y.body (21 * rowsOf st.plan * #(missing (env H st π) m))) ∧
      (Fits H π.me x → ∀ j, P2 j = (((x j).bind (·.part)).bind (unpackF · (width st #(dealers (env H st π) m)))).map (columns st)) := by
    unfold next _root_.Seed.Session.round
    rw [hl]
    refine ⟨_, _, fun c => congrArg (Option.bind · _) (if_pos c), fun c => congrArg (Option.bind · _) (if_neg c), fun c j => ?_,
      fun fit j => ?_⟩
    · unfold inboxOf bodyOf
      cases x j with
      | none => rfl
      | some y =>
        simp only [hl, Option.bind_some]
        have pos := Nat.mul_pos (Nat.mul_pos (show 0 < 21 by omega) (rows_pos hp)) (card_pos.2 (nonempty_iff_ne_empty.2 c))
        cases e : unpackF y.body (21 * rowsOf st.plan * #(missing (env H st π) m)) with
        | none =>
          split_ifs
          · rfl
          · refine congrArg (Option.map _) ((Option.filter_some ..).trans (if_neg fun a => ?_))
            have := of_decide_eq_true a (0, 0, (0 : Fin 21)) fun k => by simpa using (mem_committee a1).1 (missing_sub k)
            exact one_ne_zero this
        | some l =>
          obtain ⟨u1, u2, -⟩ := unpackF_some e
          rw [if_neg fun a => by rw [a.2, List.length_nil, packedLen] at u1; omega]
          refine (congrArg (Option.map _) ((Option.filter_some ..).trans (if_pos ?_))).trans ?_
          · exact @decide_eq_true _ (_) fun i hi => if_neg hi
          · exact congrArg some (shownList_from hp _ u2)
    · unfold inboxOf bodyOf
      cases ex : x j with
      | none => rfl
      | some y =>
        simp only [hl, Option.bind_some]
        have ft := fit j y ex
        split_ifs with c
        · cases ep : y.part with
          | none => rfl
          | some z => have := ft z ep; rw [c.1] at this; cases this
        · cases ep : y.part with
          | none => rfl
          | some z =>
            cases e : unpackF z (width st #(dealers (env H st π) m)) with
            | none => simp only [Option.bind_some, e]; rfl
            | some l =>
              obtain ⟨-, u2, u3⟩ := unpackF_some e
              obtain ⟨p, -, -, rfl⟩ := (h.inbox _ _).1 ex
              obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.1 ep
              simp only [Option.bind_some, e, Option.map_some]
              refine (Option.filter_some ..).trans (if_pos (@decide_eq_true _ (_) ?_))
              obtain ⟨m1, m2, m3⟩ := w.me
              show H.part (packF _) = digestsOf H st _ π.me
              rw [take_columns (by omega) u2, u3 (span_lt _ _), digestsOf, if_pos ((mem_parties a1).2 ((mem_committee a1).2 (by
                rw [w.me_val]; omega))), w.me_val, List.getD_eq_getElem?_getD, ft _ ep]; rfl
  obtain ⟨hd, e3, e4⟩ := Option.map_eq_some_iff.1 h14
  simp only [headOf, Prod.mk.injEq] at e4
  obtain ⟨-, -, d3, d4, d5, -, -⟩ := e4
  have ld : hd.dealers.val.length = #(dealers (env H st π) m) := by rw [← numbers_length, ← d3, words, Rust.nats_length]
  have lm : hd.missing.val.length = #(missing (env H st π) m) := by rw [← numbers_length, ← d4, words, Rust.nats_length]
  have fin : ∀ (sh : alloc.vec.Vec (alloc.vec.Vec U16)) (W : F → Shown (model st)), next H st π m x =
      _root_.Seed.Session.plain { m with last := some .gather, shown := W } (.echoed (echoCtx (planOf H st π m) (env H st π) m))
        (.gather ((decCol st (dealers (env H st π) m) P2).map (· 0))) →
      sh.val.map words = (rising (dom (p := model st) () m.files)).map
        (fun j => residues (shownList (missing (env H st π) m) (W j))) →
      (do let i ← session.entries_len st hd
          let width ← open.columns st.f i
          let p ← open.Points.of_parts ps b width
          let i1 ← 2#usize * st.f
          let i2 ← i1 + 1#usize
          let o1 ← open.Points.open p st.f i2
          let body ← match o1 with
            | none => ok (alloc.vec.Vec.new U8)
            | some values => open.packed values.slice
          let (reply, self1) ← session.Member.post { r with shown := sh } id .Gather r.context body.slice (Std.Array.empty _).to_slice
          ok (reply, { self1 with signer := none })) ⦃ o => Fits H π.me x → Outcome H st π id signer m r x o ⦄ := by
    intro sh W en hsh
    (try dsimp only); refine spec_bind (entries_len_is w.ok hd (by omega) (by omega) big) ?_; rintro i hi
    (try dsimp only); refine spec_bind (spreading.1 st.f i (by omega)) ?_; rintro wd hwd
    rw [hi, ld, ← width] at hwd
    have := entriesLen_le hp d128
    have wl : width st #(dealers (env H st π) m) ≤ 2 ^ 36 := ((columnsOf_spec ..).1).trans (by omega)
    (try dsimp only); refine spec_bind (of_parts_is h a1 wd (by unfold packedLen; omega)) ?_; rintro p hp'
    rw [hwd] at hp'
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    (try dsimp only); refine spec_bind (open_is hp' a3 i2 (by omega)) ?_; rintro o ho
    refine spec_bind (Pₘ := fun body : alloc.vec.Vec U8 => body.val.length ≤ 2 ^ 50 ∧ (Fits H π.me x → nats body.val =
      sliceBytes #(dealers (env H st π) m) ((decCol st (dealers (env H st π) m) P2).map (· 0)))) ?_ ?_
    · have ec : Fits H π.me x → decCol st (dealers (env H st π) m) P2 = (decode st (width st #(dealers (env H st π) m))
          fun j => (x j).bind fun y => y.part.bind (unpackF · (width st #(dealers (env H st π) m)))).map
            fun W x c => (W x).getD c.val 0 := fun fit => by
        rw [decCol]
        congr 2
        funext j
        rw [c4 fit, keep_columns (by omega), Option.bind_assoc]
      cases o with
      | none => exact ret ⟨by simp, fun fit => by rw [ec fit, Option.map_eq_none_iff.1 ho.symm]; rfl⟩
      | some v =>
        obtain ⟨V, e1, e2⟩ := Option.map_eq_some_iff.1 ho.symm
        have lv := decode_length e1 0
        refine spec_mono (packed_is v.slice e2.symm (by unfold packedLen; omega)) fun body hb => ⟨by
          rw [← Rust.nats_length, hb, packF_length, packedLen]; omega, fun fit => ?_⟩
        rw [ec fit, e1, hb]
        exact congrArg packF (take_columns (by omega) lv).symm
    rintro body ⟨b1, b2⟩
    by_cases fit : Fits H π.me x
    · (try dsimp only); refine spec_bind (w.say en _ .Gather r.context body.slice rfl rfl (fun _ _ => by rw [h8, hk]; rfl) rfl h3' (b2 fit) rfl b1) ?_; rintro ⟨rep, r1⟩ ⟨c1, c2⟩
      refine ret fun _ => c2 _ ?_
      dsimp only at c1 ⊢
      subst c1
      unfold Holds
      simp only [number, Nat.reduceLeDiff, Nat.reduceEqDiff, le_refl, reduceIte, false_and, true_and, and_false, and_true, or_self,
    false_or, or_false, true_or, or_true, and_self]
      refine ⟨h1, rfl, h3', h4, h5, h6, h7, h9, h10, h11, h12, h13, h14, h15, h16, hsh, ?_, h19⟩
      split_ifs at h18 ⊢
      · obtain ⟨y, e, q⟩ := h18
        exact ⟨y, e, q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, by rw [q.2.2.2.2.2, n8]; rfl⟩
      · exact h18
    · (try dsimp only); refine spec_bind (post_spec hH w.laws big _ id .Gather r.context body.slice _ signer w.signing.1 w.signing.2 (by
        have : r.hedge.owner.val = π.me := congrArg (·.2.1) h6.1
        have := w.me; show r.hedge.owner.val < _; omega) (fun _ _ => by rw [h8, hk]; rfl) b1 (by rw [no_parts]; simp)
        (by rw [no_parts]; simp)) ?_; rintro ⟨rep, r1⟩ -
      exact ret fun a => absurd a fit
  unfold session.Member.gather
  rw [e3]
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  rw [← e3]
  split
  · rename_i c
    have c : missing (env H st π) m = ∅ := card_eq_zero.1 (by rw [← lm, List.isEmpty_iff.1 c]; rfl)
    exact fin r.shown 0 (c1 c) (by rw [h17, w.inv.unfiled (.inr c), show dom (p := model st) () _ = ∅ by simp [dom], rising_empty]; rfl)
  rename_i c
  have c : missing (env H st π) m ≠ ∅ := fun a => c (by rw [a] at lm; simpa using lm)
  (try dsimp only); refine spec_bind (rows_call hp) ?_; rintro i hi
  step as ⟨i1, hi1⟩
  have : 21 * rowsOf st.plan * #(missing (env H st π) m) ≤ 21 * 2 ^ 21 * 128 := Nat.mul_le_mul (by omega) m128
  have e1 : i1.val * hd.missing.len.val = 21 * rowsOf st.plan * #(missing (env H st π) m) := by rw [hi1, hW, hi, vec_len_val, lm]
  step as ⟨len, hlen⟩
  rw [e1] at hlen
  (try dsimp only); refine spec_bind (of_bodies_is h a1 len (by unfold packedLen; omega)) ?_; rintro p hp'
  rw [hlen] at hp'
  (try dsimp only); refine spec_bind (show_is hp' a3 hd.helpers.slice) ?_; rintro o ho
  have en := c2 c
  rw [decShown, funext (c3 c)] at en
  cases hV : decode st (21 * rowsOf st.plan * #(missing (env H st π) m)) fun j => (x j).bind fun y =>
    unpackF y.body (21 * rowsOf st.plan * #(missing (env H st π) m)) with
  | none =>
    rw [hV] at ho en
    obtain rfl := Option.map_eq_none_iff.1 ho
    have := outcome_none (id := id) (signer := signer) (r := r) en
    rw [refusal, n8] at this
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    exact ret fun _ => this
  | some V =>
    rw [hV] at ho en
    obtain ⟨sh, rfl, hs⟩ := Option.map_eq_some_iff.1 ho
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    refine fin sh _ en (hs.trans ?_)
    rw [← (Is.of_numbers d5).eq, fvs, List.map_map]
    exact List.map_congr_left fun y _ => congrArg residues (shownList_from hp _ (decode_length hV _)).symm

end Refine.Seed.Session.Proof
