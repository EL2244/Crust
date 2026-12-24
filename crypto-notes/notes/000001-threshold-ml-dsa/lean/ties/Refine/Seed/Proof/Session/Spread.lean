import Refine.Seed.Proof.Session.Decode

/-! # The step that opens the coin and spreads the entries -/

namespace Refine.Seed.Session.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Session Classical
open Finset Refine.Seed.Proof Rust Result ControlFlow
open _root_.Seed (through hankel)
open _root_.Seed.Session (Member Point Pairs dom members dealers missing nodes runOf)
attribute [local irreducible] rising List.ofFn

open _root_.Seed.Session (share column Whole echoCtx tag Entries Shown entries slices shownOf)

variable {st : setup.Setup}

theorem vals_entry (M : Finset F) (E : Entries (model st)) : vals (entryAxes st M) E = (rows st).flatMap fun v =>
    (rising M).flatMap (fun j => List.ofFn (n := 21) (E v j).2) ++ ((rising M).drop st.t.val).flatMap fun j => padList (E v j).1 := by
  rw [entryAxes, vals_flatMap]
  simp only [vals_append, vals_flatMap, vals_comp, vals_pad, vals_mask]; rfl

theorem flatMap_const {α β : Type} (l : List α) (g : α → List β) (n : ℕ) (h : ∀ a ∈ l, (g a).length = n) :
    (l.flatMap g).length = n * l.length := by
  rw [List.length_flatMap, List.map_congr_left h, List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_comm]

/-- Where row v begins among the entries of nd dealers. -/
def rowStart (st : setup.Setup) (nd k : ℕ) : ℕ := 21 * nd * k + padAt st.plan (k + 1) * (nd - st.t.val)

theorem rowStart_succ (hp : PlanOk st.plan) (nd k : ℕ) :
    rowStart st nd (k + 1) = rowStart st nd k + (21 * nd + padLen st.plan (k + 1) * (nd - st.t.val)) := by
  rw [rowStart, rowStart, padAt_succ hp]; ring

theorem entry_length (hp : PlanOk st.plan) (M : Finset F) (E : Entries (model st)) :
    (vals (entryAxes st M) E).length = entriesLen st #M := by
  rw [vals_entry, rows_eq hp]
  refine flatMap_length _ _ (rowStart st #M) _ (by simp [rowStart, padAt_one hp]) fun k hk => ?_
  rw [rowStart_succ hp, List.length_append, flatMap_const _ _ 21 fun _ _ => tag_length _,
    flatMap_const _ _ _ fun _ _ => pad_length .., List.length_drop, rising_length, rowAt_val hp hk]

theorem pads_sub (hp : PlanOk st.plan) (a : Pairs (model st)) (y : (model st).Row) :
    List.zipWith (· - ·) ((pairsList a).take (padAt st.plan (rowsOf st.plan + 1))) (rowList y) = padsList (a - y.1) := by
  have e : ∀ z : Pairs (model st), padsList z = (pairsList z).take (padAt st.plan (rowsOf st.plan + 1)) := fun z => by
    rw [pairsList_eq, List.take_left' (pads_length hp z)]
  have := pairsLen_eq st
  rw [e, pairsList, pairsList, vals_sub, List.take_zipWith, ← pairsList, ← pairsList, rowList_eq,
    ← List.take_append_drop (padAt st.plan (rowsOf st.plan + 1)) (pairsList y.1), List.append_assoc,
    ← List.append_nil ((pairsList a).take _), List.zipWith_append (by simp [pairs_length hp]), List.take_append_drop]
  simp

theorem entries_len_is (hs : SetupOk st) (hd : table.Head) (h1 : st.t.val ≤ hd.dealers.val.length)
    (h2 : hd.dealers.val.length ≤ 128) (big : 2 ^ 63 ≤ Usize.max) :
    session.entries_len st hd ⦃ r => r.val = entriesLen st hd.dealers.val.length ⦄ := by
  have hp := hs.2.2.2.2
  have hW := width21
  have R := rows_le hp
  have := entriesLen_le hp h2
  unfold entriesLen at *
  unfold session.entries_len
  step as ⟨i1, e1⟩
  have e1 : i1.val = 21 * hd.dealers.val.length := by rw [e1, hW]; simp
  (try dsimp only); refine spec_bind (rows_call hp) ?_; rintro i2 e2
  step as ⟨i3, e3⟩
  (try dsimp only); refine spec_bind (rows_call hp) ?_; rintro i4 e4
  step as ⟨i5, e5⟩
  (try dsimp only); refine spec_bind (pad_at_call hp i5 (by omega) (by omega)) ?_; rintro i6 e6
  step as ⟨i8, e8⟩
  have e8 : i8.val = hd.dealers.val.length - st.t.val := by rw [e8]; simp
  rw [e5, e4] at e6
  step as ⟨i9, e9⟩
  rw [e6, e8] at e9
  rw [e1, e2] at e3
  step as ⟨i, e⟩
  omega

section
variable (hs : SetupOk st) (big : 2 ^ 63 ≤ Usize.max) (r : session.Member) (hd : table.Head) {D : Finset F} {Y : F → (model st).Row}
  (h1 : words hd.dealers = numbers D) (h2 : Are r.shares.val ((rising D).map fun i => rowList (Y i))) (h3 : st.t.val ≤ #D)
  (h4 : #D ≤ 128) {g : (model st).Coin} (hc : Is hd.coin.val (List.ofFn (n := 246) g))

include hs h1 h2 h3 h4 in
theorem offsets_is : session.Member.offsets r st hd ⦃ z => z.val.map (words ·.val) = ((rising D).drop st.t.val).map fun j =>
    residues (padsList (through (low st.t.val D) (fun i => (Y i).1) j - (Y j).1)) ⦄ := by
  have big := usize_big
  have hp := hs.2.2.2.2
  have R := rows_le hp
  have E := pairsLen_eq st
  have i0 := Is.of_numbers h1
  have l := i0.len
  have l2 := h2.len
  rw [List.length_map] at l2
  rw [rising_length] at l l2
  unfold session.Member.offsets session.Member.offsets_loop
  (try dsimp only); refine spec_bind (rows_call hp) ?_; rintro i hi
  step as ⟨i1, hi1⟩
  (try dsimp only); refine spec_bind (pad_at_call hp i1 (by omega) (by omega)) ?_; rintro pads hpads
  rw [hi1, hi] at hpads
  refine index_loop _ (fun k (z : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec U16))) => st.t.val ≤ k ∧
    z.val.map (words ·.val) = (((rising D).drop st.t.val).take (k - st.t.val)).map fun j =>
      residues (padsList (through (low st.t.val D) (fun i => (Y i).1) j - (Y j).1))) _ _ _ _ (by simp; omega)
    ⟨le_rfl, by simp⟩ ?_ ?_
  · rintro k it it' z hk e ⟨a1, a2⟩
    have hk : k.val < #D := by simpa [l] using hk
    have lz := congrArg List.length a2
    simp only [List.length_map, List.length_take] at lz
    have kr : k.val < (rising D).length := by rwa [rising_length]
    unfold session.Member.offsets_loop.body
    simp only [e]
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    step as ⟨j, hj⟩
    have ej : fv j = (rising D)[k.val] := by
      rw [← List.getD_eq_getElem _ 0, ← i0.getD, getElem!_pos hd.dealers.val _ (by omega), hj]
    (try dsimp only); refine spec_bind (column_is hs r hd j pads h1 h2 h3 (by omega)) ?_; rintro col hcol
    step as ⟨y, hy⟩
    have iy := h2.at k.val (by omega)
    rw [List.getElem_map, ← hy] at iy
    (try dsimp only); refine spec_bind (sub_is col.val.slice y.slice hcol iy (by
      rw [List.length_take, row_length hp, pairs_length hp, dealtLen]; omega)) ?_; rintro s hs'
    rw [hpads, pads_sub hp, ej] at hs'
    step as ⟨z1, e1⟩
    refine ⟨_, rfl, by omega, ?_⟩
    rw [e1, show k.val + 1 - st.t.val = k.val - st.t.val + 1 by omega, take_succ _ (by simp; omega), List.map_append,
      List.map_append, a2]
    simp only [List.getElem_drop, show st.t.val + (k.val - st.t.val) = k.val by omega, List.map_singleton]
    exact congrArg (_ ++ [·]) hs'
  · rintro it it' z e ⟨-, a⟩
    unfold session.Member.offsets_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [rising_length, l])] at a⟩

include hs big h1 h2 h3 h4 hc in
theorem entries_is : session.Member.entries r st hd ⦃ z => Is z.val.val ((rows st).flatMap fun v =>
    (rising D).flatMap (fun j => List.ofFn (n := 21) (tag g ((Y j).1 v))) ++ ((rising D).drop st.t.val).flatMap fun j =>
      padList ((through (low st.t.val D) (fun i => (Y i).1) j - (Y j).1) v).1) ⦄ := by
  have hp := hs.2.2.2.2
  have R := rows_le hp
  have l := (Is.of_numbers h1).len
  have l2 := h2.len
  rw [List.length_map] at l2
  have lr := rising_length D
  have tot := entry_length hp D fun v j => (((through (low st.t.val D) (fun i => (Y i).1) j - (Y j).1) v).1, tag g ((Y j).1 v))
  rw [vals_entry] at tot
  have := entriesLen_le hp h4
  unfold session.Member.entries session.Member.entries_loop
  (try dsimp only); refine spec_bind (offsets_is hs r hd h1 h2 h3 h4) ?_; rintro off hoff
  have lo := congrArg List.length hoff
  simp only [List.length_map] at lo
  (try dsimp only); refine spec_bind (entries_len_is hs hd (by omega) (by omega) big) ?_; rintro n -
  (try dsimp only); refine spec_bind (rows_call hp) ?_; rintro i hi
  step as ⟨i1, hi1⟩
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (append_loop _ _ _ _ _ (by rw [rows_length hp]; scalar_tac) _ Is.nil ?_ ?_) fun z hz => ret hz
  · intro u it it' v lv hk k1 e hv c
    have hu : u.val = ((rows st)[u.val - (1#usize : Usize).val]).val + 1 := rows_at hp k1 hk
    generalize (rows st)[u.val - (1#usize : Usize).val] = w at *
    have wl := row_lt hp w
    dsimp only at tot
    rw [tot, List.length_append, List.length_nil] at c
    unfold session.Member.entries_loop.body session.Member.entries_at session.Member.entries_at_loop0
      session.Member.entries_at_loop1
    simp only [e]
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    simp only [bind_assoc]
    refine spec_bind (append_loop (rising D) (fun j => List.ofFn (n := 21) (tag g ((Y j).1 w))) _ _ _ (by simp; omega) v hv ?_ ?_) ?_
    · intro k it it' v1 lv1 hk _ e hv1 c1
      simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero] at hk c1 ⊢
      unfold session.Member.entries_at_loop0.body
      simp only [e]
      simp only [wraps, bind_tc_ok, uncurry_apply_pair]
      step as ⟨y, hy⟩
      have iy := h2.at k.val (by omega)
      rw [List.getElem_map, ← hy, rowList_eq] at iy
      (try dsimp only); refine spec_bind (tag_at_is hp hd.coin.slice y.slice u w hu hc iy) ?_; rintro a ha
      (try dsimp only); refine spec_bind (extend16 v1 _ (by rw [tag_length] at c1; rw [hv1.len]; simp; omega)) ?_; rintro v2 e2
      exact ret ⟨_, rfl, e2 ▸ hv1.append (by rw [to_slice_val]; exact ha)⟩
    · intro it it' v e
      unfold session.Member.entries_at_loop0.body
      simp only [e, bind_tc_ok]
      exact ret rfl
    intro v1 hv1
    refine spec_bind (append_loop ((rising D).drop st.t.val) (fun j =>
      padList ((through (low st.t.val D) (fun i => (Y i).1) j - (Y j).1) w).1) _ _ _ (by simp [lo]) v1 hv1 ?_ ?_)
      fun v2 hv2 => ret ⟨_, rfl, by rwa [List.append_assoc] at hv2⟩
    · intro k it it' v2 lv2 hk _ e hv2 c1
      simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero] at hk c1 ⊢
      unfold session.Member.entries_at_loop1.body
      simp only [e]
      simp only [wraps, bind_tc_ok, uncurry_apply_pair]
      have : k.val < off.slice.val.length := by rw [slice_val]; omega
      step as ⟨z, hz⟩
      have iz := List.getElem_of_eq hoff (i := k.val) (by rw [List.length_map]; omega)
      rw [List.getElem_map, List.getElem_map] at iz
      obtain ⟨p1, p2⟩ := pad_slice hp (w := z.val.val) (Q := []) (by rw [List.append_nil, hz]; exact iz) w
      (try dsimp only); refine spec_bind (pad_at_call hp u k1 (by omega)) ?_; rintro a ha
      have : u.val + 1 ≤ Usize.max := by omega
      step as ⟨u1, hu1⟩
      (try dsimp only); refine spec_bind (pad_at_call hp u1 (by omega) (by omega)) ?_; rintro a1 ha1
      rw [hu1, hu] at ha1
      rw [hu] at ha
      have := padAt_mono hp (Nat.le_succ w.val)
      step as ⟨s, e1, e2⟩
      rw [← ha, ← ha1, ← e1] at p1
      (try dsimp only); refine spec_bind (extend16 v2 s (by rw [List.length_append] at c1; rw [hv2.len, p1.len]; omega)) ?_; rintro v3 e3
      exact ret ⟨_, rfl, e3 ▸ hv2.append p1⟩
    · intro it it' v e
      unfold session.Member.entries_at_loop1.body
      simp only [e, bind_tc_ok]
      exact ret rfl
  · intro it it' v e
    unfold session.Member.entries_loop.body
    simp only [e, bind_tc_ok]
    exact ret rfl

include hs big h1 h2 h3 hc in
theorem missing_tags_is {M : Finset F} (h5 : words hd.missing = numbers M) (h6 : #M ≤ 128) :
    session.Member.missing_tags r st hd ⦃ z => Is z.val ((rising M).flatMap fun j => (rows st).flatMap fun v =>
      List.ofFn (n := 21) (tag g (through (low st.t.val D) (fun i => (Y i).1) j v))) ⦄ := by
  have hp := hs.2.2.2.2
  have R := rows_le hp
  have i0 := Is.of_numbers h5
  have l := i0.len
  have each : ∀ j, ((rows st).flatMap fun v => List.ofFn (n := 21) (tag g (through (low st.t.val D) (fun i => (Y i).1) j v))).length =
      21 * rowsOf st.plan := fun j => by rw [flatMap_const _ _ 21 fun _ _ => tag_length _, rows_length hp]
  unfold session.Member.missing_tags session.Member.missing_tags_loop
  refine append_loop (rising M) _ _ _ _ (by simp; omega) (alloc.vec.Vec.new U16) Is.nil ?_ ?_
  · intro k it it' v lv hk _ e hv c
    simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero] at hk c ⊢
    rw [each, flatMap_const _ _ _ fun j _ => each j, rising_length] at c
    have : 21 * rowsOf st.plan * #M ≤ 21 * 2 ^ 21 * 128 := Nat.mul_le_mul (by omega) h6
    unfold session.Member.missing_tags_loop.body
    simp only [e]
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    step as ⟨j, hj⟩
    have ej : fv j = (rising M)[k.val] := by
      rw [← List.getD_eq_getElem _ 0, ← i0.getD, getElem!_pos hd.missing.val _ (by omega), hj]
    (try dsimp only); refine spec_bind (pairs_len_call hp) ?_; rintro n hn
    (try dsimp only); refine spec_bind (column_is hs r hd j n h1 h2 h3 hn.le) ?_; rintro col hcol
    rw [hn, List.take_of_length_le (pairs_length hp _).le, ej] at hcol
    (try dsimp only); refine spec_bind (tags_is hp hd.coin.slice col.val.slice v hc hcol hv (by simp at c; omega)) ?_; rintro v1 hv1
    exact ret ⟨_, rfl, hv1⟩
  · intro it it' v e
    unfold session.Member.missing_tags_loop.body
    simp only [e, bind_tc_ok]
    exact ret rfl
end

theorem slice_bytes (hp : PlanOk st.plan) {D : Finset F} (hD : #D ≤ 128) (E : Entries (model st)) (j : F) :
    sliceBytes #D (some (∑ l, (_root_.Seed.Dealing.basis st.f.val l).eval j • flat st D E l)) =
      packF (sliceFor st.f.val (vals (entryAxes st D) E) j) := by
  have := width_le (st := st) (nd := #D) (by omega)
  refine congrArg packF (List.ext_getElem (by
    rw [List.length_take, List.length_ofFn, sliceFor, List.length_map, List.length_range, entry_length hp]; exact min_eq_left this) fun c h1 h2 => ?_)
  have hc : c < width st #D := by rw [List.length_take] at h1; omega
  simp only [sliceFor, entry_length hp, List.getElem_take, List.getElem_ofFn, List.getElem_map, List.getElem_range,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, flat, LinearMap.pi_apply, if_pos hc, vals_getD]
  rfl

variable [varve.Ext] {H : Calls} {π : Process} {id : setup.Identity} {signer : ext.SigningKey}
  {m : Member (model st) (types st)} {r : session.Member} {x : F → Option Log.Message} {b : Slice U8} {ps : Slice log.Post}

/-- A post of the machine's body and parts gives the outcome, once the member holds the next state. -/
theorem World.send (w : World H st π id signer m r) {m' y} (en : next H st π m x = some (m', y)) (r' : session.Member)
    (step : session.Step) (ctx : Std.Array U8 48#usize) (body : Slice U8) (parts : Slice (alloc.vec.Vec U8)) (h1 : r'.me = r.me)
    (h2 : r'.hedge = r.hedge) (hs : step ≠ .Join → step ≠ .Show → r'.signer = some signer)
    (h3 : stepNumber (some step) = number m'.last) (h4 : dig ctx = contextOf st y.1) (h5 : nats body.val = bodyBytes H st π m' y.2.1)
    (h6 : parts.val.map octets = partsBytes H st π m' y) (hb : body.val.length ≤ 2 ^ 50) (hp : parts.val.length ≤ 128)
    (hq : ∀ p ∈ parts.val, p.val.length ≤ 2 ^ 50) :
    session.Member.post r' id step ctx body parts ⦃ o => o.2 = { r' with last := some step, context := ctx } ∧
      ∀ r2, Holds H st π m' r2 → Outcome H st π id signer m r x (o.1, r2) ⦄ :=
  spec_mono (w.post m' y r' step ctx body _ h1 h2 hs h3 h4 h5 h6 hb hp hq) fun _ h => ⟨h.1, fun _ k => outcome_some en k h.2⟩

omit [varve.Ext] in
theorem card_le (hn : st.n.val ≤ 128) {M : Finset F} (h : M ⊆ (model st).committee ()) : #M ≤ 128 :=
  (card_le_card h).trans ((card_committee hn).le.trans hn)
omit [varve.Ext] in
theorem missing_sub : missing (env H st π) m ⊆ (model st).committee () := fun j hj => by
  simp only [missing, mem_sdiff] at hj; exact hj.1

theorem spread_step  (w : World H st π id signer m r) (hl : m.last = some .coin)
    (h : Reads H st (dig r.context) 7 r.keys b ps.val x) :
    session.Member.spread r st id ps b ⦃ o => Outcome H st π id signer m r x o ⦄ := by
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
  have n7 : number m.last = 7 := by rw [hl]; rfl
  obtain ⟨s1, s2⟩ := shares_of w (by omega) (by omega)
  have dl := w.inv.dealt (by omega)
  have d128 : #(dealers (env H st π) m) ≤ 128 := card_le a1 (dom_sub _)
  have m128 : #(missing (env H st π) m) ≤ 128 := card_le a1 missing_sub
  have h3' : dig r.context = echoCtx (planOf H st π m) (env H st π) m := by rw [h3, _root_.Seed.Session.context, hl]; rfl
  have en : next H st π m x = (decode st 246 fun j => (x j).bind fun y => unpackF y.body 246).map fun W =>
      let g : (model st).Coin := fun i => (W 0).getD i.val 0
      ({ m with last := some .spread, coin := some g }, .echoed (echoCtx (planOf H st π m) (env H st π) m),
        .spread (if Whole (env H st π) m then some (fun j => (planOf H st π m).slice (slices (planOf H st π m) (env H st π) m g j),
          shownOf (planOf H st π m) (env H st π) m g) else none), fun _ => none,
        if Whole (env H st π) m then slices (planOf H st π m) (env H st π) m g else fun _ => none) := by
    obtain ⟨P, c1, c2⟩ : ∃ P, next H st π m x = (decCoin st P).map (fun W => let g := W 0
        ({ m with last := some .spread, coin := some g }, .echoed (echoCtx (planOf H st π m) (env H st π) m),
        .spread (if Whole (env H st π) m then some (fun j => (planOf H st π m).slice (slices (planOf H st π m) (env H st π) m g j),
          shownOf (planOf H st π m) (env H st π) m g) else none), fun _ => none,
        if Whole (env H st π) m then slices (planOf H st π m) (env H st π) m g else fun _ => none)) ∧
        ∀ j, (P j).map List.ofFn = (x j).bind fun y => unpackF y.body 246 := by
      unfold next _root_.Seed.Session.round
      rw [hl]
      refine ⟨_, rfl, fun j => ?_⟩
      unfold inboxOf bodyOf
      cases x j with
      | none => rfl
      | some y =>
        simp only [hl, Option.bind_some]
        cases e : unpackF y.body 246 with
        | none => rfl
        | some l => exact congrArg some (ofFn_whole (unpackF_some e).2.1)
    rw [c1, decCoin, Option.map_map, funext c2]; rfl
  unfold session.Member.spread
  (try dsimp only); refine spec_bind coin_call ?_; rintro i hi
  (try dsimp only); refine spec_bind (of_bodies_is h a1 i (by unfold packedLen; omega)) ?_; rintro p hp'
  rw [hi] at hp'
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  (try dsimp only); refine spec_bind (open_is hp' a3 i2 (by omega)) ?_; rintro o ho
  cases hW : decode st 246 fun j => (x j).bind fun y => unpackF y.body 246 with
  | none =>
    rw [hW] at ho en
    obtain rfl := Option.map_eq_none_iff.1 ho
    have := outcome_none (id := id) (signer := signer) (r := r) en
    rw [refusal, n7] at this
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    exact ret this
  | some W =>
  rw [hW] at ho en
  obtain ⟨val, rfl, hv⟩ := Option.map_eq_some_iff.1 ho
  obtain ⟨g, hg⟩ : ∃ g : (model st).Coin, g = fun i => (W 0).getD i.val 0 := ⟨_, rfl⟩
  simp only [Option.map_some, ← hg] at en
  have ig : Is val.val (List.ofFn (n := 246) g) := by
    rw [hg]; exact (ofFn_whole (decode_length hW 0)).symm ▸ hv
  obtain ⟨hd, e3, e4⟩ := Option.map_eq_some_iff.1 h14
  simp only [headOf, Prod.mk.injEq] at e4
  obtain ⟨d1, d2, d3, d4, d5, -, d7⟩ := e4
  have fin : ∀ (body : Slice U8) (parts : Slice (alloc.vec.Vec U8)), nats body.val = ((if Whole (env H st π) m then
      some (shownOf (planOf H st π m) (env H st π) m g) else none).map fun y => packF (shownList (missing (env H st π) m) y)).getD [] →
      parts.val.map octets = (if Whole (env H st π) m then (parties st).map fun j =>
        sliceBytes #(dealers (env H st π) m) (slices (planOf H st π m) (env H st π) m g j) else []) →
      body.val.length ≤ 2 ^ 50 → (∀ p ∈ parts.val, p.val.length ≤ 2 ^ 50) →
      (do let (reply, self1) ← session.Member.post { r with head := some { hd with coin := val } } id .Spread r.context body parts
          let self2 ← session.Member.erase self1
          let s2 ← source.Source.spent
          let s3 ← source.Source.spent
          ok (reply, { self2 with seed := s2, bound := s3 })) ⦃ o => Outcome H st π id signer m r x o ⦄ := by
    intro body parts b1 b2 b3 b4
    have lp := congrArg List.length b2
    rw [List.length_map] at lp
    (try dsimp only); refine spec_bind (w.send en _ .Spread r.context body parts rfl rfl (fun _ _ => by rw [h8, hk]; rfl) rfl h3' (b1.trans (by
      by_cases c : Whole (env H st π) m
      · simp only [if_pos c]; rfl
      · simp only [if_neg c]; rfl)) (b2.trans (by
      by_cases c : Whole (env H st π) m
      · simp only [if_pos c]; rfl
      · simp only [if_neg c]; rfl)) b3 (by rw [lp]; split <;> simp [parties_length, a1]) b4) ?_; rintro ⟨rep, r1⟩ ⟨c1, c2⟩
    (try dsimp only); refine spec_bind (erase_spec r1) ?_; rintro r2 rfl
    (try dsimp only); refine spec_bind spent_is ?_; rintro z1 hz1
    (try dsimp only); refine spec_bind spent_is ?_; rintro z2 hz2
    refine ret (c2 _ ?_)
    dsimp only at c1 ⊢
    subst c1
    unfold Holds
    simp only [number, Nat.reduceLeDiff, Nat.reduceEqDiff, le_refl, reduceIte, false_and, true_and, and_false, and_true, or_self,
    false_or, or_false, true_or, or_true, and_self]
    refine ⟨h1, rfl, h3', hz1, hz2, h6, h7, h8, h9, h10, h11, h12, rfl, ?_, h15, h16, h17, ?_, h19⟩
    · rw [Option.map_some, headOf, d1, d2, d3, d4, d5, d7, show words val = _ from ig]; rfl
    · split_ifs at h18 ⊢
      · obtain ⟨y, e, q⟩ := h18
        exact ⟨y, e, q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, by rw [q.2.2.2.2.2, n7]; rfl⟩
      · exact h18
  rw [e3]
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  split
  · rename_i c
    have c := s1.1 c
    exact fin _ _ (by rw [if_neg c]; rfl) (by rw [if_neg c]; rfl) (by simp) (by simp)
  rename_i c
  have c : Whole (env H st π) m := by by_contra a; exact c (s1.2 a)
  have s2 := s2 c
  obtain ⟨fr, s, e1, fi⟩ := w.frame (by omega)
  rw [e1]
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind (entries_is w.ok big _ { hd with coin := val } d3 s2 dl d128 ig) ?_; rintro z hz
  have iz : Is z.val.val (vals (entryAxes st (dealers (env H st π) m)) (entries (planOf H st π m) (env H st π) m g)) := by
    rw [vals_entry]
    convert hz using 2
    funext v
    refine congrArg₂ _ (List.flatMap_congr fun j hj => ?_) (List.flatMap_congr fun j hj => ?_)
    · rw [entries, if_pos (mem_rising.1 hj)]
    · rw [entries, if_pos (mem_rising.1 (List.mem_of_mem_drop hj))]; rfl
  have lz := iz.len.trans (entry_length hp _ _)
  have := entriesLen_le hp d128
  (try dsimp only); refine spec_bind (spreading.2.1 st.n st.f fr.members.slice z.val.slice (by omega) (List.Nodup.of_map (·.val) (by
      rw [slice_val, ← nats, fi.members]; exact (numbers_rise _).imp ne_of_lt)) fi.range iz.red
    (by simp only [Slice.length, slice_val, lz]; unfold packedLen; omega)) ?_; rintro parts hparts
  have ep : parts.val.map octets = (parties st).map fun j =>
      sliceBytes #(dealers (env H st π) m) (slices (planOf H st π m) (env H st π) m g j) := by
    rw [show parts.val.map octets = _ from hparts, parties, List.map_map, slice_val, slice_val, fi.members, iz.eq]
    refine List.map_congr_left fun j hj => ?_
    have := List.mem_range'_1.1 hj
    rw [Function.comp, slices]
    by_cases k : (j : F) ∈ members (env H st π) m
    · rw [if_pos ((mem_numbers (by omega)).2 k), if_pos k]; exact (slice_bytes hp d128 _ _).symm
    · rw [if_neg (mt (mem_numbers (by omega)).1 k), if_neg k]; rfl
  (try dsimp only); refine spec_bind (missing_tags_is w.ok big _ { hd with coin := val } d3 s2 dl ig d4 m128) ?_; rintro v1 hv1
  have iv : Is v1.val (shownList (missing (env H st π) m) (shownOf (planOf H st π m) (env H st π) m g)) := by
    rw [shownList]
    convert hv1 using 1
    refine List.flatMap_congr fun j hj => List.flatMap_congr fun v _ => congrArg List.ofFn (funext fun i => ?_)
    exact if_pos (mem_rising.1 hj)
  have lv : (shownList (missing (env H st π) m) (shownOf (planOf H st π m) (env H st π) m g)).length ≤ 2 ^ 34 := by
    rw [shownList, flatMap_const _ _ (21 * rowsOf st.plan) fun _ _ => by
      rw [flatMap_const _ _ 21 fun _ _ => List.length_ofFn, rows_length hp], rising_length]
    have : 21 * rowsOf st.plan * #(missing (env H st π) m) ≤ 21 * 2 ^ 21 * 128 := Nat.mul_le_mul (by omega) m128
    omega
  (try dsimp only); refine spec_bind (packed_is v1.slice iv (by unfold packedLen; omega)) ?_; rintro body hb
  rw [← e1]
  refine fin _ _ (by rw [if_pos c]; exact hb) (by rw [if_pos c]; exact ep) (by
    rw [slice_val, ← Rust.nats_length, hb, packF_length, packedLen]; omega) fun p hp' => ?_
  obtain ⟨j, -, e⟩ := List.mem_map.1 (show octets p ∈ List.map _ _ from hparts ▸ List.mem_map_of_mem hp')
  have := (columnsOf_spec st.f.val (fvs z.val.slice.val).length).1
  rw [fvs, List.length_map, slice_val, lz] at this
  rw [← Rust.nats_length, ← octets, ← e]
  split
  · rw [pack12_length, residues, List.length_map, sliceFor, List.length_map, List.length_range, fvs, List.length_map, slice_val, lz,
      packedLen]; omega
  · simp

end Refine.Seed.Session.Proof
