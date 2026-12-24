import Refine.Seed.Proof.Session.CountModel
import Refine.Seed.Proof.Session.Start

/-! # count.rs, and the steps that read dealings, statements and answers -/

namespace Refine.Seed.Session.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Session Classical
open Finset Refine.Seed.Proof Rust Result ControlFlow
open _root_.Seed (through hankel)
open _root_.Seed.Session (Member Point Pairs Dealing dom members dealers missing nodes runOf checked said reopens share Whole)
open Refine.Seed.Log (Message bytesOf)
attribute [local irreducible] rising

variable {H : Calls} {st : setup.Setup} {π : Process} {id : setup.Identity} {signer : ext.SigningKey}
  {m : Member (model st) (types st)} {r : session.Member}

theorem nodup_of_numbers {l : List U16} {M : Finset F} (h : nats l = numbers M) : l.Nodup :=
  List.Nodup.of_map _ (show (nats l).Nodup from h ▸ (numbers_rise M).imp ne_of_lt)

theorem sums_view {fr s} (hf : FrameIs H st π m fr s) (b : Slice U8) :
    fr.sums b ⦃ r => r.map (·.val.map words) = sumsV st (nats b.val) ⦄ := by
  refine spec_mono (sums_is fr b hf.single.one hf.single.deg) fun r hr => ?_
  simp only [skip, hf.zero, hf.deg, Bool.false_eq_true, if_false, Nat.sub_zero] at hr
  unfold sumsV
  cases e : unpackF (nats b.val) ((st.f.val + 1) * 36) <;> rw [e] at hr
  · rw [hr]; rfl
  · obtain ⟨v, rfl, hv⟩ := hr; exact congrArg some hv

/-- The sums of a held post are f + 1 rows of 36 values. -/
theorem sums_rows {v : List (alloc.vec.Vec U16)} {ys : List (List F)} (h : v.map words = ys.map residues) :
    Are v ((v.map words).map (·.map Nat.cast)) ∧ (v.map words).map (·.map (Nat.cast : ℕ → F)) = ys := by
  have : (v.map words).map (·.map (Nat.cast : ℕ → F)) = ys := by
    rw [h, List.map_map]; simp [Function.comp_def, cast_residues]
  exact ⟨this ▸ h, this⟩

/-- Before the coin, the carry reads the joins alone. -/
theorem carry_early (m' : Member (model st) (types st)) {c : Option session.Carry}
    (h : if 2 ≤ number m.last ∧ st.plan.count.val ≠ 0 then ∃ y ∈ c, CarryIs H st π m y else c = none)
    (hj : m'.joins = m.joins) (h1 : 2 ≤ number m.last ∧ number m.last < 7) (h2 : 2 ≤ number m'.last ∧ number m'.last < 7) :
    if 2 ≤ number m'.last ∧ st.plan.count.val ≠ 0 then ∃ y ∈ c, CarryIs H st π m' y else c = none := by
  split <;> rename_i k
  · rw [if_pos ⟨h1.1, k.2⟩] at h
    obtain ⟨y, e, a1, a2, a3, a4, a5, a6⟩ := h
    cases m; cases m'; cases hj
    exact ⟨y, e, a1, a2, a3, a4, a5, a6.trans ((if_neg h1.2.not_ge).trans (if_neg h2.2.not_ge).symm)⟩
  · rwa [if_neg fun a => k ⟨h2.1, a.2⟩] at h

/-- A post with no parts ends a step. -/
theorem World.plain [varve.Ext] (w : World H st π id signer m r) {x m' c y}
    (e : next H st π m x = some (m', c, y, fun _ => none, fun _ => none)) (r' : session.Member) (step : session.Step)
    (ctx : Std.Array U8 48#usize) (body : Slice U8) (h1 : r'.me = r.me) (h2 : r'.hedge = r.hedge) (hs : r'.signer = some signer)
    (h3 : stepNumber (some step) = number m'.last) (h4 : dig ctx = contextOf st c) (h5 : nats body.val = bodyBytes H st π m' y)
    (h6 : partsBytes H st π m' (c, y, fun _ => none, fun _ => none) = []) (hb : body.val.length ≤ 2 ^ 50)
    (hh : Holds H st π m' { r' with last := some step, context := ctx }) :
    session.Member.post r' id step ctx body (Std.Array.empty (alloc.vec.Vec U8)).to_slice ⦃ o =>
      Outcome H st π id signer m r x o ⦄ :=
  spec_mono (w.post m' (c, y, fun _ => none, fun _ => none) r' step ctx body _ h1 h2 (fun _ _ => hs) h3 h4 h5
    (by rw [no_parts, h6]; rfl) hb (by rw [no_parts]; simp) (by rw [no_parts]; simp))
    fun _ ⟨b1, b2⟩ => outcome_some e (b1 ▸ hh) b2

open _root_.Seed.Session (receive) in
theorem state_step [varve.Ext] {H st π id signer m r x} {b : Slice U8} {ps : Slice log.Post}
    (w : World H st π id signer m r) (hl : m.last = some .deal)
    (h : Reads H st (dig r.context) 2 r.keys b ps.val x) :
    session.Member.state r id ps b ⦃ o => Fits H π.me x → Outcome H st π id signer m r x o ⦄ := by
  obtain ⟨fr, s, efr, hf⟩ := w.frame (by rw [hl]; decide)
  obtain ⟨vk, hk⟩ := w.keys
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := w.holds
  simp only [hl, number, _root_.Seed.Session.context, contextOf] at h2 h3 h4 h5 h7 h8 h10 h11 h12 h13 h14 h15 h16 h17
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := setup_sizes w.ok
  obtain ⟨m1, m2, m3⟩ := w.me
  have big := w.big
  have dl := dealtLen_le w.plan
  have hT := (w.inv.enough (by rw [hl]; decide)).1
  obtain ⟨dt, edt, e11⟩ := Option.map_eq_some_iff.1 h11
  simp only [Prod.mk.injEq, if_true] at e11
  have ho : r.seed.owner.val = π.me := congrArg (·.2.1) h4
  unfold session.Member.state count.kem_seed
  rw [edt, efr]
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind (source_wide_spec H w.calls r.seed 0#u8 0#u16 (by omega)) ?_; rintro z hz
  (try dsimp only); refine spec_bind (CallsAre.kemExpanded_is w.calls _) ?_; rintro dk hdk
  have ed : nats dk.val.val = H.kemExpanded (env H st π).seed := by
    rw [hdk, hz]
    exact congrArg (fun s : Key × ℕ × Dig => H.kemExpanded (H.drawWide s.1 s.2.1 s.2.2 0 0)) h4
  refine spec_bind (receive_spec fr r.me _ dt.own ps b (h.came a1) hf.single.small (nodup_of_numbers hf.members) (sumsV st)
    (fun h c => (if c.length < 1568 then none else pointsV H (dig fr.run) (nats fr.members.val) s h π.me
      (H.decaps (H.kemExpanded (env H st π).seed) (c.take 1568)) (c.drop 1568)).map fun y => [residues y])
    (sums_view hf) fun y c k1 k2 k3 k4 => ?_) ?_
  · obtain ⟨u, -, k3⟩ := Option.bind_eq_some_iff.1 k3
    obtain ⟨-, k3⟩ := Option.ite_none_right_eq_some.1 k3
    obtain ⟨sm, e1, k3⟩ := Option.map_eq_some_iff.1 k3
    obtain ⟨l, e2, rfl⟩ := Option.map_eq_some_iff.1 e1
    obtain ⟨q1, q2⟩ := sums_rows (show y.sums.val.map words = _ from (congrArg (·.2.2.2.1) k3).symm)
    have ll := (unpackF_some e2).2.1
    refine spec_mono (receive_is w.calls fr y.dealer r.me _ _ _ c hf.single (List.mem_map_of_mem k1) w.me_lt
      (by rw [deref_eq]; exact q1) (by rw [q2, skip, hf.zero, hf.deg]; simp [chunks]) (by
        rw [q2]; intro t ht
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ht
        have := List.mem_range.1 hk
        simp; omega) ed) fun o ho => ho.trans ?_
    rw [m1, Rust.nats_length, deref_eq]; rfl
  rintro ⟨held, stm⟩ ⟨g1, g2⟩
  dsimp only at g1 g2 ⊢
  have ls : stm.val.length ≤ 2 ^ 50 := by
    have := congrArg List.length g2
    rw [Rust.nats_length, List.length_flatMap] at this
    simp only [entryV_length, List.map_const', List.sum_replicate, Rust.nats_length, smul_eq_mul] at this
    have := hf.single.few
    omega
  have sg : r.signer = some signer := by rw [h8, hk]; rfl
  by_cases fit : Fits H π.me x
  swap
  · exact spec_mono (post_spec w.calls w.laws big _ id .State r.context _ _ signer w.signing.1 w.signing.2 (by
      show r.hedge.owner.val < 256
      rw [show r.hedge.owner.val = π.me from congrArg (·.2.1) h6.1]; omega) (fun _ _ => sg) ls (by rw [no_parts]; simp)
      (by rw [no_parts]; simp)) fun _ _ c => absurd c fit
  have R : ∀ i ∈ rising (members (env H st π) m), _ := fun i hi => received_eq w.ok hl (h3 ▸ h) fit hf.zero hf.deg hf.len hT m2 m3
    (mem_rising.1 hi) fun κ => hf.run ▸ stream_length w.calls fr.run (by
      have := (mem_committee a1).1 (dom_sub _ (mem_rising.1 hi)); omega) (by rw [w.me_val]; omega) κ (by omega)
  rw [hf.n, m1, show sharesV dt.own = _ from e11.2.2, hf.run, hf.members, numbers] at g1 g2
  rw [List.filterMap_map, List.filterMap_congr fun i hi => by rw [Function.comp, ← numbers, R i hi]] at g1
  rw [List.flatMap_map, List.flatMap_congr fun i hi => by rw [← numbers, R i hi]] at g2
  have en : next H st π m x = _root_.Seed.Session.state (planOf H st π m) (env H st π) m (inboxOf H st π m x) := by
    unfold next _root_.Seed.Session.round; rw [hl]
  refine spec_mono (w.plain (en.trans rfl) _ .State r.context _ rfl rfl sg rfl h3 (g2.trans ?_) rfl ls ?_) fun _ c _ => c
  · refine List.flatMap_congr fun i _ => ?_
    dsimp only
    rcases receive _ _ m _ i with _ | ⟨u, _ | _ | _⟩ <;> rfl
  refine ⟨h1, rfl, h3, h4, h5, h6, h7, h8, h9, efr ▸ h10, ?_, g1.trans ?_, h13, h14, h15, h16, h17,
    carry_early _ h18 rfl (by rw [hl]; decide) (by simp [number]), h19⟩
  · exact congrArg some (Prod.ext e11.1 (Prod.ext e11.2.1 rfl))
  · have := w.inv.untold (by rw [hl]; decide)
    simp only [number, true_or, if_true, present, List.map_filterMap, this]
    refine List.filterMap_congr fun i _ => ?_
    cases receive _ _ m _ i <;> rfl

/-! ## The file -/

open _root_.Seed.Session (column pairs fileOf) in
theorem help_is [varve.Ext] (hH : CallsAre H) (hL : Laws H) (hr : Ready H st π id) (hd : table.Head) (j : U16)
    (hme : r.me.val = π.me) (hb : sourceOf r.bound = (π.seed, π.me, (runOf (planOf H st π m) (env H st π) m).1))
    (h1 : words hd.dealers = numbers (dealers (env H st π) m)) (h2 : dig hd.run = (runOf (planOf H st π m) (env H st π) m).1)
    (h3 : Are r.shares.val ((rising (dealers (env H st π) m)).map fun i => rowList ((share m i).getD 0)))
    (h4 : st.t.val ≤ #(dealers (env H st π) m)) (hj : (j.val : F) ∈ missing (env H st π) m) (j1 : 1 ≤ j.val) (j2 : j.val ≤ st.n.val)
    (hw : Whole (env H st π) m) :
    session.Member.help r st hd j ⦃ o => ∃ v y, o = .Ok v ∧ fileOf (planOf H st π m) (env H st π) m j.val = some y ∧
      nats v.val = y.1 ++ packF (pairsList y.2) ∧ v.val.length ≤ 2 ^ 28 ⦄ := by
  obtain ⟨big, hs, -, le, ve, m2, m3, -⟩ := hr
  have hp := hs.2.2.2.2
  have a1 := hs.2.1
  have pl := pairsLen_le hp
  have ho : r.bound.owner.val = π.me := congrArg (·.2.1) hb
  have jv : (j.val : F).val = j.val := val_cast (by omega)
  have mv : (π.me : F).val = π.me := val_cast (by omega)
  have cj := castSize j
  have le' : st.encapsulation.val.length = st.n.val := le
  unfold session.Member.help
  (try dsimp only); refine spec_bind (source_key_spec H hH r.bound 5#u8 j (by omega)) ?_; rintro z hz
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  step as ⟨i, hi⟩
  step as ⟨k, hk⟩
  (try dsimp only); refine spec_bind (encaps_is hH _ _ (ve k (hk ▸ List.getElem_mem _))) ?_; rintro o ⟨c, κ, rfl, hc⟩
  have ek : nats k.val = (planOf H st π m).longKey ((model st).party () j.val) := by
    show _ = (st.encapsulation.val.map fun k => nats k.val).getD ((j.val : F).val % 256 - 1) []
    rw [jv, Nat.mod_eq_of_lt (by omega), List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, hk]
    congr 3; omega
  have ez : key z.val = (env H st π).fileCoins (runOf (planOf H st π m) (env H st π) m) j.val := by
    rw [hz]
    show _ = H.drawKey _ _ _ 5 (j.val : F).val
    rw [jv]
    exact congrArg (fun s : Key × ℕ × Dig => H.drawKey s.1 s.2.1 s.2.2 5 j.val) hb
  rw [slice_val, ek, ez] at hc
  have lc : c.val.length = 1568 := by
    rw [← Rust.nats_length, show nats c.val = _ from congrArg (·.1) hc]
    exact hL.2.1 _ _ (ek ▸ ve k (hk ▸ List.getElem_mem _))
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind (pairs_len_call hp) ?_; rintro n hn
  (try dsimp only); refine spec_bind (column_is hs r hd j n h1 h3 h4 hn.le) ?_; rintro col hcol
  rw [List.take_of_length_le (by rw [pairs_length hp, hn])] at hcol
  (try dsimp only); refine spec_bind (pairs_is hH st hp hd.run j r.me κ.val (by omega) (by omega)) ?_; rintro pr hpr
  (try dsimp only); refine spec_bind (sub_is _ _ hcol hpr ((pairs_length hp _).trans (pairs_length hp _).symm).le) ?_; rintro s hs'
  replace hs' : Is s.val (pairsList _) := (vals_sub (pairsAxes st) _ _).symm ▸ hs'
  have pk : packedLen (pairsLen st.plan) ≤ 2 ^ 27 := by unfold packedLen; omega
  (try dsimp only); refine spec_bind (pack_is _ c hs' (by rw [pairs_length hp]; omega)) ?_; rintro v hv
  refine ret ⟨v, _, rfl, if_pos ⟨hj, hw⟩, ?_, ?_⟩
  · rw [hv, show nats c.val = _ from congrArg (·.1) hc, show key κ.val = _ from congrArg (·.2) hc, h2, hme]
    conv_lhs => rw [← jv, ← mv]
    simp only [cast_val]
    rfl
  · rw [← Rust.nats_length, hv, List.length_append, Rust.nats_length, packF_length, pairs_length hp]; omega

open _root_.Seed.Session (fileOf) in
theorem help_all_is [varve.Ext] (hH : CallsAre H) (hL : Laws H) (hr : Ready H st π id) (hd : table.Head)
    (hme : r.me.val = π.me) (hb : sourceOf r.bound = (π.seed, π.me, (runOf (planOf H st π m) (env H st π) m).1))
    (h1 : words hd.dealers = numbers (dealers (env H st π) m)) (h2 : dig hd.run = (runOf (planOf H st π m) (env H st π) m).1)
    (h3 : Are r.shares.val ((rising (dealers (env H st π) m)).map fun i => rowList ((share m i).getD 0)))
    (h4 : st.t.val ≤ #(dealers (env H st π) m)) (h5 : words hd.missing = numbers (missing (env H st π) m))
    (hw : Whole (env H st π) m) :
    session.Member.help_all r st hd ⦃ o => ∃ v, o = .Ok v ∧
      nats v.val = fileBytes (fileOf (planOf H st π m) (env H st π) m) ∧ v.val.length ≤ 2 ^ 50 ⦄ := by
  have big := hr.1
  have a1 := hr.2.1.2.1
  have sub : missing (env H st π) m ⊆ (model st).committee () := fun j hj => by
    simp only [missing, mem_sdiff] at hj; exact hj.1
  have lm : hd.missing.val.length ≤ 128 := by
    rw [← Rust.nats_length, show nats _ = _ from h5, numbers_length]
    exact (card_le_card sub).trans ((card_committee a1).le.trans a1)
  obtain ⟨G, hG⟩ : ∃ G : F → List ℕ, G = fun j => ((fileOf (planOf H st π m) (env H st π) m j).map fun y =>
    y.1 ++ packF (pairsList y.2)).getD [] := ⟨_, rfl⟩
  unfold session.Member.help_all session.Member.help_all_loop
  refine range_loop _ hd.missing.val.length (fun k (v : alloc.vec.Vec U8) => v.val.length ≤ k * 2 ^ 28 ∧
    nats v.val = ((nats hd.missing.val).take k).flatMap fun j : ℕ => G j) _ _ _ (by simp) (by simp) ⟨by simp, by simp [nats]⟩ ?_ ?_
  · rintro k it it' v hk e ⟨i1, i2⟩
    unfold session.Member.help_all_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨j, hj⟩
    have jm : j.val ∈ numbers (missing (env H st π) m) := h5 ▸ List.mem_map_of_mem (hj ▸ List.getElem_mem hk)
    obtain ⟨j1, j2⟩ := numbers_range a1 sub _ jm
    (try dsimp only); refine spec_bind (help_is hH hL hr hd j hme hb h1 h2 h3 h4 ((mem_numbers (by omega)).1 jm) j1 j2 hw) ?_; rintro o ⟨u, y, rfl, e1, e2, e3⟩
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    (try dsimp only); refine spec_bind (extend_spec v _ (by simp; nlinarith)) ?_; rintro v1 hv1
    refine ret ⟨_, rfl, by rw [hv1]; simp; nlinarith, ?_⟩
    have : (nats hd.missing.val)[k.val]? = some j.val := by simp [nats, hj, hk]
    rw [List.take_add_one, this, List.flatMap_append, ← i2, hv1, nats_append, slice_val, e2, hG]
    simp [e1]
  · rintro it v e ⟨i1, i2⟩
    unfold session.Member.help_all_loop.body
    simp only [e, bind_tc_ok]
    refine ret ⟨_, rfl, v, rfl, ?_, by nlinarith⟩
    rw [i2, List.take_of_length_le (by simp [nats]), show nats _ = _ from h5, numbers, List.flatMap_map, fileBytes,
      present_congr (parties_rises a1) (rising_rises (missing (env H st π) m)) (y := fileOf (planOf H st π m) (env H st π) m)
        fun j a => and_congr_left fun k => ?_, hG, present]
    · simp only [cast_val]
      induction rising (missing (env H st π) m) with
      | nil => rfl
      | cons j l ih =>
        rw [List.flatMap_cons, List.filterMap_cons, ih]
        cases fileOf (planOf H st π m) (env H st π) m j <;> rfl
    · have : j ∈ missing (env H st π) m := by
        by_contra c
        rw [fileOf, if_neg fun d => c d.1] at k; cases k
      exact iff_of_true ((mem_parties a1).2 (sub this)) (mem_rising.2 this)

theorem view_nil {S : Finset F} : numbers S = [] ↔ S = ∅ := by
  rw [← List.length_eq_zero_iff, numbers_length, card_eq_zero]

open _root_.Seed.Session (settle fileOf echoCtx countedCtx) in
/-- The dealers are fixed from the tally tl, and a file or the echo goes out. -/
theorem file_step [varve.Ext] (w : World H st π id signer m r) (hn : number m.last = 3 ∨ number m.last = 4) {x}
    (tl : F → ℕ × Finset F) (v : alloc.vec.Vec count.Held)
    (hv : v.val.map heldV = (present (rising (members (env H st π) m)) m.held).map (viewOf H st π m tl))
    (e : next H st π m x = settle (planOf H st π m) (env H st π) { m with tally := tl }) :
    session.Member.file { r with held := v } st id ⦃ o => Outcome H st π id signer m r x o ⦄ := by
  obtain ⟨vk, hk⟩ := w.keys
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := w.holds
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := setup_sizes w.ok
  have n1 : 2 ≤ number m.last ∧ number m.last ≤ 7 := by omega
  rw [if_pos n1.2] at h4
  rw [if_pos n1] at h5
  rw [if_pos (by omega)] at h7 h8 h10 h15 h16
  rw [if_neg (by omega)] at h17
  replace h3 : dig r.context = (runOf (planOf H st π m) (env H st π) m).1 := by
    rw [h3, _root_.Seed.Session.context]
    rcases hl : m.last with _ | s
    · simp [hl, number] at hn
    · cases s <;> first | rfl | simp [hl, number] at hn
  have sg : r.signer = some signer := by rw [h8, hk]; rfl
  have nf := w.inv.unfiled (.inl (by omega))
  have nc : m.coin = none := by have := w.inv.coin; rw [decide_eq_false (by omega)] at this; simpa using this
  have nl : dom (p := model st) () m.files = ∅ := by simp [dom, nf]
  obtain ⟨cn, hcn, s1, s2, s3⟩ : ∃ cn : F → Option (Dealing (F := F) (types st)),
      (∀ i d, cn i = some d ↔ (∃ y, m.held i = some (d, y)) ∧ st.t.val ≤ (tl i).1 ∧ (tl i).2 = ∅) ∧
      let m1 : Member (model st) (types st) := { m with tally := tl, counted := cn }
      (#(dealers (env H st π) m1) < st.t.val → next H st π m x = none) ∧
      (¬ #(dealers (env H st π) m1) < st.t.val → missing (env H st π) m1 = ∅ → next H st π m x =
        some ({ m1 with last := some .echo }, .echoed (echoCtx (planOf H st π m) (env H st π) m1), .echo,
          fun _ => none, fun _ => none)) ∧
      (¬ #(dealers (env H st π) m1) < st.t.val → missing (env H st π) m1 ≠ ∅ → next H st π m x =
        some ({ m1 with last := some .file }, .counted (countedCtx (planOf H st π m) (env H st π) m1),
          .file (fileOf (planOf H st π m) (env H st π) m1), fun _ => none, fun _ => none)) := by
    rw [e]
    unfold settle
    refine ⟨_, fun i d => ?_, fun c => if_pos c, fun c d => (if_neg c).trans (if_pos d), fun c d => (if_neg c).trans (if_neg d)⟩
    simp only [Option.filter_eq_some_iff, Option.map_eq_some_iff, decide_eq_true_eq, Prod.exists, exists_and_right,
      exists_eq_right]
    rfl
  obtain ⟨m1, hm1⟩ : ∃ m1 : Member (model st) (types st), m1 = { m with tally := tl, counted := cn } := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = (present (rising (members (env H st π) m)) m.held).filter
    fun y => st.t.val ≤ (tl y.1).1 ∧ (tl y.1).2 = ∅ := ⟨_, rfl⟩
  have mL : ∀ y, y ∈ L ↔ m.held y.1 = some y.2 ∧ cn y.1 = some y.2.1 := fun y => by
    rw [hL, List.mem_filter, mem_present, mem_rising, hcn, decide_eq_true_eq]
    exact ⟨fun c => ⟨c.1.2, ⟨_, c.1.2⟩, c.2⟩, fun c => ⟨⟨w.inv.held _ (by rw [c.1]; rfl), c.1⟩, c.2.2⟩⟩
  have rL : Rises (L.map (·.1)) := by
    rw [hL]
    exact (present_fst _ m.held ▸ (rising_rises _).filter _ : Rises (List.map _ _)).sublist (List.filter_sublist.map _)
  have cL : ∀ y ∈ L, y.1 ∈ (model st).committee () := fun y hy =>
    dom_sub _ (w.inv.held _ (by rw [((mL y).1 hy).1]; rfl))
  have dL : rising (dealers (env H st π) m1) = L.map (·.1) := rising_eq rL fun j => by
    rw [hm1]
    refine Iff.trans ?_ mem_dom.symm
    rw [List.mem_map, Option.isSome_iff_exists]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨cL y hy, _, ((mL y).1 hy).2⟩
    · rintro ⟨-, d, hd⟩
      obtain ⟨y, hy⟩ := ((hcn _ _).1 hd).1
      exact ⟨(j, d, y), (mL _).2 ⟨hy, hd⟩, rfl⟩
  have lL : L.length = #(dealers (env H st π) m1) := by rw [← rising_length, dL, List.length_map]
  have sL : ∀ y ∈ L, share m1 y.1 = y.2.2 := fun y hy => by rw [hm1, share, ((mL y).1 hy).1]; rfl
  have wL : Whole (env H st π) m1 ↔ ∀ y ∈ L, y.2.2.isSome := by
    simp only [Whole, ← mem_rising, dL, List.forall_mem_map]
    exact forall₂_congr fun y hy => by rw [sL y hy]
  have few : #(dealers (env H st π) m1) ≤ 128 := (card_le_card (dom_sub _)).trans ((card_committee a1).le.trans a1)
  have ctx : countedCtx (planOf H st π m) (env H st π) m1 = H.counted (dig r.context)
      ((L.map (viewOf H st π m tl)).flatMap fun h => h.1 :: bytesOf h.2.1) := by
    rw [hm1, h3, List.flatMap_map]
    refine congrArg (H.counted _) ?_
    rw [present_ext (parties_rises a1) (L := L.map fun y =>
      (y.1, (planOf H st π m).id (runOf (planOf H st π m) (env H st π) m) y.1 y.2.1)) (by rw [List.map_map]; exact rL)
      fun z => ?_, List.flatMap_map]
    · rfl
    rw [List.mem_map, mem_parties a1, Option.map_eq_some_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨cL y hy, _, ((mL y).1 hy).2, rfl⟩
    · rintro ⟨-, d, hd, c⟩
      obtain ⟨y, hy⟩ := ((hcn _ _).1 hd).1
      exact ⟨(z.1, d, y), (mL _).2 ⟨hy, hd⟩, Prod.ext rfl c⟩
  dsimp only at s1 s2 s3
  rw [← hm1] at s1 s2 s3
  unfold session.Member.file
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind (counted_spec v st.t) ?_; rintro c hc
  have vc : c.val.map heldV = L.map (viewOf H st π m tl) := by
    have : c.val.map heldV = (v.val.map heldV).filter fun h => st.t.val ≤ h.2.2.2.2.2.1 ∧ h.2.2.2.2.2.2 = [] := by
      rw [hc, List.filter_map]
      exact congrArg _ (List.filter_congr fun y _ => decide_eq_decide.2 (by simp [heldV, words, nats]))
    rw [this, hv, List.filter_map, hL]
    exact congrArg _ (List.filter_congr fun y _ => decide_eq_decide.2 (by simp [viewOf, view_nil]))
  have lc : c.val.length = #(dealers (env H st π) m1) := by rw [← lL]; simpa using congrArg List.length vc
  split
  · have := outcome_none (id := id) (signer := signer) (r := r) (s1 (by scalar_tac))
    rw [if_pos hn, refusal, if_neg (by omega)] at this
    exact ret this
  have T : ¬ #(dealers (env H st π) m1) < st.t.val := by scalar_tac
  have inL : ∀ z ∈ c.val, ∃ y ∈ L, viewOf H st π m tl y = heldV z := fun z hz =>
    List.mem_map.1 (vc ▸ List.mem_map_of_mem hz)
  (try dsimp only); refine spec_bind (digest_spec w.calls r.context _ (by simp; omega) fun z hz => by
    obtain ⟨y, hy, k⟩ := inL z hz
    have := (mem_committee a1).1 (cL y hy)
    rw [show z.dealer.val = y.1.val from (congrArg (·.1) k).symm]; omega) ?_; rintro cx hcx
  rw [slice_val, vc, ← ctx] at hcx
  (try dsimp only); refine spec_bind (dealers_of_spec _) ?_; rintro ds hds
  replace hds : words ds = numbers (dealers (env H st π) m1) := by
    rw [hds, slice_val, vc, numbers, dL, List.map_map, List.map_map]; rfl
  (try dsimp only); refine spec_bind (points_of_spec _ fun z hz s hs k => by
    obtain ⟨y, -, e⟩ := inL z hz
    have := congrArg (·.2.2.2.2.1) e
    simp only [heldV, viewOf, Option.mem_def.1 hs, Option.map_some, k, List.map_nil] at this
    obtain ⟨_, -, c⟩ := Option.map_eq_some_iff.1 this
    cases c) ?_; rintro ⟨ps, c'⟩ hps
  replace hps : ps.val.map words = L.filterMap fun y => y.2.2.map fun z => residues (rowList z) := by
    rw [hps, slice_val, vc, List.filterMap_map]
    exact List.filterMap_congr fun y _ => by simp only [Function.comp, viewOf]; cases y.2.2 <;> rfl
  have lp : ps.val.length = L.countP (·.2.2.isSome) := by
    rw [← List.length_map words, hps, List.length_filterMap_eq_countP]; simp
  have ld : ds.val.length = L.length := by rw [← Rust.nats_length, show nats _ = _ from hds, numbers_length, lL]
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  apply spec_bind (Pₘ := fun r1 => ∃ sh, r1 = { r with dealt := none, held := alloc.vec.Vec.new _, shares := sh } ∧
    sh.val.map words = if Whole (env H st π) m1 then
      (rising (dealers (env H st π) m1)).map fun i => residues (rowList ((share m1 i).getD 0)) else [])
  · split
    · refine spec_mono (erase_spec _) fun o ho => ⟨_, ho, ?_⟩
      rw [if_neg fun k => by have := List.countP_eq_length.2 (wL.1 k); scalar_tac]; rfl
    · have k : ∀ y ∈ L, y.2.2.isSome := List.countP_eq_length.1 (by
        have := List.countP_le_length (p := (·.2.2.isSome)) (l := L); scalar_tac)
      refine ret ⟨ps, rfl, ?_⟩
      rw [if_pos (wL.2 k), hps, dL, List.map_map, ← List.filterMap_eq_map]
      refine List.filterMap_congr fun y hy => ?_
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (k y hy)
      simp [sL y hy, hz]
  rintro _ ⟨sh, rfl, hsh⟩
  (try dsimp only); refine spec_bind (Trees.others_spec st.n _ a1) ?_; rintro ms hms
  replace hms : words ms = numbers (missing (env H st π) m1) := by
    rw [words, hms, slice_val, show nats ds.val = _ from hds, ← numbers_others a1]
    congr 1; ext j; simp [missing, env]
  unfold table.capsules_digest
  (try dsimp only); refine spec_bind ((CallsAre.digests_is w.calls).2.2.2 _) ?_; rintro cp hcp
  rw [no_bytes] at hcp
  have holds : ∀ (l : _root_.Seed.Session.Step) (s : session.Step), number (some l) = 5 ∨ number (some l) = 6 →
      stepNumber (some s) = number (some l) →
      dig cx = contextOf st (_root_.Seed.Session.context (planOf H st π { m1 with last := some l }) (env H st π)
        { m1 with last := some l }) →
      Holds H st π { m1 with last := some l } { r with
        last := some s, context := cx, dealt := none, held := alloc.vec.Vec.new _, shares := sh,
        head := some ⟨st.sid, r.context, ds, ms, alloc.vec.Vec.new _, alloc.vec.Vec.new _, cp⟩ } := fun l s k1 k2 k3 => by
    subst hm1
    refine ⟨h1, k2, k3, h4.trans (if_pos (by dsimp only; omega)).symm, h5.trans (if_pos (by dsimp only; omega)).symm, h6,
      h7.trans (if_pos (by dsimp only; omega)).symm, h8.trans (if_pos (by dsimp only; omega)).symm, h9,
      h10.trans (if_pos (by dsimp only; omega)).symm, (if_neg (by dsimp only; omega)).symm,
      (if_neg (by dsimp only; omega)).symm, hsh.trans (if_congr ⟨fun k => ⟨by dsimp only; omega, by dsimp only; omega, k⟩,
        fun k => k.2.2⟩ rfl rfl), Eq.trans ?_ (if_pos (by dsimp only; omega)).symm,
      (h15.trans (capsules_nil nl)).trans ((if_pos (by dsimp only; omega)).trans (capsules_nil nl)).symm,
      Eq.trans ?_ (if_pos (by dsimp only; omega)).symm, h17.trans (if_neg (by dsimp only; omega)).symm,
      carry_early _ h18 rfl (by omega) (by dsimp only; omega), h19⟩
    · rw [capsules_nil nl]
      simp only [Option.map_some, headOf, h3, hds, hms, hcp, nc, nl, numbers, rising_empty]
      rfl
    · rw [h16]
      simp only [nl, rising_empty, List.map_nil,
        show ∀ l : List F, l.flatMap (fun _ => ([] : List (List ℕ))) = [] from fun l => by simp]
  have sz : sh.val.isEmpty ↔ ¬ Whole (env H st π) m1 := by
    have := congrArg List.length hsh
    rw [List.isEmpty_iff, ← List.length_eq_zero_iff]
    split at this <;> simp only [List.length_map, rising_length, List.length_nil] at this
    exacts [iff_of_false (by omega) (not_not.2 ‹_›), iff_of_true this ‹_›]
  have mz : ms.val.isEmpty ↔ missing (env H st π) m1 = ∅ := by rw [← view_nil, ← hms]; simp [words, nats]
  have ea := help_all_is (m := m1) (r := { r with dealt := none, held := alloc.vec.Vec.new _, shares := sh }) w.calls w.laws
    w.ready ⟨st.sid, r.context, ds, ms, alloc.vec.Vec.new _, alloc.vec.Vec.new _, cp⟩ h1 (hm1 ▸ h5) hds (hm1 ▸ h3)
  have ec : echoCtx (planOf H st π m) (env H st π) m1 = countedCtx (planOf H st π m) (env H st π) m1 :=
    if_pos (by simp [hm1, nf, present])
  subst hm1
  split
  · exact w.plain (s2 T (mz.1 ‹_›)) _ .Echo cx _ rfl rfl sg rfl (hcx.trans ec.symm) (by rw [no_bytes]; rfl) rfl
      (by rw [no_bytes]; simp) (holds .echo .Echo (.inr rfl) rfl (hcx.trans ec.symm))
  have s3 := s3 T (mt mz.2 ‹_›)
  split
  · refine w.plain s3 _ .File cx _ rfl rfl sg rfl hcx ?_ rfl (by simp) (holds .file .File (.inl rfl) rfl hcx)
    have k := sz.1 ‹_›
    simp [bodyBytes, fileBytes, present, fileOf, k, nats]
  have k := by_contra fun k => ‹¬_› (sz.2 k)
  rw [if_pos k] at hsh
  (try dsimp only); refine spec_bind (ea (by rw [Are, hsh, List.map_map]; rfl)
    (not_lt.1 T) hms k) ?_; rintro o ⟨u, rfl, u1, u2⟩
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  exact w.plain s3 _ .File cx _ rfl rfl sg rfl hcx u1 rfl u2 (holds .file .File (.inl rfl) rfl hcx)

/-! ## Answers and their reading -/

theorem held_in {tl} {v : List count.Held}
    (hv : v.map heldV = (present (rising (members (env H st π) m)) m.held).map (viewOf H st π m tl)) :
    ∀ z ∈ v, ∃ y ∈ present (rising (members (env H st π) m)) m.held, viewOf H st π m tl y = heldV z := fun _ hz =>
  List.mem_map.1 (hv ▸ List.mem_map_of_mem hz)

theorem answer_step [varve.Ext] {H st π id signer m r x} {b : Slice U8} {ps : Slice log.Post}
    (w : World H st π id signer m r) (hl : m.last = some .state)
    (h : Reads H st (dig r.context) 3 r.keys b ps.val x) :
    session.Member.answer r st id ps b ⦃ o => Outcome H st π id signer m r x o ⦄ := by
  obtain ⟨fr, s, efr, hf⟩ := w.frame (by rw [hl]; decide)
  obtain ⟨vk, hk⟩ := w.keys
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := w.holds
  simp only [hl, number, _root_.Seed.Session.context, contextOf] at h2 h3 h4 h5 h7 h8 h10 h11 h12 h13 h14 h15 h16 h17
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := setup_sizes w.ok
  obtain ⟨m1, m2, m3⟩ := w.me
  have big := w.big
  have ut := w.inv.untold (by rw [hl]; decide)
  replace h12 : r.held.val.map heldV =
      (present (rising (members (env H st π) m)) m.held).map (viewOf H st π m fun _ => (0, ∅)) := ut ▸ h12
  obtain ⟨dt, edt, e11⟩ := Option.map_eq_some_iff.1 h11
  simp only [Prod.mk.injEq] at e11
  have ht : ∀ i, (∀ j ∈ (tallyOf H st π m x i).2, j ∈ members (env H st π) m ∧ j ≠ i) ∧
      (m.held i = none → tallyOf H st π m x i = (0, ∅)) := fun i => by
    unfold tallyOf
    cases m.held i
    · exact ⟨by simp, fun _ => rfl⟩
    · exact ⟨fun j hj => by simp only [said, mem_erase, mem_filter] at hj; exact ⟨hj.2.1, hj.1⟩, fun k => nomatch k⟩
  have en : next H st π m x = _root_.Seed.Session.answer (planOf H st π m) (env H st π) m (inboxOf H st π m x) := by
    unfold next _root_.Seed.Session.round; rw [hl]
  obtain ⟨tl, etl, s1, s2⟩ : ∃ tl : F → ℕ × Finset F, tl = tallyOf H st π m x ∧
      ((∀ i, (tl i).2 = ∅) → next H st π m x =
        _root_.Seed.Session.settle (planOf H st π m) (env H st π) { m with tally := tl }) ∧
      (¬ (∀ i, (tl i).2 = ∅) → ∃ g, next H st π m x = some ({ m with tally := tl, last := some .answer },
        .run (runOf (planOf H st π m) (env H st π) m), .answer g, fun _ => none, fun _ => none) ∧
        g = fun j => if j ∈ (tl π.me).2 ∧ #(tl π.me).2 ≤ st.f.val then
          (_root_.Seed.Session.parts (planOf H st π m) (env H st π) m j).map fun y =>
            ((env H st π).dealCoins (runOf (planOf H st π m) (env H st π) m) j, y.2) else none) := by
    rw [en]
    unfold _root_.Seed.Session.answer
    refine ⟨_, funext fun i => ?_, fun k => if_pos k, fun k => ⟨_, if_neg k, funext fun j => ?_⟩⟩
    · unfold tallyOf
      dsimp only
      cases m.held i <;> rfl
    · exact @if_congr _ _ _ (_) (_) _ _ _ _ Iff.rfl rfl rfl
  subst etl
  unfold session.Member.answer
  rw [efr]
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind (tally_spec fr _ ps b (h.came a1) (hf.single.few.trans (by omega)) fun z hz => by
    obtain ⟨y, -, k⟩ := held_in h12 z hz
    have k1 : z.passed.val = 0 := (congrArg (·.2.2.2.2.2.1) k).symm
    have k2 : words z.complaints = [] := (congrArg (·.2.2.2.2.2.2) k).symm.trans (view_nil.2 rfl)
    have : z.complaints.val.length = 0 := by rw [← Rust.nats_length, show nats _ = _ from k2]; rfl
    exact ⟨by omega, by simp [this]⟩) ?_; rintro ⟨any, held⟩ ⟨g1, g2⟩
  dsimp only at g1 g2
  rw [slice_val r.held, h12, List.map_map, Function.comp_def, List.map_congr_left fun y hy => tallied_eq a1 hl h hf.members hy] at g1
  have ga : any = true ↔ ¬ ∀ i, (tallyOf H st π m x i).2 = ∅ := by
    rw [g2, g1, not_forall]
    constructor
    · rintro ⟨_, hz, k⟩
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz
      exact ⟨y.1, mt view_nil.2 k⟩
    · rintro ⟨i, k⟩
      rcases e : m.held i with _ | d
      · exact absurd (by rw [(ht i).2 e]) k
      · exact ⟨_, List.mem_map_of_mem ((mem_present (y := (i, d))).2 ⟨mem_rising.2 (w.inv.held i (by rw [e]; rfl)), e⟩),
          mt view_nil.1 k⟩
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  split
  swap
  · refine efr ▸ file_step w (.inl (by rw [hl]; rfl)) (tallyOf H st π m x) ⟨held⟩ g1 (s1 ?_)
    exact by_contra fun k => ‹¬_› (ga.2 k)
  obtain ⟨_, s2, rfl⟩ := s2 (ga.1 ‹_›)
  rw [edt]
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  have lh : held.val.length ≤ 128 := by
    have := congrArg List.length g1
    rw [List.length_map, List.length_map] at this
    have := List.length_filterMap_le (fun j => (m.held j).map (j, ·)) (rising (members (env H st π) m))
    have := card_le_card (dom_sub (st := st) m.joins)
    rw [card_committee a1] at this
    simp only [present, rising_length, members, env] at *
    omega
  have ob : r.bound.owner.val = π.me := congrArg (·.2.1) h5
  (try dsimp only); refine spec_bind (answer_spec H w.calls st.f r.me held dt r.bound (2 ^ 29) (by omega) (fun z hz c _ j hj => by
    obtain ⟨y, hy, e⟩ := held_in g1 z hz
    have jm : j.val ∈ numbers (tallyOf H st π m x y.1).2 :=
      by
        rw [show numbers _ = words z.complaints from congrArg (·.2.2.2.2.2.2) e]; exact List.mem_map_of_mem hj
    obtain ⟨i, hi, ei⟩ := List.mem_map.1 jm
    obtain ⟨i1, i2⟩ := (ht _).1 i (mem_rising.1 hi)
    have ic := dom_sub _ i1
    obtain ⟨i3, i4⟩ := (mem_committee a1).1 ic
    have ey : y.1 = π.me := by rw [← m1, ← c, show z.dealer.val = y.1.val from (congrArg (·.1) e).symm, cast_val]
    obtain ⟨u, q, eq, lu⟩ := part_split w.laws w.inv i1 (ey ▸ i2)
    have lp : dt.parts.val.length = st.n.val := by simpa [parties_length] using congrArg List.length e11.2.1
    have := parties_getD a1 (fun j => partBytes (_root_.Seed.Session.parts (planOf H st π m) (env H st π) m j)) [] ic
    rw [← e11.2.1, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, eq, partBytes, if_pos lu] at this
    have := congrArg List.length this
    have := rest_length w.plan q
    simp only [octets, Rust.nats_length, List.length_append] at *
    rw [← ei]
    exact ⟨by omega, by omega, _, List.getElem?_eq_getElem (by omega), by simp; omega, by simp; omega⟩)
    (by simp only [Slice.length]; nlinarith)) ?_; rintro body ⟨b1, b2⟩
  rw [g1, e11.2.1, m1, show H.drawKey (key r.bound.seed.val) r.bound.owner.val (dig r.bound.context) =
    H.drawKey π.seed π.me (runOf (planOf H st π m) (env H st π) m).1 from
      congrArg (fun s : Key × ℕ × Dig => H.drawKey s.1 s.2.1 s.2.2) h5, answers_eq a1 w.laws w.inv m3 _ ht] at b2
  refine w.plain s2 _ .Answer r.context _ rfl rfl (by rw [h8, hk]; rfl) rfl h3
    b2 rfl (by simp only [Slice.length, slice_val] at *; nlinarith) ?_
  exact ⟨h1, rfl, h3, h4, h5, h6, h7, h8, h9, efr ▸ h10, edt ▸ h11, g1, h13, h14, h15, h16, h17,
    carry_early _ h18 rfl (by rw [hl]; decide) (by simp [number]), h19⟩

theorem settle_step [varve.Ext] {H st π id signer m r x} {b : Slice U8} {ps : Slice log.Post}
    (w : World H st π id signer m r) (hl : m.last = some .answer)
    (h : Reads H st (dig r.context) 4 r.keys b ps.val x) :
    session.Member.settle r st id ps b ⦃ o => Outcome H st π id signer m r x o ⦄ := by
  obtain ⟨fr, s, efr, hf⟩ := w.frame (by rw [hl]; decide)
  have h12 : r.held.val.map heldV = (present (rising (members (env H st π) m)) m.held).map (viewOf H st π m m.tally) :=
    w.holds.2.2.2.2.2.2.2.2.2.2.2.1.trans (if_pos (by rw [hl]; decide))
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := setup_sizes w.ok
  have big := w.big
  unfold session.Member.settle
  rw [efr]
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind (settle_spec fr _ ps b (h.came a1) (fun z hz => by
      obtain ⟨y, hy, e⟩ := held_in h12 z hz
      have := (mem_committee a1).1 (dom_sub _ (mem_rising.1 (mem_present.1 hy).1))
      rw [show z.dealer.val = y.1.val from (congrArg (·.1) e).symm]; omega)
    (reopenV H (dig fr.run) (nats fr.members.val) (fr.keys.val.map octets) s) fun z hz j hj c t lt => by
      obtain ⟨y, hy, e⟩ := held_in h12 z hz
      have jm : j.val ∈ numbers (m.tally y.1).2 :=
        by
        rw [show numbers _ = words z.complaints from congrArg (·.2.2.2.2.2.2) e]; exact List.mem_map_of_mem hj
      obtain ⟨i, hi, ei⟩ := List.mem_map.1 jm
      have im := ((w.inv.told _).1 i (mem_rising.1 hi)).1
      obtain ⟨i3, i4⟩ := (mem_committee a1).1 (dom_sub _ im)
      obtain ⟨q1, q2⟩ := sums_rows (show z.sums.val.map words = _ from (congrArg (·.2.2.2.1) e).symm)
      have lp : z.parts.val.length = st.n.val := by simpa [parties_length, viewOf, heldV] using congrArg (·.2.2.1.length) e.symm
      refine spec_mono (reopen_is w.calls fr z.dealer j _ _ c t hf.single (by
          rw [hf.members, show z.dealer.val = y.1.val from (congrArg (·.1) e).symm]
          exact List.mem_map_of_mem (mem_present.1 hy).1)
        (by rw [hf.members, ← ei]; exact List.mem_map_of_mem (mem_rising.2 im)) (by rw [deref_eq]; exact q1)
        (by rw [q2, skip, hf.zero, hf.deg]; simp [responses, following_length]) (by
          rw [q2]; intro u hu
          obtain ⟨_, -, rfl⟩ := List.mem_map.1 hu
          simp) w.laws hf.keys hf.valid (by omega) (by rw [deref_eq, slice_val]; omega) (by omega)) fun o ho => ?_
      have := congrArg Option.isSome ho
      rw [Option.isSome_map, Option.isSome_map, deref_eq] at this
      exact this) ?_; rintro held g
  rw [slice_val r.held, h12, List.map_map, Function.comp_def, List.map_congr_left fun y hy => settled_eq w.calls w.laws w.ok w.inv hl h hf hy] at g
  refine efr ▸ file_step w (.inr (by rw [hl]; rfl)) _ ⟨held⟩ g ?_
  unfold next _root_.Seed.Session.round
  rw [hl]
  rfl

end Refine.Seed.Session.Proof
