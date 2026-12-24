import Refine.Seed.Proof.Session.Join

/-! # The step that counts the echoes and shows a point of the coin -/

namespace Refine.Seed.Session.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Session Classical
open Finset Refine.Seed.Proof Rust Result ControlFlow
open _root_.Seed (through hankel)
open _root_.Seed.Session (Member Point Pairs dom members dealers missing nodes runOf)
attribute [local irreducible] rising List.ofFn

open _root_.Seed.Session (share column Whole echoCtx)

variable [varve.Ext] {H : Calls} {st : setup.Setup} {π : Process} {id : setup.Identity} {signer : ext.SigningKey}
  {m : Member (model st) (types st)} {r : session.Member} {x : F → Option Log.Message} {b : Slice U8} {ps : Slice log.Post}

/-- A post with no parts of the machine's body gives the outcome, once the member holds the next state. -/
theorem World.say (w : World H st π id signer m r) {m' y} (en : next H st π m x = some (m', y)) (r' : session.Member)
    (step : session.Step) (ctx : Std.Array U8 48#usize) (body : Slice U8) (h1 : r'.me = r.me) (h2 : r'.hedge = r.hedge)
    (hs : step ≠ .Join → step ≠ .Show → r'.signer = some signer) (h3 : stepNumber (some step) = number m'.last)
    (h4 : dig ctx = contextOf st y.1) (h5 : nats body.val = bodyBytes H st π m' y.2.1) (h6 : partsBytes H st π m' y = [])
    (hb : body.val.length ≤ 2 ^ 50) :
    session.Member.post r' id step ctx body (Std.Array.empty _).to_slice ⦃ o =>
      o.2 = { r' with last := some step, context := ctx } ∧
      ∀ r2, Holds H st π m' r2 → Outcome H st π id signer m r x (o.1, r2) ⦄ :=
  spec_mono (w.post m' y r' step ctx body _ h1 h2 hs h3 h4 h5 (by rw [no_parts, h6]; rfl) hb (by rw [no_parts]; simp)
    (by rw [no_parts]; simp)) fun _ h => ⟨h.1, fun _ k => outcome_some en k h.2⟩

/-- Under the ring of the run, only members post. -/
theorem Reads.member {run step c} {k : setup.Keyring} (h : Reads H st run step k b ps.val x) (hn : st.n.val ≤ 128)
    (hk : RingIs H st π m k c) {p : log.Post} (hp : p ∈ ps.val) : pt p.sender ∈ members (env H st π) m := by
  have := h.signed p hp
  unfold Log.signedBy at this
  cases e : (nats k.parties.val).idxOf? p.sender.val with
  | none => simp [e] at this
  | some i =>
    have mem : p.sender.val ∈ words k.parties := by
      by_contra c; rw [List.idxOf?_eq_none_iff.2 (show _ ∉ nats _ from c)] at e; cases e
    rw [hk.1] at mem
    obtain ⟨y, hy, e'⟩ := List.mem_map.1 mem
    rw [pt, fv, ← e', cast_val]
    exact mem_rising.1 (mem_present.1 hy).1

omit [varve.Ext] in
/-- The members whose posts pass a test are as many as these posts. -/
theorem Reads.card {run step} {k : setup.Keyring} (h : Reads H st run step k b ps.val x) (hn : st.n.val ≤ 128) {S : Finset F}
    (g : log.Post → Bool) (hS : ∀ j, j ∈ S ↔ ∃ p ∈ ps.val, g p ∧ pt p.sender = j) :
    rising S = (ps.val.filter g).map fun p => pt p.sender :=
  rising_eq ((h.rises hn).sublist (List.filter_sublist.map _)) fun j => by
    simp only [hS, List.mem_map, List.mem_filter, and_assoc]

omit [varve.Ext] in
theorem mix_ones (D : Finset F) (y : F → Fin 246 → F) :
    mix (List.replicate #D 1) ((rising D).map fun i => List.ofFn (y i)) 246 = List.ofFn (∑ i ∈ D, y i) := by
  refine congrArg List.ofFn (funext fun c => ?_)
  rw [Finset.sum_apply, ← rising_toFinset D, List.sum_toFinset _ (rising_rises D).nodup, ← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by simp only [List.length_ofFn, List.length_map, rising_toFinset]) fun k h1 h2 => ?_
  have : k < #D := by rwa [List.length_map, rising_length] at h2
  simp only [List.getElem_ofFn, Fin.getElem_fin, List.getElem_map, rising_toFinset]
  rw [List.getD_eq_getElem _ _ (by simpa using this), List.getElem_replicate, one_mul, ← List.append_nil (List.ofFn _)]
  exact getD_ofFn' _ _ c

omit [varve.Ext] in
theorem flatMap_if {α β : Type} (l : List α) (p : α → Bool) (g : α → List β) :
    l.flatMap (fun a => if p a then g a else []) = (l.filter p).flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [List.filter_cons, h, ih]

omit [varve.Ext] in
/-- The tails of all rows are those of the keyed rows, by rank. -/
theorem tails_eq (h : PlanOk st.plan) (y : Pairs (model st)) :
    ((rows st).flatMap fun v => List.ofFn (y v).1.2) = (List.range st.plan.count.val).flatMap fun k =>
      ((padsList y).drop (padAt st.plan (st.plan.first.val + k * st.plan.every.val) + 21)).take 205 := by
  obtain ⟨-, -, l3, l4, -⟩ := layout _ h
  have e : (List.range' 1 (rowsOf st.plan)).filter (fun u => (rankOf st.plan u).isSome) =
      (List.range st.plan.count.val).map fun k => st.plan.first.val + k * st.plan.every.val := by
    have s1 := (List.pairwise_lt_range' (s := 1) (n := rowsOf st.plan) 1).filter fun u => (rankOf st.plan u).isSome
    have s2 : ((List.range st.plan.count.val).map fun k => st.plan.first.val + k * st.plan.every.val).Pairwise (· < ·) :=
      List.pairwise_map.2 (List.pairwise_lt_range.imp fun c => by
        have := Nat.mul_lt_mul_of_pos_right c (show 0 < st.plan.every.val from h.2.2.2.2.2.2.1); omega)
    refine List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => by omega) s1 s2
      ((List.perm_ext_iff_of_nodup (s1.imp ne_of_lt) (s2.imp ne_of_lt)).2 fun u => ?_)
    simp only [List.mem_filter, List.mem_range'_1, List.mem_map, List.mem_range, Option.isSome_iff_exists]
    exact ⟨fun ⟨_, k, hk⟩ => ⟨k, ((l3 u k).1 hk).1, ((l3 u k).1 hk).2.symm⟩, fun ⟨k, h1, h2⟩ => by
      have := (l3 u k).2 ⟨h1, h2.symm⟩
      have := l4 u k this
      exact ⟨by unfold rowsOf; omega, k, ‹_›⟩⟩
  rw [← List.flatMap_map (g := fun u => ((padsList y).drop (padAt st.plan u + 21)).take 205), ← e, ← flatMap_if,
    List.range'_eq_map_range, List.flatMap_map, rows_eq h, List.flatMap_map]
  refine List.flatMap_congr fun k hk => ?_
  obtain ⟨v, rfl⟩ : ∃ v : Rows st, v.val = k := ⟨rowAt st k, rowAt_val h (List.mem_range.1 hk)⟩
  obtain ⟨Q, q⟩ := pads_drop h y v []
  have l : (List.ofFn (y v).1.2).length = padLen st.plan (v.val + 1) - 21 := List.length_ofFn
  rw [List.append_nil] at q
  rw [rowAt_self, Nat.add_comm 1, ← List.drop_drop, q]
  unfold padList
  rw [List.append_assoc, List.drop_left' (l₁ := List.ofFn (n := 21) (y v).1.1) List.length_ofFn]
  unfold padLen at l
  split_ifs at l ⊢
  · exact (List.take_left' l).symm
  · exact List.length_eq_zero_iff.1 l

omit [varve.Ext] in
theorem tails_is (hs : SetupOk st) (r : session.Member) (hd : table.Head) {D : Finset F} {Y : F → (model st).Row}
    (h1 : words hd.dealers = numbers D) (h2 : Are r.shares.val ((rising D).map fun i => rowList (Y i))) (h3 : st.t.val ≤ #D) :
    session.Member.tails r st hd ⦃ z => Is z.val.val ((rows st).flatMap fun v =>
      List.ofFn (through (low st.t.val D) (fun i => (Y i).1) 0 v).1.2) ⦄ := by
  have big := usize_big
  have hp := hs.2.2.2.2
  have L := pairsLen_le hp
  have R := rows_le hp
  have E := pairsLen_eq st
  have hW := width21
  have hT : setup.TAIL.val = 205 := by unfold setup.TAIL; rfl
  have hc := hp.2.2.2.1
  obtain ⟨-, -, l3, l4, -⟩ := layout _ hp
  unfold session.Member.tails session.Member.tails_loop
  (try dsimp only); refine spec_bind (rows_call hp) ?_; rintro i hi
  step as ⟨i1, hi1⟩
  (try dsimp only); refine spec_bind (pad_at_call hp i1 (by omega) (by omega)) ?_; rintro i2 hi2
  rw [hi1, hi] at hi2
  (try dsimp only); refine spec_bind (column_is hs r hd 0#u16 i2 h1 h2 h3 (by omega)) ?_; rintro col hcol
  rw [pairsList_eq, List.take_left' ((pads_length hp _).trans hi2.symm), show fv 0#u16 = 0 from rfl] at hcol
  have lc := hcol.len.trans (pads_length hp _)
  rw [tails_eq hp]
  generalize padsList _ = P at *
  step as ⟨i3, hi3⟩
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (index_loop _ (fun k (t : alloc.vec.Vec U16) => t.val.length = 205 * k ∧ Is t.val ((List.range k).flatMap fun k =>
    (P.drop (padAt st.plan (st.plan.first.val + k * st.plan.every.val) + 21)).take 205)) (fun t => Is t.val _) _ _ _ (by simp)
    ⟨rfl, Is.nil⟩ ?_ ?_) fun t ht => ret ht
  · rintro k it it' t hk e ⟨a1, a2⟩
    unfold session.Member.tails_loop.body
    simp only [e]
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    (try dsimp only); refine spec_bind (keyed_call hp k hk.le) ?_; rintro u hu
    have rk := (l3 u.val k.val).2 ⟨hk, hu⟩
    obtain ⟨u1, u2⟩ := l4 _ _ rk
    (try dsimp only); refine spec_bind (pad_at_call hp u u1 (by unfold rowsOf; omega)) ?_; rintro a ha
    obtain ⟨w, hw⟩ : ∃ w, u.val = w + 1 := ⟨u.val - 1, by omega⟩
    have s1 := padAt_succ hp w
    have s2 := padAt_mono hp (k := w + 1) (l := rowsOf st.plan) (by unfold rowsOf; omega)
    rw [← hw, padLen, rk] at s1
    rw [← hw] at s2
    simp only [Option.isSome_some, if_true] at s1
    step as ⟨f, hf⟩
    step as ⟨g, hg⟩
    step as ⟨s, e1, e2⟩
    (try dsimp only); refine spec_bind (extend16 t s (by scalar_tac)) ?_; rintro t1 e3
    refine ret ⟨_, rfl, by rw [e3, List.length_append]; scalar_tac, ?_⟩
    have := hcol.slice f.val g.val
    rw [← e1, show g.val - f.val = 205 by omega, hf, hW, ha, hu] at this
    rw [e3, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact a2.append this
  · rintro it it' t e ⟨-, a⟩
    unfold session.Member.tails_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, a⟩

/-- From step 5 to step 7 the member holds points exactly if it is whole. -/
theorem shares_of (w : World H st π id signer m r) (h5 : 5 ≤ number m.last) (h7 : number m.last ≤ 7) :
    (r.shares.val.isEmpty = true ↔ ¬ Whole (env H st π) m) ∧ (Whole (env H st π) m →
      Are r.shares.val ((rising (dealers (env H st π) m)).map fun i => rowList ((share m i).getD 0))) := by
  have e := w.holds.2.2.2.2.2.2.2.2.2.2.2.2.1
  have := w.inv.dealt h5
  have := setup_sizes w.ok
  by_cases c : Whole (env H st π) m
  · rw [if_pos ⟨h5, h7, c⟩] at e
    have l := congrArg List.length e
    simp only [List.length_map, rising_length] at l
    exact ⟨⟨fun a => by rw [List.isEmpty_iff.1 a, List.length_nil] at l; omega, fun a => absurd c a⟩,
      fun _ => by rw [Are, e, List.map_map]; rfl⟩
  · rw [if_neg fun a => c a.2.2] at e
    exact ⟨⟨fun _ => c, fun _ => by simpa using e⟩, fun a => absurd a c⟩

theorem coin_step  (w : World H st π id signer m r) (hl : m.last = some .echo)
    (h : Reads H st (dig r.context) 6 r.keys b ps.val x) :
    session.Member.coin r st id ps b ⦃ o => Outcome H st π id signer m r x o ⦄ := by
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
  have n6 : number m.last = 6 := by rw [hl]; rfl
  obtain ⟨s1, s2⟩ := shares_of w (by omega) (by omega)
  have dl := w.inv.dealt (by omega)
  have h3' : dig r.context = echoCtx (planOf H st π m) (env H st π) m := by rw [h3, _root_.Seed.Session.context, hl]; rfl
  obtain ⟨S, c1, c2, c3⟩ : ∃ S : Finset F, (#S < st.t.val → next H st π m x = none) ∧ (¬ #S < st.t.val → next H st π m x =
      _root_.Seed.Session.plain { m with last := some .coin, passed := true } (.echoed (echoCtx (planOf H st π m) (env H st π) m))
        (.coin (if Whole (env H st π) m then some (∑ i ∈ dealers (env H st π) m, ((share m i).getD 0).2) else none))) ∧
      ∀ j, j ∈ S ↔ j ∈ members (env H st π) m ∧ ∃ a, inboxOf H st π m x j = some (.echo, a) := by
    unfold next _root_.Seed.Session.round
    rw [hl]
    exact ⟨_, fun c => if_pos c, fun c => if_neg c, fun j => mem_filter⟩
  have cS := h.card a1 (S := S) (fun p => p.parts.val = [] ∧ spanOf b.val p.body = []) fun j => by
    rw [c3]
    simp only [inboxOf, bodyOf, hl, Option.bind_eq_some_iff, h.inbox, Option.ite_none_right_eq_some, decide_eq_true_eq]
    constructor
    · rintro ⟨-, a, -, ⟨p, hp, e, rfl⟩, c, -⟩
      exact ⟨p, hp, ⟨by simpa [msgOf] using c.1, c.2⟩, e⟩
    · rintro ⟨p, hp, c, rfl⟩
      exact ⟨h.member a1 h9 hp, _, _, ⟨p, hp, rfl, rfl⟩, ⟨by simp [msgOf, c.1], c.2⟩, rfl⟩
  unfold session.Member.coin
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind (log_claim.2.1.2.2.2.2.2 ps b _ fun p hp => (h.within p hp).1) ?_; rintro i hi
  rw [no_bytes, List.countP_eq_length_filter, ← List.length_map (f := fun p => pt p.sender), show nats ([] : List U8) = [] from rfl,
    ← cS, rising_length] at hi
  split
  · have := outcome_none (id := id) (signer := signer) (r := r) (c1 (by scalar_tac))
    rw [refusal, n6] at this
    exact ret this
  have en := c2 (by scalar_tac)
  have fin : ∀ (o : Option session.Carry) (body : Slice U8), (if st.plan.count.val ≠ 0 then ∃ c ∈ o,
      CarryIs H st π { m with last := some .coin, passed := true } c else o = none) → body.val.length ≤ 2 ^ 20 →
      nats body.val = ((if Whole (env H st π) m then some (∑ i ∈ dealers (env H st π) m, ((share m i).getD 0).2) else none).map
        fun y => packF (List.ofFn (n := 246) y)).getD [] →
      session.Member.post { r with carry := o } id .Coin r.context body (Std.Array.empty _).to_slice ⦃ o =>
        Outcome H st π id signer m r x o ⦄ := fun o body b1 b2 b3 => by
    refine spec_mono (w.say en _ .Coin r.context body rfl rfl (fun _ _ => by rw [h8, hk]; rfl) rfl h3' b3 rfl (by omega))
      fun o ⟨b4, b5⟩ => b5 _ ?_
    rw [b4]
    unfold Holds
    simp only [number, Nat.reduceLeDiff, Nat.reduceEqDiff, le_refl, reduceIte, false_and, true_and, and_false, and_true, or_self,
    false_or, or_false, true_or, or_true, and_self]
    exact ⟨h1, rfl, h3', h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, b1, h19⟩
  split
  · rename_i c
    have c := s1.1 c
    refine fin r.carry _ ?_ (by simp) (by rw [if_neg c]; rfl)
    split_ifs at h18 ⊢
    · obtain ⟨y, e, b1, b2, b3, b4, b5, b6⟩ := h18
      refine ⟨y, e, b1, b2, b3, b4, b5, ?_⟩
      rw [b6, n6, if_neg (by omega), if_pos (by simp [number]), _root_.Seed.Session.carry, if_neg fun a => c a.2]; rfl
    · exact h18
  rename_i c
  have c : Whole (env H st π) m := by by_contra a; exact c (s1.2 a)
  have s2 := s2 c
  have ls : r.shares.val.length = #(dealers (env H st π) m) := by rw [s2.len, List.length_map, rising_length]
  have dn := card_le_card (dom_sub (st := st) m.counted)
  rw [card_committee a1] at dn
  replace dn : #(dealers (env H st π) m) ≤ st.n.val := dn
  (try dsimp only); refine spec_bind (alloc.vec.from_elem_spec core.clone.CloneU16 1#u16 _ rfl) ?_; rintro ones ⟨e1, -⟩
  (try dsimp only); refine spec_bind (first_spec _) ?_; rintro all e2
  (try dsimp only); refine spec_bind (pairs_len_call hp) ?_; rintro i3 hi3
  (try dsimp only); refine spec_bind coin_call ?_; rintro i4 hi4
  (try dsimp only); refine spec_bind (combine_is ones.slice r.shares.slice all.slice i3 i4 (k := #(dealers (env H st π) m))
    (lw := List.replicate #(dealers (env H st π) m) 1) (by
      rw [slice_val, e1, vec_len_val, ls, Is, nats, residues, List.map_replicate, List.map_replicate]; rfl) s2
    (by rw [slice_val, e2, vec_len_val, ls]) (by omega) (by simp) (by simp [rising_length]) (fun y hy => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_take hy)
      rw [row_length hp, dealtLen]; omega) (by omega)) ?_; rintro v hv
  rw [List.take_of_length_le (by simp [rising_length]), List.map_map, hi3, hi4, List.map_congr_left (g := fun i =>
    List.ofFn (n := 246) ((share m i).getD 0).2) fun i _ => by
      rw [Function.comp, rowList_eq, List.drop_left' (pairs_length hp _)],
    mix_ones _ fun i => ((share m i).getD 0).2] at hv
  (try dsimp only); refine spec_bind (packed_is v.slice hv (by rw [List.length_ofFn]; unfold packedLen; omega)) ?_; rintro body hb
  obtain ⟨hd, e3, e4⟩ := Option.map_eq_some_iff.1 h14
  unfold session.Member.keep_tails
  rw [e3]
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  simp only [bind_assoc]
  (try dsimp only); refine spec_bind (tails_is w.ok r hd (congrArg (·.2.2.1) e4) s2 dl) ?_; rintro tl htl
  have lb : body.val.length ≤ 2 ^ 20 := by rw [← Rust.nats_length, hb, packF_length, List.length_ofFn]; unfold packedLen; omega
  rw [← e3]
  rcases ec : r.carry with _ | y
  · simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    refine fin none _ ?_ lb (by rw [if_pos c]; exact hb)
    rw [ec] at h18
    split_ifs at h18 ⊢
    · obtain ⟨_, e, -⟩ := h18; cases e
    · rfl
  · simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    refine fin _ _ ?_ lb (by rw [if_pos c]; exact hb)
    rw [ec] at h18
    split_ifs at h18 ⊢
    obtain ⟨y', e, b1, b2, b3, b4, b5, -⟩ := h18
    obtain rfl := Option.some.inj e
    refine ⟨_, rfl, b1, b2, b3, b4, b5, ?_⟩
    rw [if_pos (by simp [number]), _root_.Seed.Session.carry, if_pos ⟨rfl, c⟩]; exact htl

end Refine.Seed.Session.Proof
