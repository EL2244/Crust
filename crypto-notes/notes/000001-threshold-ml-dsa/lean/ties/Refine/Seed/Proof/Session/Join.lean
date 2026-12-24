import Refine.Seed.Proof.Session.Sharing
import Refine.Seed.Proof.Session.Start

/-! # The step that reads the joins and deals -/

namespace Refine.Seed.Session.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Session Classical
open Finset Refine.Seed.Proof Rust Result ControlFlow
open _root_.Seed (through hankel)
open _root_.Seed.Session (Member Point Pairs dom members dealers missing nodes runOf)
attribute [local irreducible] rising

open _root_.Seed.Session (pairs dealing)

variable [varve.Ext] {H : Calls} {st : setup.Setup} {π : Process} {id : setup.Identity} {signer : ext.SigningKey}
  {m : Member (model st) (types st)} {r : session.Member} {x : F → Option Log.Message} {b : Slice U8} {ps : Slice log.Post}

omit [varve.Ext] in
theorem take_succ {α : Type} (l : List α) {k : ℕ} (h : k < l.length) : l.take (k + 1) = l.take k ++ [l[k]] :=
  List.take_succ_eq_append_getElem h

/-- Sender and body of each post whose body is a valid key and extra more bytes. -/
def _root_.Refine.Seed.Session.joinList (H : Calls) (extra : ℕ) (b : List U8) (ps : List log.Post) : List ℕ :=
  (ps.filter fun p => (spanOf b p.body).length = 1568 + extra ∧ H.kemValid ((spanOf b p.body).take 1568)).flatMap
    fun p => p.sender.val :: spanOf b p.body

theorem joins_spec (valid : ∀ k, ext.kem_key_valid k ⦃ y => y = H.kemValid (nats k.val) ⦄) (big : 2 ^ 63 ≤ Usize.max)
    (extra : Usize) (he : extra.val ≤ 2 ^ 20) (hl : ps.val.length ≤ 128) (hw : ∀ p ∈ ps.val, Within b.val p.body)
    (hs : ∀ p ∈ ps.val, p.sender.val < 256) :
    count.joins extra ps b ⦃ l => nats l.val = joinList H extra.val b.val ps.val ⦄ := by
  have := capsule_val
  unfold count.joins count.joins_loop joinList
  generalize hg : (fun p : log.Post => decide ((spanOf b.val p.body).length = 1568 + extra.val ∧
    H.kemValid ((spanOf b.val p.body).take 1568))) = g
  refine index_loop _ (fun k (y : alloc.vec.Vec U8) =>
    nats y.val = ((ps.val.take k).filter g).flatMap (fun p => p.sender.val :: spanOf b.val p.body) ∧ y.val.length ≤ k * 2 ^ 21)
    (fun y : alloc.vec.Vec U8 => nats y.val = (ps.val.filter g).flatMap (fun p => p.sender.val :: spanOf b.val p.body)) _ _ _ (by simp)
    ⟨rfl, by simp⟩ ?_ ?_
  · rintro k it it' js hk e ⟨a3, a6⟩
    have hk : k.val < ps.val.length := by simpa using hk
    have mem := List.getElem_mem hk
    unfold count.joins_loop.body
    simp only [e]
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    step as ⟨p, hp⟩
    step as ⟨p', hp'⟩
    subst hp hp'
    (try dsimp only); refine spec_bind (cut_span b _ (hw _ mem)) ?_; rintro body hb
    have lb : body.val.length = (spanOf b.val ps.val[k.val].body).length := by rw [← hb, Rust.nats_length]
    step as ⟨i2, hi2⟩
    rw [take_succ _ hk, List.filter_append]
    have no : ¬ g ps.val[k.val] → ∃ s', (cont (it', js) : ControlFlow _ (alloc.vec.Vec U8)) = cont (it', s') ∧
        nats s'.val = ((ps.val.take k).filter g ++ [ps.val[k.val]].filter g).flatMap
          (fun p => p.sender.val :: spanOf b.val p.body) ∧ s'.val.length ≤ (k.val + 1) * 2 ^ 21 := fun c =>
      ⟨_, rfl, by rw [List.filter_cons_of_neg c, List.filter_nil, List.append_nil]; exact ⟨a3,
        a6.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩⟩
    split
    · rename_i c
      have c : body.val.length = 1568 + extra.val := by scalar_tac
      step as ⟨s, e1, e2⟩
      have es : nats s.val = (spanOf b.val ps.val[k.val].body).take 1568 := by rw [e1, nats_slice, hb, this]; rfl
      (try dsimp only); refine spec_bind (valid s) ?_; rintro v hv
      rw [es] at hv
      split
      · rename_i d
        step as ⟨p3, hp3⟩
        step as ⟨js1, e8⟩
        (try dsimp only); refine spec_bind (extend_spec js1 body (by simp [e8]; omega)) ?_; rintro js2 e9
        refine ret ⟨_, rfl, ?_⟩
        rw [List.filter_cons_of_pos (by rw [← hg]; simp only [decide_eq_true_eq]; exact ⟨lb ▸ c, hv ▸ d⟩), List.filter_nil]
        simp only [List.flatMap_append, List.flatMap_singleton, e9, e8, nats_append, a3, hp3, hb, List.length_append,
          List.length_singleton, List.append_assoc]
        exact ⟨by simp [nats, cast8' _ (hs _ mem)], by omega⟩
      · rename_i d
        exact ret (no (by rw [← hg]; simp only [decide_eq_true_eq]; exact fun a => d (hv ▸ a.2)))
    · rename_i c
      exact ret (no (by rw [← hg]; simp only [decide_eq_true_eq]; exact fun a => c (by scalar_tac)))
  · rintro it it' js e ⟨a3, -⟩
    unfold count.joins_loop.body
    simp only [e, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at a3
    exact ⟨_, rfl, a3⟩

theorem frame_spec (hH : CallsAre H) (big : 2 ^ 63 ≤ Usize.max) (n : Usize) (ctx : Std.Array U8 48#usize) (extra : Usize)
    (he : extra.val ≤ 2 ^ 20) (hl : ps.val.length ≤ 128) (hw : ∀ p ∈ ps.val, Within b.val p.body)
    (hs : ∀ p ∈ ps.val, p.sender.val < 256) :
    count.frame n ctx extra ps b ⦃ fr =>
      let G := ps.val.filter fun p => (spanOf b.val p.body).length = 1568 + extra.val ∧ H.kemValid ((spanOf b.val p.body).take 1568)
      fr.n = n ∧ fr.sharings.val = [] ∧ fr.members.val = G.map (·.sender) ∧
      fr.keys.val.map octets = G.map (fun p => (spanOf b.val p.body).take 1568) ∧
      dig fr.run = H.run (dig ctx) (G.flatMap fun p => p.sender.val :: spanOf b.val p.body) ⦄ := by
  have := capsule_val
  unfold count.frame count.frame_loop
  generalize hg : (fun p : log.Post => decide ((spanOf b.val p.body).length = 1568 + extra.val ∧
    H.kemValid ((spanOf b.val p.body).take 1568))) = g
  refine spec_bind (index_loop _ (fun k (y : alloc.vec.Vec U16 × alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec U8) =>
    y.1.val = ((ps.val.take k).filter g).map (·.sender) ∧
    y.2.1.val.map octets = ((ps.val.take k).filter g).map (fun p => (spanOf b.val p.body).take 1568) ∧
    nats y.2.2.val = ((ps.val.take k).filter g).flatMap (fun p => p.sender.val :: spanOf b.val p.body) ∧
    y.1.val.length ≤ k ∧ y.2.1.val.length ≤ k ∧ y.2.2.val.length ≤ k * 2 ^ 21)
    (fun y => y.1.val = (ps.val.filter g).map (·.sender) ∧
    y.2.1.val.map octets = (ps.val.filter g).map (fun p => (spanOf b.val p.body).take 1568) ∧
    nats y.2.2.val = (ps.val.filter g).flatMap (fun p => p.sender.val :: spanOf b.val p.body)) _ _ _ (by simp)
    ⟨rfl, rfl, rfl, by simp, by simp, by simp⟩ ?_ ?_) ?_
  · rintro k it it' ⟨ms, ks, js⟩ hk e ⟨a1, a2, a3, a4, a5, a6⟩
    have hk : k.val < ps.val.length := by simpa using hk
    dsimp only at a1 a2 a3 a4 a5 a6
    have mem := List.getElem_mem hk
    unfold count.frame_loop.body
    simp only [e]
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    step as ⟨p, hp⟩
    step as ⟨p', hp'⟩
    subst hp hp'
    (try dsimp only); refine spec_bind (cut_span b _ (hw _ mem)) ?_; rintro body hb
    have lb : body.val.length = (spanOf b.val ps.val[k.val].body).length := by rw [← hb, Rust.nats_length]
    step as ⟨i2, hi2⟩
    rw [take_succ _ hk, List.filter_append]
    have no : ¬ g ps.val[k.val] → ∃ s', (cont (it', ms, ks, js) : ControlFlow _ (alloc.vec.Vec U16 ×
        alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec U8)) = cont (it', s') ∧
        s'.1.val = ((ps.val.take k).filter g ++ [ps.val[k.val]].filter g).map (·.sender) ∧
        s'.2.1.val.map octets = ((ps.val.take k).filter g ++ [ps.val[k.val]].filter g).map (fun p => (spanOf b.val p.body).take 1568) ∧
        nats s'.2.2.val = ((ps.val.take k).filter g ++ [ps.val[k.val]].filter g).flatMap
          (fun p => p.sender.val :: spanOf b.val p.body) ∧
        s'.1.val.length ≤ k.val + 1 ∧ s'.2.1.val.length ≤ k.val + 1 ∧ s'.2.2.val.length ≤ (k.val + 1) * 2 ^ 21 := fun c =>
      ⟨_, rfl, by rw [List.filter_cons_of_neg c, List.filter_nil, List.append_nil]; exact ⟨a1, a2, a3, a4.trans (Nat.le_succ _), a5.trans (Nat.le_succ _),
        a6.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩⟩
    split
    · rename_i c
      have c : body.val.length = 1568 + extra.val := by scalar_tac
      step as ⟨s, e1, e2⟩
      have es : nats s.val = (spanOf b.val ps.val[k.val].body).take 1568 := by rw [e1, nats_slice, hb, this]; rfl
      (try dsimp only); refine spec_bind (CallsAre.kemValid_is hH s) ?_; rintro v hv
      rw [es] at hv
      split
      · rename_i d
        step as ⟨p2, hp2⟩
        step as ⟨ms1, e3⟩
        step as ⟨s1, e4, e5⟩
        step as ⟨v1, e6⟩
        step as ⟨ks1, e7⟩
        step as ⟨p3, hp3⟩
        step as ⟨js1, e8⟩
        (try dsimp only); refine spec_bind (extend_spec js1 body (by simp [e8]; omega)) ?_; rintro js2 e9
        refine ret ⟨_, rfl, ?_⟩
        rw [List.filter_cons_of_pos (by rw [← hg]; simp only [decide_eq_true_eq]; exact ⟨lb ▸ c, hv ▸ d⟩), List.filter_nil]
        simp only [List.map_append, List.flatMap_append, List.map_singleton, List.flatMap_singleton, e3, e7, e9, e8,
          nats_append, a1, a2, a3, hp2, hp3, hb, octets, e6, e4, ← e1, es, List.length_append, List.length_singleton,
          List.append_assoc, true_and]
        refine ⟨by simp [nats, cast8' _ (hs _ mem)], by rw [← a1]; omega, by omega, by omega⟩
      · rename_i d
        exact ret (no (by rw [← hg]; simp only [decide_eq_true_eq]; exact fun a => d (hv ▸ a.2)))
    · rename_i c
      exact ret (no (by rw [← hg]; simp only [decide_eq_true_eq]; exact fun a => c (by scalar_tac)))
  · rintro it it' ⟨ms, ks, js⟩ e ⟨a1, a2, a3, -⟩
    unfold count.frame_loop.body
    simp only [e, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at a1 a2 a3
    exact ⟨_, rfl, a1, a2, a3⟩
  rintro ⟨ms, ks, js⟩ ⟨a1, a2, a3⟩
  (try dsimp only); refine spec_bind (CallsAre.run_is hH ctx _) ?_; rintro a ha
  exact ret ⟨rfl, rfl, a1, a2, by rw [ha, deref_eq, slice_val]; exact congrArg _ a3⟩

theorem keyring_spec (hH : CallsAre H) (ms : Slice U16) (a : Usize) (hl : ps.val.length ≤ 128)
    (hw : ∀ p ∈ ps.val, Within b.val p.body)
    (h : ∀ p ∈ ps.val, p.sender.val ∈ nats ms.val → a.val + 2592 ≤ (spanOf b.val p.body).length) :
    session.keyring ms a ps b ⦃ k =>
      let L := ps.val.filterMap fun p => if p.sender.val ∈ nats ms.val then
        (H.phaseKey (((spanOf b.val p.body).drop a.val).take 2592)).map (p.sender.val, ·) else none
      words k.parties = L.map (·.1) ∧ k.keys.val = L.map (·.2) ⦄ := by
  have big := usize_big
  have hV : wire.VERIFYING.val = 2592 := by unfold wire.VERIFYING; rfl
  unfold session.keyring session.keyring_loop setup.Keyring.new
  generalize hg : (fun p : log.Post => if p.sender.val ∈ nats ms.val then
    (H.phaseKey (((spanOf b.val p.body).drop a.val).take 2592)).map (p.sender.val, ·) else none) = g
  simp only [bind_tc_ok]
  refine index_loop _ (fun k (y : setup.Keyring) => words y.parties = ((ps.val.take k).filterMap g).map (·.1) ∧
    y.keys.val = ((ps.val.take k).filterMap g).map (·.2)) _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
  · rintro k it it' y hk e ⟨a1, a2⟩
    have hk : k.val < ps.val.length := by simpa using hk
    have mem := List.getElem_mem hk
    unfold session.keyring_loop.body
    simp only [e]
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    step as ⟨p, hp⟩
    subst hp
    (try dsimp only); refine spec_bind (place_spec ms _) ?_; rintro o ho
    have eo := place_none ho
    rw [take_succ _ hk, List.filterMap_append]
    split
    · rename_i c
      have c : ps.val[k.val].sender.val ∈ nats ms.val := by cases o <;> simp_all
      have w := hw _ mem
      have l := h _ mem c
      rw [span_length w] at l
      obtain ⟨w1, w2⟩ := w
      step as ⟨p, hp⟩
      subst hp
      step as ⟨f, hf⟩
      step as ⟨t, ht⟩
      step as ⟨s, e1, e2⟩
      (try dsimp only); refine spec_bind (CallsAre.phaseKey_is hH s) ?_; rintro o2 ho2
      have es : nats s.val = ((spanOf b.val ps.val[k.val].body).drop a.val).take 2592 := by
        rw [e1, ← span_slice, nats_slice, nats_slice, List.drop_take, List.take_take, List.drop_drop, ht, hf, hV]
        congr 1; omega
      have eg : g ps.val[k.val] = o2.map (ps.val[k.val].sender.val, ·) := by rw [← hg, ho2, es]; exact if_pos c
      rw [List.filterMap_cons, eg]
      cases o2 with
      | none => exact ret ⟨_, rfl, by simpa using a1, by simpa using a2⟩
      | some key =>
        step as ⟨p, hp⟩
        have l1 := congrArg List.length a1
        have l2 := congrArg List.length a2
        have := List.length_filterMap_le g (ps.val.take k.val)
        simp only [words, Rust.nats_length, List.length_map, List.length_take] at l1 l2 this
        (try dsimp only); refine spec_bind (log_claim.2.1.1.2.1 y p.sender key (l1.trans l2.symm) (by simp only [alloc.vec.Vec.length]; omega)) ?_; rintro y1 ⟨e3, e4⟩
        exact ret ⟨_, rfl, by rw [words, e3, nats_append, hp]; simpa [nats, words] using a1, by rw [e4, a2]; simp⟩
    · rename_i c
      have c : ps.val[k.val].sender.val ∉ nats ms.val := by cases o <;> simp_all
      rw [List.filterMap_cons, show g ps.val[k.val] = none by rw [← hg]; exact if_neg c]
      exact ret ⟨_, rfl, by simpa using a1, by simpa using a2⟩
  · rintro it it' y e a
    unfold session.keyring_loop.body
    simp only [e, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at a
    exact ⟨_, rfl, a⟩

theorem posted_spec {run step keys} (h : Reads H st run step keys b ps.val x) (hn : st.n.val ≤ 128) (me : U16)
    (hm : me.val < 256) (body : Slice U8) :
    session.posted ps b me body ⦃ y => y = true ↔ ∃ z ∈ x (pt me), z.body = nats body.val ⦄ := by
  unfold session.posted
  (try dsimp only); refine spec_bind (h.by_spec hn ps rfl me (by omega)) ?_; rintro o ho
  cases o with
  | none => exact ret (by simp [show x (pt me) = none from ho])
  | some i =>
    obtain ⟨hi, -, e⟩ := ho
    step as ⟨p, hp⟩
    step as ⟨p', hp'⟩
    subst hp hp'
    (try dsimp only); refine spec_bind (cut_span b _ (h.within _ (List.getElem_mem hi)).1) ?_; rintro s hs
    refine spec_mono (log_claim.1.2.2.2.1 s body) fun y hy => ?_
    rw [hy, e]
    simp only [Option.mem_def, Option.some.injEq, exists_eq_left', msgOf, ← hs]
    exact nats_injective.eq_iff.symm

omit [varve.Ext] in
theorem coin_call : setup.COIN ⦃ c => c.val = 246 ⦄ := by
  have := width21
  have : setup.TAIL.val = 205 := by unfold setup.TAIL; rfl
  unfold setup.COIN
  step*

omit [varve.Ext] in
theorem filterMap_if {α β : Type} (l : List α) (g : α → Bool) (f : α → β) :
    l.filterMap (fun a => if g a then some (f a) else none) = (l.filter g).map f := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : g a <;> simp [List.filterMap_cons, List.filter_cons, h, ih]

set_option maxHeartbeats 800000 in
theorem deal_step  (w : World H st π id signer m r) (hl : m.last = some .join)
    (h : Reads H st (dig r.context) 1 st.keys b ps.val x) :
    session.Member.deal r st id ps b ⦃ o => Outcome H st π id signer m r x o ⦄ := by
  obtain ⟨vk, hk⟩ := w.keys
  have big := w.big
  have hH := w.calls
  have hp := w.plan
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := setup_sizes w.ok
  obtain ⟨m1, m2, m3⟩ := w.me
  have L := pairsLen_le hp
  have hC := capsule_val
  have hV : wire.VERIFYING.val = 2592 := by unfold wire.VERIFYING; rfl
  have n1 : number m.last = 1 := by rw [hl]; rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := w.holds
  simp only [hl, number, Nat.reduceLeDiff, Nat.reduceEqDiff, le_refl, reduceIte, false_and, true_and, and_false, and_true, or_self,
    false_or, or_false, true_or, or_true, and_self] at h2 h3 h4 h5 h7 h8 h10 h11 h12 h13 h14 h15 h16 h17 h18
  replace h4 : sourceOf r.seed = (π.seed, π.me, dig st.sid) := h4
  have h3' : dig r.context = dig st.sid := by rw [h3, _root_.Seed.Session.context, hl]; rfl
  have ho : r.seed.owner.val = π.me := congrArg (·.2.1) h4
  generalize hE : (if st.plan.count.val = 0 then 2592 else 5184) = E
  have El : 2592 ≤ E ∧ E ≤ 5184 := by rw [← hE]; split <;> omega
  let gj (y : Log.Message) : Option (List ℕ × List ℕ) :=
    if y.body.length = 1568 + E ∧ H.kemValid (y.body.take 1568) then some (y.body.take 1568, y.body.drop 1568) else none
  have ib : ∀ j, inboxOf H st π m x j = ((x j).bind gj).map fun z => (.join z.1 z.2, none, none) := fun j => by
    unfold inboxOf bodyOf
    cases x j with
    | none => rfl
    | some y => simp only [hl, Option.bind_some, hE, gj]; split <;> rfl
  have px : ∀ j, (x j).isSome → j ∈ (model st).committee () := fun j hj => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hj
    obtain ⟨p, hp, rfl, -⟩ := (h.inbox _ _).1 hy
    exact h.party a1 hp
  obtain ⟨n, hn⟩ : ∃ n : Member (model st) (types st), n = { m with last := some .deal, joins := fun j => (x j).bind gj } := ⟨_, rfl⟩
  have nj : n.joins = fun j => (x j).bind gj := by rw [hn]
  have pl : planOf H st π n = planOf H st π m := by rw [hn]; rfl
  have en : (st.t.val ≤ #(members (env H st π) n) ∧ n.joins π.me = some (H.kemKey (env H st π).seed, (env H st π).vk) →
      next H st π m x = some (n, .run (runOf (planOf H st π n) (env H st π) n), .deal (dealing (planOf H st π n) (env H st π) n),
        _root_.Seed.Session.parts (planOf H st π n) (env H st π) n, fun _ => none)) ∧
      (¬ (st.t.val ≤ #(members (env H st π) n) ∧ n.joins π.me = some (H.kemKey (env H st π).seed, (env H st π).vk)) →
        next H st π m x = none) := by
    obtain ⟨J, c1, c2, c3⟩ : ∃ J, let n := { m with last := some .deal, joins := J }
        (st.t.val ≤ #(members (env H st π) n) ∧ n.joins π.me = some (H.kemKey (env H st π).seed, (env H st π).vk) →
        _root_.Seed.Session.deal (planOf H st π m) (env H st π) m (inboxOf H st π m x) =
          some (n, .run (runOf (planOf H st π n) (env H st π) n), .deal (dealing (planOf H st π n) (env H st π) n),
          _root_.Seed.Session.parts (planOf H st π n) (env H st π) n, fun _ => none)) ∧
        (¬ (st.t.val ≤ #(members (env H st π) n) ∧ n.joins π.me = some (H.kemKey (env H st π).seed, (env H st π).vk)) →
          _root_.Seed.Session.deal (planOf H st π m) (env H st π) m (inboxOf H st π m x) = none) ∧
        ∀ j, J j = (x j).bind gj := by
      refine ⟨_, fun c => if_pos c, fun c => if_neg c, fun j => ?_⟩
      rw [ib]
      cases e : (x j).bind gj with
      | none => rfl
      | some z => exact if_pos (px j (by cases e' : x j <;> simp_all))
    obtain rfl : J = _ := funext c3
    unfold next _root_.Seed.Session.round
    rw [hl, hn]; exact ⟨c1, c2⟩
  have rf : refusal H st π m x = if st.t.val ≤ #(members (env H st π) n) then .Order else .TooFew := by
    have : dom (p := model st) () (inboxOf H st π m x) = members (env H st π) n := by
      ext j; rw [members, nj, mem_dom, ib, Option.isSome_map]; exact (mem_dom (st := st) (x := fun j => (x j).bind gj)).symm
    simp only [refusal, n1, this]; simp
  obtain ⟨G, hG⟩ : ∃ G, G = ps.val.filter fun p =>
    (spanOf b.val p.body).length = 1568 + E ∧ H.kemValid ((spanOf b.val p.body).take 1568) := ⟨_, rfl⟩
  have Gs : ∀ p ∈ G, p ∈ ps.val := fun p hp => List.mem_of_mem_filter (hG ▸ hp)
  have PJ : present (parties st) n.joins = G.map fun p =>
      (pt p.sender, (spanOf b.val p.body).take 1568, (spanOf b.val p.body).drop 1568) := by
    rw [nj, h.present a1 (parties_rises a1) fun _ => gj, hG, ← filterMap_if]
    refine List.filterMap_congr fun p hp => ?_
    rw [if_pos ((mem_parties a1).2 (h.party a1 hp))]
    simp only [gj, msgOf, decide_eq_true_eq]
    split <;> rfl
  have nm : numbers (members (env H st π) n) = nats (G.map (·.sender)) := by
    rw [numbers, members, show (env H st π).s = () from rfl, rising_dom a1, PJ, nats, List.map_map, List.map_map, List.map_map]
    exact List.map_congr_left fun p hp => h.pt_val a1 (Gs p hp)
  have jn : ∀ j, ∀ z ∈ n.joins j, j ∈ (model st).committee () ∧ H.kemValid z.1 := fun j z hz => by
    rw [nj] at hz
    obtain ⟨y, hy, e⟩ := Option.bind_eq_some_iff.1 hz
    obtain ⟨c, e⟩ := Option.ite_none_right_eq_some.1 e
    exact ⟨px j (by simp [hy]), Option.some.inj e ▸ c.2⟩
  have lp := h.length a1
  have hw : ∀ p ∈ ps.val, Within b.val p.body := fun p hp => (h.within p hp).1
  have ring : ∀ (ms : Slice U16) (a : Usize) (c : ℕ), ms.val = G.map (·.sender) → a.val = 1568 + c → c + 2592 ≤ E →
      session.keyring ms a ps b ⦃ k => RingIs H st π n k c ⦄ := fun ms a c e1 e2 e3 => by
    have mm : ∀ p ∈ ps.val, p.sender.val ∈ nats ms.val ↔ pt p.sender ∈ rising (members (env H st π) n) := fun p hp => by
      rw [e1, ← nm, mem_rising, mem_numbers (by have := h.range p hp; omega)]; rfl
    have gs : ∀ p ∈ ps.val, p.sender.val ∈ nats ms.val → (spanOf b.val p.body).length = 1568 + E ∧
        gj (msgOf b.val p) = some ((spanOf b.val p.body).take 1568, (spanOf b.val p.body).drop 1568) := fun p hp c => by
      have := (mem_dom.1 (mem_rising.1 ((mm p hp).1 c))).2
      rw [nj] at this
      simp only [h.at a1 hp, Option.bind_some, gj, msgOf] at this ⊢
      split_ifs at this ⊢ with d
      · exact ⟨d.1, rfl⟩
      · cases this
    refine spec_mono (keyring_spec hH ms a (by omega) hw fun p hp c => by have := (gs p hp c).1; omega) fun k ⟨b1, b2⟩ => ?_
    simp only [RingIs, nj, Option.bind_assoc]
    rw [h.present a1 (rising_rises _) fun _ y => (gj y).bind fun z => H.phaseKey ((z.2.drop c).take 2592), b1, b2]
    simp only [List.map_filterMap]
    constructor <;> refine List.filterMap_congr fun p hp => ?_ <;> by_cases d : p.sender.val ∈ nats ms.val
    · rw [if_pos d, if_pos ((mm p hp).1 d), (gs p hp d).2, Option.bind_some, List.drop_drop, e2]
      simp [Option.map_map, Function.comp_def, h.pt_val a1 hp]
    · rw [if_neg d, if_neg (mt (mm p hp).2 d)]; rfl
    · rw [if_pos d, if_pos ((mm p hp).1 d), (gs p hp d).2, Option.bind_some, List.drop_drop, e2]
      simp [Option.map_map, Function.comp_def]
    · rw [if_neg d, if_neg (mt (mm p hp).2 d)]; rfl
  unfold session.Member.deal
  obtain ⟨ph, e0, eph, eE⟩ : ∃ ph : Usize, (if st.plan.count > 0#usize then ok 2#usize else ok 1#usize : Result Usize) = ok ph ∧
      (ph = 2#usize ↔ st.plan.count.val ≠ 0) ∧ ph.val * 2592 = E := by
    rw [← hE]
    split
    · exact ⟨_, rfl, ⟨fun _ => by scalar_tac, fun _ => rfl⟩, by rw [if_neg (by scalar_tac)]; rfl⟩
    · exact ⟨_, rfl, ⟨fun c => by simp at c, fun c => by scalar_tac⟩, by rw [if_pos (by scalar_tac)]; rfl⟩
  rw [e0]
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  step as ⟨i, hi⟩
  have iE : i.val = E := by rw [hi, hV, eE]
  (try dsimp only); refine spec_bind (frame_spec hH big st.n st.sid i (by omega) (by omega) hw fun p hp => by have := h.range p hp; omega) ?_; rintro fr ⟨f1, f2, f3, f4, f5⟩
  rw [iE, ← hG] at f3 f4 f5
  have lm : fr.members.val.length = #(members (env H st π) n) := by rw [← numbers_length, nm, f3, Rust.nats_length]
  split
  · rename_i c
    have c : ¬ st.t.val ≤ #(members (env H st π) n) := by scalar_tac
    have := outcome_none (id := id) (signer := signer) (r := r) (en.2 fun a => c a.1)
    rw [rf, if_neg c, n1] at this
    exact ret this
  rename_i c
  have c : st.t.val ≤ #(members (env H st π) n) := by scalar_tac
  (try dsimp only); refine spec_bind (posted_spec h a1 r.me w.me_lt _) ?_; rintro y hy
  have ev : (env H st π).vk = vk := by simp [env, hk]
  have kl := w.laws.1 (env H st π).seed
  have vl : vk.length = E := by
    unfold phaseKeys at hk
    obtain ⟨u, hu, hk⟩ := Option.bind_eq_some_iff.1 hk
    have := w.laws.2.2.1 _ _ hu
    rw [← hE]
    split_ifs at hk ⊢
    · rwa [Option.some.inj hk] at this
    · obtain ⟨v, hv, e⟩ := Option.map_eq_some_iff.1 hk
      have := w.laws.2.2.1 _ _ hv
      rw [← (Prod.mk.inj e).2, List.length_append]; omega
  have yj : y = true ↔ n.joins π.me = some (H.kemKey (env H st π).seed, (env H st π).vk) := by
    rw [hy, w.pt_me, nj, slice_val, show nats r.join.val = _ from h7, ev]
    simp only [Option.bind_eq_some_iff, gj, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq]
    refine exists_congr fun z => and_congr_right fun _ => ⟨fun e => ?_, fun e => ?_⟩
    · rw [e, List.take_left' kl.1, List.drop_left' kl.1, List.length_append, kl.1, vl]; exact ⟨⟨rfl, kl.2⟩, rfl, rfl⟩
    · rw [← e.2.1, ← e.2.2, List.take_append_drop]
  split
  swap
  · rename_i d
    have := outcome_none (id := id) (signer := signer) (r := r) (en.2 fun a => d (yj.2 a.2))
    rw [rf, if_pos c, n1] at this
    exact ret this
  rename_i d
  have d := yj.1 d
  have mem : (π.me : F) ∈ members (env H st π) n := mem_dom.2 ⟨(jn _ _ d).1, by rw [d]; rfl⟩
  have er : dig fr.run = (runOf (planOf H st π n) (env H st π) n).1 := by
    rw [f5]
    show _ = H.run (dig st.sid) ((present (parties st) n.joins).flatMap _)
    rw [PJ, List.flatMap_map]
    congr 1
    exact List.flatMap_congr fun p hp => by rw [h.pt_val a1 (Gs p hp), List.take_append_drop]
  (try dsimp only); refine spec_bind (pairs_len_call hp) ?_; rintro i2 hi2
  (try dsimp only); refine spec_bind coin_call ?_; rintro i3 hi3
  step as ⟨i4, hi4⟩
  step as ⟨sh, hsh⟩
  have fe : (dig fr.run, fr.n, words fr.members, fr.keys.val.map octets, sh.val.map fun s => (s.degree, s.len.val, s.zero)) =
      ((runOf (planOf H st π n) (env H st π) n).1, st.n, numbers (members (env H st π) n),
        (present (rising (members (env H st π) n)) n.joins).map (·.2.1), [(st.f, dealtLen st, false)]) := by
    rw [er, f1, words, f3, ← nm, f4, hsh, f2, members, show (env H st π).s = () from rfl, present_dom a1, PJ, List.map_map]
    simp [hi4, hi2, hi3, dealtLen, Function.comp_def]
  obtain ⟨s, fi⟩ := frame_of (fr := { fr with sharings := sh }) w.ok jn fe
  (try dsimp only); refine spec_bind (ring fr.members.slice wire.CAPSULE 0 f3 hC (by omega)) ?_; rintro k rk
  have cr : ∀ (P : Option session.Carry × Bool → Prop), (∀ o, (if st.plan.count.val ≠ 0 then ∃ c ∈ o, CarryIs H st π n c
      else o = none) → P (o, st.plan.timely)) → (if ph = 2#usize then do
        let i5 ← wire.CAPSULE + wire.VERIFYING
        let keys ← session.keyring fr.members.slice i5 ps b
        let seed ← session.phase_seed r.seed r.me st.sid
        let (b2, faulty) ← if st.plan.timely then do
            let faulty1 ← setup.others st.n fr.members.slice
            ok (true, faulty1)
          else ok (false, alloc.vec.Vec.new U16)
        ok (some ({ sid := st.sid, run := fr.run, seed, batch := 1#usize, faulty, keys, tails := ⟨alloc.vec.Vec.new U16⟩ } : session.Carry), b2)
      else ok (r.carry, st.plan.timely)) ⦃ P ⦄ := fun P hP => by
    split
    · rename_i c
      have c := eph.1 c
      step as ⟨i5, hi5⟩
      (try dsimp only); refine spec_bind (ring fr.members.slice i5 2592 f3 (by omega) (by rw [← hE, if_neg c])) ?_; rintro k2 rk2
      (try dsimp only); refine spec_bind (phase_seed_is hH r.seed r.me st.sid (by omega)) ?_; rintro sd hsd
      rw [h4, m1] at hsd
      cases ht : st.plan.timely
      · simp only [Bool.false_eq_true, if_false, bind_tc_ok]
        rw [ht] at hP
        refine ret (hP _ ?_)
        rw [if_pos c]
        exact ⟨_, rfl, ⟨rfl, er⟩, hsd, rfl, by rw [ht]; rfl, rk2, by rw [hn]; rfl⟩
      · simp only [if_true, bind_assoc, bind_tc_ok]
        (try dsimp only); refine spec_bind (sets.2.1 st.n _ a1) ?_; rintro fl hfl
        rw [ht] at hP
        refine ret (hP _ ?_)
        rw [if_pos c]
        exact ⟨_, rfl, ⟨rfl, er⟩, hsd, rfl, by rw [ht, if_pos rfl, numbers_others a1, nm, ← f3]; exact hfl, rk2, by rw [hn]; rfl⟩
    · rename_i c
      refine ret (hP _ ?_)
      rw [if_neg (mt eph.2 c)]; exact h18
  refine spec_bind (cr (fun y => y.2 = st.plan.timely ∧ if st.plan.count.val ≠ 0 then ∃ c ∈ y.1, CarryIs H st π n c
    else y.1 = none) fun o ho => ⟨rfl, ho⟩) ?_
  rintro ⟨o, b1⟩ ⟨e, hc⟩
  dsimp only at e hc
  subst e
  step as ⟨j1, hj1⟩
  refine spec_bind (joins_spec (CallsAre.kemValid_is hH) big j1 (by omega) (by omega) hw fun p hp => by have := h.range p hp; omega) fun ro hro => ?_
  replace hro : octets ro = roster st n := by
    rw [octets, hro, joinList, show j1.val = E by rw [hj1, hV, eE], ← hG, roster, PJ, List.flatMap_map]
    exact List.flatMap_congr fun p hp => by rw [h.pt_val a1 (Gs p hp), List.take_append_drop]
  unfold source.Source.under source.Source.new
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind (pairs_len_call hp) ?_; rintro i5 hi5
  (try dsimp only); refine spec_bind coin_call ?_; rintro i6 hi6
  have b5 : i5.val ≤ 2 ^ 26 := by rw [hi5]; exact L
  step as ⟨i7, hi7⟩
  (try dsimp only); refine spec_bind (pairs_is hH st hp fr.run r.me 0#u16 id.own w.me_lt (by simp)) ?_; rintro z hz
  have lz : z.val.val.length = pairsLen st.plan := hz.len.trans (pairs_length hp _)
  (try dsimp only); refine spec_bind (extend16 _ z.val.slice (by simp)) ?_; rintro v4 e4
  (try dsimp only); refine spec_bind coin_call ?_; rintro i8 hi8
  (try dsimp only); refine spec_bind (source_values_spec H hH _ 4#u8 0#u16 i8 (by show r.seed.owner.val < 256; omega) (by omega)) ?_; rintro z1 ⟨l1, hz1⟩
  have l1' : z1.val.val.length = 246 := by scalar_tac
  (try dsimp only); refine spec_bind (extend16 v4 z1.val.slice (by simp [e4]; omega)) ?_; rintro v7 e7
  have sb : sourceOf { seed := ⟨r.seed.seed.val⟩, owner := r.seed.owner, context := fr.run } = (π.seed, π.me, dig fr.run) :=
    Prod.ext (congrArg (·.1) h4) (Prod.ext ho rfl)
  (try dsimp only); refine spec_bind (deal_model hH w.laws w.ok _ fi r.me m1 (by omega) mem c (fun j z hz => (jn j z hz).2) _ _ sb (c0 := ⟨v7⟩) (by simp) (by
    rw [rowList_eq, e7, e4]
    refine (Is.nil.append ?_).append ?_
    · rw [m1, er, ← w.ready.2.2.2.2.2.2.2.1, ← w.me_val] at hz; exact hz
    · have e1 := congrArg (·.1) sb
      simp only [sourceOf] at e1
      rw [e1, ho, hi8, er] at hz1
      have := ofFn_getD _ 0 246 (by rw [← Is.len hz1]; exact l1'.ge)
      simp only [Nat.zero_add, List.drop_zero] at this
      rw [List.take_of_length_le (by rw [← Is.len hz1]; exact l1'.le)] at this
      exact this ▸ hz1)) ?_; rintro o1 ⟨d', rfl, hd⟩
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  have hd1 := congrArg (·.1) hd
  have hd2 := congrArg (·.2.1) hd
  dsimp only at hd1 hd2
  have nl : n.last = some .deal := by rw [hn]
  have pl' : ∀ j, (partBytes (_root_.Seed.Session.parts (planOf H st π n) (env H st π) n j)).length ≤ 2 ^ 50 := fun j => by
    unfold _root_.Seed.Session.parts
    split_ifs
    all_goals
      rcases e : _root_.Seed.Session.capsule (planOf H st π n) (env H st π) n j with _ | c
      · simp [partBytes]
    all_goals
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 e
      have := w.laws.2.1 _ ((env H st π).dealCoins (runOf (planOf H st π n) (env H st π) n) j) (jn j k hk).2
      have := dealtLen_le hp
    · rw [Option.map_some, partBytes, if_pos ‹_›, List.length_append]; exact (congrArg (· + 0) ‹_›).trans_le (by norm_num)
    · rw [Option.map_some, partBytes, if_pos ‹_›, List.length_append]
      refine (congrArg₂ (· + ·) ‹_› (packF_length _)).trans_le ?_
      rw [point_length hp, packedLen]; omega
    · simp [partBytes]
  (try dsimp only); refine spec_bind (w.post n (.run (runOf (planOf H st π n) (env H st π) n), .deal (dealing (planOf H st π n) (env H st π) n),
    _root_.Seed.Session.parts (planOf H st π n) (env H st π) n, fun _ => none) _ .Deal fr.run _ _ rfl rfl
    (fun _ _ => by rw [h8, hk]; rfl) (by rw [nl]; rfl) er hd1 hd2 (by
      rw [slice_val, ← Rust.nats_length, show nats d'.body.val = _ from hd1, packF_length, responses, List.length_flatten,
        List.map_map]
      simp [Function.comp_def, following_length, packedLen]; omega)
    (by rw [slice_val, ← List.length_map (f := octets), hd2, List.length_map, parties_length]; exact a1) fun p hp => by
      obtain ⟨j, -, e⟩ := List.mem_map.1 (hd2 ▸ List.mem_map_of_mem hp : octets p ∈ List.map _ _)
      rw [← Rust.nats_length, ← octets, ← e]; exact pl' j) ?_; rintro ⟨rep, r1⟩ ⟨b1, b2⟩
  refine ret (outcome_some (en.1 ⟨c, d⟩) ?_ b2)
  dsimp only at b1 ⊢
  subst b1
  unfold Holds
  simp only [nl, number, Nat.reduceLeDiff, Nat.reduceEqDiff, le_refl, reduceIte, false_and, true_and, and_false, and_true, or_self,
    false_or, or_false, true_or, or_true, and_self]
  refine ⟨h1, rfl, ?_, h4, by rw [← er]; exact sb, ⟨h6.1, h6.2.1, hro⟩, h7, h8, rk, congrArg some fe, congrArg some hd, h12, h13, h14, ?_, by rw [hn]; exact h16, h17,
    ?_, by rw [hn]; exact h19⟩
  · rw [er, _root_.Seed.Session.context, nl]; rfl
  · rw [h15, capsules_nil, capsules_nil] <;> simp [_root_.Seed.Session.tableOf, hn, w.inv.unfiled (.inl (by omega)), dom]
  · exact hc

end Refine.Seed.Session.Proof
