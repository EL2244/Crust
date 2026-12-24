import Refine.ChainRelay.Proof.RoundBasics
import Refine.ChainRelay.Proof.Asker
/-! Rule 5 in the code: pins, claims and asks. -/
namespace Refine.ChainRelay.Round
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_relay Rust Refine.Maps
variable {L H : Type} {LI : layout.Layout L} {HI : ext.Hash H} {C : Spec.Conf} {r : core.Relay L H} {s : Spec.State}
  (now : core.time.Duration)

theorem can_pin_eq (h : Rep LI HI C r s) (hv : Few s) (subject : Slice U8) (j : U32) :
    core.Relay.can_pin LI HI r now subject j = ok (Spec.canPin C s now.nanos subject.val j.val) := by
  suffices core.Relay.can_pin LI HI r now subject j ⦃ b => b = Spec.canPin C s now.nanos subject.val j.val ⦄ by
    obtain ⟨b, e, rfl⟩ := spec_imp_exists this; exact e
  have hm := usize_max h.fixed.words
  unfold core.Relay.can_pin
  simp only [lift, bind_tc_ok, core.slice.Slice.get, core.slice.index.Usize.get]
  have e : (alloc.vec.Vec.deref r.peers)[UScalar.cast .Usize j]? = r.peers.val[j.val]? := by
    show (alloc.vec.Vec.deref r.peers).val[(UScalar.cast .Usize j).val]? = _
    rw [deref_val, cast32]
  rw [e]
  by_cases hj : j.val < r.peers.val.length
  · rw [List.getElem?_eq_getElem hj]
    have hp := h.peer hj
    generalize r.peers.val[j.val] = y at hp ⊢
    have hy : y.votes.val.length < 2 ^ 62 := by
      have : (s.peer j.val) ∈ s.peers := by
        rw [Spec.State.peer, List.getD_eq_getElem _ _ (by rw [peers_len h]; exact hj)]; exact List.getElem_mem _
      simpa [hp, toPeer] using hv _ this
    simp only [iter_eq, filter_eq, bind_tc_ok]
    have c := count_spec (core.Relay.can_pin.closure.Insts.CoreOpsFunctionFnMutTupleSharedSharedVoteBool LI HI) now
      (fun v => decide (now.nanos < v.pinned.nanos)) (alloc.vec.Vec.deref y.votes) fun v _ => by
        show core.Relay.can_pin.closure.Insts.CoreOpsFunctionFnMutTupleSharedSharedVoteBool.call_mut LI HI now v = _
        simp only [core.Relay.can_pin.closure.Insts.CoreOpsFunctionFnMutTupleSharedSharedVoteBool.call_mut, time_gt,
          bind_tc_ok]
    step with c as ⟨n, hn⟩
    have : n.val ≤ y.votes.val.length := by rw [hn, deref_val]; exact List.countP_le_length
    step as ⟨m, hm'⟩
    have a := any_spec' (core.Relay.can_pin.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool LI HI)
      (subject, decide (m < r.settings.votes), now)
      (fun v => decide (v.subject.val = subject.val ∧ (m < r.settings.votes ∨ now.nanos < v.pinned.nanos)))
      (alloc.vec.Vec.deref y.votes) fun v _ => by
        show core.Relay.can_pin.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool.call_mut LI HI
          (subject, decide (m < r.settings.votes), now) v = _
        simp only [core.Relay.can_pin.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool.call_mut, time_gt, same_eq,
          bind_tc_ok]
        by_cases a : v.subject.val = subject.val <;> by_cases b : m < r.settings.votes <;> simp [a, b]
    step with a as ⟨b, _, hb⟩
    have hc : (y.votes.val.map (toVote C)).countP (fun v => decide (now.nanos < v.pinned)) = n.val := by
      rw [hn, deref_val, List.countP_map]; rfl
    rw [hb, deref_val, Spec.canPin, hp]
    simp only [toPeer, List.any_map, hc, votes_eq h]
    congr 1; funext v
    simp only [Function.comp, toVote]
    have : m < r.settings.votes ↔ 2 * n.val < r.settings.votes.val := by rw [← hm']; rfl
    simp only [this]; exact decide_eq_decide.2 Iff.rfl
  · rw [List.getElem?_eq_none (not_lt.1 hj)]
    have : s.peer j.val = {} := by
      rw [Spec.State.peer, List.getD_eq_default _ _ (by rw [peers_len h]; omega)]
    simp [Spec.canPin, this]

theorem pin_spec (h : Rep LI HI C r s) (hv : Few s) (subject : Slice U8) (j : U32) :
    core.Relay.pin LI HI r now subject j ⦃ x => x.1 = Spec.canPin C s now.nanos subject.val j.val ∧
      Rep LI HI C x.2 (Spec.pin C s now.nanos subject.val j.val) ⦄ := by
  unfold core.Relay.pin
  rw [can_pin_eq now h hv, bind_tc_ok]
  cases hc : Spec.canPin C s now.nanos subject.val j.val
  · simp only [Bool.false_eq_true, if_false, spec_ok, true_and, Spec.pin, hc]
    split <;> exact h
  · have hj : j.val < r.peers.val.length := by
      by_contra hj
      have : s.peer j.val = {} := by
        rw [Spec.State.peer, List.getD_eq_default _ _ (by rw [peers_len h]; omega)]
      simp [Spec.canPin, this] at hc
    have hj' : (UScalar.cast .Usize j).val < r.peers.val.length := by rwa [cast32]
    simp only [if_true, lift, bind_tc_ok, idx _ _ hj', idxm _ _ hj']
    have hp := peer32 h hj'
    step with voted_spec C as ⟨o, ho⟩
    rw [← hp] at ho
    cases o with
    | none => simp only [spec_ok, true_and, Spec.pin, ← ho, Option.map_none]; exact h
    | some k =>
      have hk : k.val < r.peers.val[(UScalar.cast .Usize j).val].votes.val.length := by
        have := (List.findIdx?_eq_some_iff_getElem.1 ho.symm).1
        simpa only [hp, toPeer, List.length_map] using this
      dsimp only
      step as ⟨d, hd⟩
      simp only [idxm' _ _ hk, bind_tc_ok, uncurry_apply_pair, spec_ok, true_and, Spec.pin, ← ho, Option.map_some, hc, if_true]
      refine onPeer32 h hj' _ _ ?_
      rw [hp]
      simp only [toPeer, Spec.Peer.onVote, alloc.vec.Vec.set_val_eq]
      congr 1
      refine map_set _ _ hk _ _ ?_
      simp only [toVote, hd, after_eq, keep_eq h]

theorem lacking_spec (h : Rep LI HI C r s) (hv : Few s) (o : core.Offer) :
    core.Relay.lacking LI HI r now o ⦃ x => x.val = Spec.lacking C s now.nanos (toOffer o) ⦄ := by
  unfold core.Relay.lacking
  simp only [iter_eq, bind_tc_ok]
  erw [filter_eq, bind_tc_ok]
  have c := count_spec (core.Relay.lacking.closure.Insts.CoreOpsFunctionFnMutTupleSharedSharedU32Bool LI HI) (r, now, o)
    (fun j => Spec.canPin C s now.nanos o.subject.val j.val) (alloc.vec.Vec.deref o.shape.signers) fun j _ => by
      show core.Relay.lacking.closure.Insts.CoreOpsFunctionFnMutTupleSharedSharedU32Bool.call_mut LI HI (r, now, o) j = _
      simp only [core.Relay.lacking.closure.Insts.CoreOpsFunctionFnMutTupleSharedSharedU32Bool.call_mut,
        bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref, bind_tc_ok, Std.uncurry, can_pin_eq now h hv]
  step with c as ⟨n, hn⟩
  have : n.val ≤ o.shape.signers.val.length := by rw [hn, deref_val]; exact List.countP_le_length
  step as ⟨x, hx⟩
  rw [hx, hn, deref_val]
  simp [Spec.lacking, toOffer, toShape, nats, List.countP_map, Function.comp_def]

variable [Ext]
theorem claim_loop_spec (h : Rep LI HI C r s) (hv : Few s) (subject : Slice U8) (signers : alloc.vec.Vec U32)
    (ho : signers.val.length ≤ 2 ^ 17) (salt : Slice U8) :
    core.Relay.claim_loop LI HI ⟨0#usize, signers.len⟩ r now subject signers salt (alloc.vec.Vec.new Bool)
      (alloc.vec.Vec.new U8) ⦃ x => ∃ t, Rep LI HI C x.1 t ∧ x.2.1.val.length = signers.val.length ∧
      x.2.2.val.length ≤ 8 * signers.val.length ∧
      Spec.claim C now.nanos subject.val salt.val (nats signers.val) s = (x.2.1.val, x.2.2.val, t) ⦄ := by
  have hm := usize_max h.fixed.words
  unfold core.Relay.claim_loop
  refine index_loop _ (fun k (x : core.Relay L H × alloc.vec.Vec Bool × alloc.vec.Vec U8) =>
    ∃ t, Rep LI HI C x.1 t ∧ Few t ∧ x.2.1.val.length = k ∧ x.2.2.val.length ≤ 8 * k ∧
      let c := Spec.claim C now.nanos subject.val salt.val ((nats signers.val).drop k) t
      Spec.claim C now.nanos subject.val salt.val (nats signers.val) s = (x.2.1.val ++ c.1, x.2.2.val ++ c.2.1, c.2.2))
    _ _ _ _ (by simp) ⟨s, h, hv, by simp, by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨r', bits, prints⟩ hi e ⟨t, ht, hf, h1, h2, h3⟩
    have hi : i.val < signers.val.length := by simpa using hi
    dsimp only at ht h1 h2 h3 ⊢
    simp only [core.Relay.claim_loop.body, e, bind_tc_ok, uncurry_apply_pair,
      bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref, idx _ _ hi]
    have hd : (nats signers.val).drop i.val =
        signers.val[i.val].val :: (nats signers.val).drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa [nats] using hi)]; simp [nats]
    rw [hd] at h3
    generalize signers.val[i.val] = j at h3 ⊢
    have hk := (@keeps_pin C t now.nanos subject.val j.val).1
    step with pin_spec now ht hf as ⟨pinned, r1, hp, hr1⟩
    step as ⟨bits1, hb⟩
    simp only [Spec.claim, ← hp] at h3
    cases pinned
    · refine (spec_ok _).2 ⟨_, rfl, _, hr1, hk.few hf, by simp [hb, h1], by simp; omega, ?_⟩
      simp [h3, hb]
    · simp only [if_true]
      step with part_spec hr1 as ⟨p, r2, hp1, hr2⟩
      rw [part_pin] at hp1
      cases p with
      | none =>
        refine (spec_ok _).2 ⟨_, rfl, _, hr2, hk.few hf, by simp [hb, h1], by simp; omega, ?_⟩
        simp [h3, hb, ← hp1]
      | some p =>
        obtain ⟨q, d⟩ := p
        simp only [uncurry_apply_pair]
        step with fingerprint_spec h.fixed.hash h.fixed.fits as ⟨a, ha⟩
        have : a.val.length = 8 := by simp
        step as ⟨sl, hsl⟩
        step as ⟨prints1, hp2⟩
        refine ⟨_, rfl, _, hr2, hk.few hf, by simp [hb, h1], by simp [hp2, hsl]; omega, ?_⟩
        simp [h3, hb, ← hp1, hp2, hsl, ha]
  · rintro it it' ⟨r', bits, prints⟩ e ⟨t, ht, -, h1, h2, h3⟩
    simp only [core.Relay.claim_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, t, ht, by simpa using h1, by simpa using h2, ?_⟩
    rw [List.drop_of_length_le (by simp [nats])] at h3
    simpa [Spec.claim] using h3

theorem claim_spec (h : Rep LI HI C r s) (hv : Few s) (o : core.Offer) (ho : o.shape.signers.val.length ≤ 2 ^ 17)
    (salt : Slice U8) : core.Relay.claim LI HI r now o salt ⦃ x => ∃ bits prints t,
      Spec.claim C now.nanos o.subject.val salt.val (nats o.shape.signers.val) s = (bits, prints, t) ∧
      x.1.val = Spec.writeBits bits ++ prints ∧ x.1.val.length ≤ 2 ^ 21 ∧ Rep LI HI C x.2 t ⦄ := by
  have hm := usize_max h.fixed.words
  unfold core.Relay.claim
  obtain ⟨⟨r', bits, prints⟩, e, t, ht, h1, h2, h3⟩ := spec_imp_exists (claim_loop_spec now h hv o.subject _ ho salt)
  dsimp only at ht h1 h2 h3
  simp only [e, bind_tc_ok, uncurry_apply_pair]
  have w := write_bits_spec h.fixed.words (alloc.vec.Vec.new U8) (alloc.vec.Vec.deref bits) (by simp; omega)
  step with w as ⟨held, hh⟩
  have : held.val.length + (alloc.vec.Vec.deref prints).val.length ≤ 2 ^ 21 := by
    rw [hh]; simp; omega
  step as ⟨out, ho'⟩
  exact ⟨_, _, _, h3, by simp [ho', hh], by rw [ho', List.length_append]; exact this, ht⟩

theorem ask_spec (h : Rep LI HI C r s) (hv : Few s) (hn : C.n ≤ s.peers.length) (ha : s.actions.length < 2 ^ 63)
    (x : core.Want) (hx : (toWant x).Ok C) (k : Usize) (hk : k.val < x.offers.val.length) (salt : Slice U8)
    (hs : salt.val.length ≤ 16) : core.Relay.ask LI HI r now x k salt ⦃ y =>
      Rep LI HI C y.1 (Spec.ask C s now.nanos salt.val (toWant x) k.val).1 ∧
      toWant y.2 = (Spec.ask C s now.nanos salt.val (toWant x) k.val).2 ⦄ := by
  have hm := usize_max h.fixed.words
  have ho := toWant_offer x hk
  have ok := offer_ok hx (k := k.val) (by simpa [toWant] using hk)
  rw [ho] at ok
  obtain ⟨o1, ⟨-, o2, -⟩, -, -, o3⟩ := ok
  have hz := h.fixed.fits.size.2
  unfold core.Relay.ask
  simp only [idx _ _ hk, idxm _ _ hk, bind_tc_ok, bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref,
    bytes.bytes.Bytes.Insts.CoreCloneClone.clone, uncurry_apply_pair, lift]
  generalize eo : x.offers.val[k.val] = o at *
  simp only [toOffer, toShape, nats, List.length_map] at o1 o2 o3
  obtain ⟨⟨v, r1⟩, e0, bits, prints, t, e, hv1, hv2, ht⟩ := spec_imp_exists (claim_spec now h hv o o2 salt)
  dsimp only at hv1 hv2 ht
  simp only [e0, bind_tc_ok, uncurry_apply_pair]
  have kp := (@claim_facts C now.nanos o.subject.val salt.val (nats o.shape.signers.val) s)
  rw [e] at kp
  obtain ⟨kp, ka, -⟩ := kp
  dsimp only at kp ka
  step as ⟨held, hh⟩
  step with encode_spec h.fixed.words as ⟨m, hm'⟩
  · simp [toMessage, Spec.Message.encode, hh]; omega
  have : r1.actions.val.length < Usize.max := by rw [← actions_len ht, ka]; omega
  step as ⟨acts, hacts⟩
  step as ⟨c, hc⟩
  step with add_spec _ _ h.fixed.words hx.2.2.1 as ⟨new, set, hnew, hset⟩
  have hp : (UScalar.cast .Usize o.peer).val < r1.peers.val.length := by
    rw [cast32, ← peers_len ht, kp.peers]; exact o1.trans_le hn
  have hp2 : ∀ y, (UScalar.cast .Usize o.peer).val < (r1.peers.set (UScalar.cast .Usize o.peer) y).val.length := by
    intro y; simpa using hp
  rw [ask_eq salt.val (toWant x) k.val (by rw [ho, ← e]; rfl), ho]
  have fin : ∀ reach : Usize, reach.val = (if o.peer.val ∈ nats x.asked.val then x.reach.val else Spec.plus x.reach.val 1) →
      toWant { x with offers := x.offers.set k { o with fresh := false, «open» := some now, running := true },
                      reach := reach, asked := set } =
      { (toWant x).onOffer k.val fun y => { y with fresh := false, opened := some now.nanos, running := true } with
        asked := Spec.add (toWant x).asked (toOffer o).peer,
        reach := if (toOffer o).peer ∈ (toWant x).asked then (toWant x).reach else Spec.plus (toWant x).reach 1 } := by
    intro reach hr
    rw [toWant, onOffer_eq x hk _ (fun y => { y with fresh := false, opened := some now.nanos, running := true })
      (by rw [eo]; rfl), hset, hr]
    rfl
  have rep : Rep LI HI C { r1 with actions := acts, counts := { r1.counts with asked := c } }
      ((t.emit (.send o.peer.val (Spec.Message.ask o.digest.val salt.val (Spec.writeBits bits ++ prints)).encode)).count
        fun c => { c with asked := Spec.plus c.asked 1 }) := by
    refine ⟨ht.fixed, ?_⟩
    rw [← ht.state]
    simp only [toState, Spec.State.emit, Spec.State.count, hacts, toCounts, hc, List.map_append, List.map_cons,
      List.map_nil, toAction, hm', toMessage, hh, hv1]
  have rep2 := onPeer32 rep hp { r1.peers.val[(UScalar.cast .Usize o.peer).val] with since := 0#usize, asked := r1.step }
    (fun y => { y with since := 0, asked := s.step }) (by
      rw [peer32 rep hp, ← kp.step, step_eq ht]; rfl)
  cases new <;> simp only [Bool.false_eq_true, if_false, if_true, bind_tc_ok, idxm' _ _ hp, idxm' _ _ (hp2 _),
    uncurry_apply_pair, spec_ok, set_set, get_set] <;> refine ⟨?_, fin _ ?_⟩
  · exact rep2
  · simp at hnew; simp [hnew]
  · exact rep2
  · simp at hnew; simp [hnew, sat_usize h.fixed.words]

omit [Ext] in
theorem cost_le (a b : ℕ) (hb : 1 ≤ b) : Spec.cost a b ≤ 1024 := by
  unfold Spec.cost
  have : min a b * 1024 + b - 1 < 1025 * b := by have := min_le_right a b; omega
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hb).2 this)

theorem round_spec (h : Rep LI HI C r s) (hv : Few s) (hn : C.n ≤ s.peers.length) (x : core.Want)
    (hx : (toWant x).Ok C) (order : Slice core.Rank) (hl : order.val.length ≤ 2 ^ 16)
    (ha : s.actions.length + order.val.length < 2 ^ 63) (ho : ∀ e ∈ order.val, e.offer.val < x.offers.val.length)
    (salt : Slice U8) (hs : salt.val.length ≤ 16) : core.Relay.round LI HI r now x order salt ⦃ y =>
      let z := Spec.round C now.nanos salt.val (Spec.plus x.reach.val 1) (order.val.map (·.offer.val)) 0 0 0 (s, toWant x)
      Rep LI HI C y.1 z.1 ∧ toWant y.2 = z.2 ⦄ := by
  have hm := usize_max h.fixed.words
  unfold core.Relay.round core.Relay.round_loop
  simp only [lift, bind_tc_ok]
  rw [show Spec.plus x.reach.val 1 = _ from (sat_usize h.fixed.words x.reach 1#usize).symm]
  generalize core.num.Usize.saturating_add x.reach 1#usize = least
  generalize ez : Spec.round C now.nanos salt.val least.val (order.val.map (·.offer.val)) 0 0 0 (s, toWant x) = z
  refine loop.spec_decr_nat
    (fun y : core.Relay L H × core.Want × Usize × Usize × Usize × Bool => 2 * (order.val.length - y.2.2.2.2.1.val) + y.2.2.2.2.2.toNat)
    (fun (r1, x1, gap, most, count, more) => ∃ t, Rep LI HI C r1 t ∧ Keeps s t ∧ (toWant x1).Ok C ∧
      x1.offers.val.length = x.offers.val.length ∧ t.actions.length ≤ s.actions.length + count.val ∧
      count.val ≤ order.val.length ∧ gap.val ≤ 1024 * count.val ∧ (more → most.val ≤ 1024 * count.val) ∧
      z = if more then Spec.round C now.nanos salt.val least.val ((order.val.map (·.offer.val)).drop count.val) count.val
        gap.val most.val (t, toWant x1) else (t, toWant x1)) _ _ _ ?_
    ⟨s, h, .refl _, hx, rfl, by simp, by simp, by simp, by simp, by simp [← ez]⟩
  rintro ⟨r1, x1, gap, most, count, more⟩ ⟨t, ht, kp, fine, hlen, hacts, hc, hg, hmost, hz⟩
  simp only [core.Relay.round_loop.body]
  cases more
  · simp only [Bool.false_eq_true, if_false, spec_ok] at hz ⊢
    rw [hz]; exact ⟨ht, rfl⟩
  simp only [if_true] at hz hmost ⊢
  have hmost := hmost trivial
  split
  swap
  · rename_i hc'
    rw [List.drop_of_length_le (by simp; scalar_tac)] at hz
    simp only [spec_ok]; rw [hz]; exact ⟨ht, rfl⟩
  rename_i hc'
  have hc' : count.val < order.val.length := by scalar_tac
  have hk : order.val[count.val].offer.val < x1.offers.val.length := hlen ▸ ho _ (List.getElem_mem _)
  rw [List.drop_eq_getElem_cons (by simpa using hc'), List.getElem_map] at hz
  simp only [sidx _ _ hc', idx _ _ hk, bind_tc_ok]
  generalize order.val[count.val].offer = k at hk hz ⊢
  have eo := toWant_offer x1 hk
  have oo := offer_ok fine (k := k.val) (by simpa [toWant] using hk)
  simp only [Spec.round, eo] at hz
  rw [eo] at oo
  obtain ⟨-, ⟨o1, o2, -⟩, -⟩ := oo
  generalize x1.offers.val[k.val] = o at *
  have ep : (toOffer o).shape.signers.length = (alloc.vec.Vec.len o.shape.signers).val := by simp [toOffer, toShape, nats]
  rw [ep] at o1 o2 hz
  generalize alloc.vec.Vec.len o.shape.signers = parts at *
  step with lacking_spec now ht (kp.few hv) as ⟨lack, hlack⟩
  step with faults_spec ht as ⟨f, hf⟩
  step with umax as ⟨m, hmax⟩
  step with cost_spec _ _ h.fixed.words o1 o2 as ⟨c1, hc1, hc1'⟩
  step as ⟨most1, hmost1⟩
  rw [← hlack, ← hf, ← hmax, ← hc1, ← hmost1] at hz
  have wide : (if count ≥ least then do
        let i4 ← 2#usize * gap
        let i5 ← core.WHOLE
        let i6 ← core.num.Usize.saturating_mul least i5
        ok (decide (i4 > i6))
      else ok false) ⦃ b => b = decide (least.val ≤ count.val ∧ least.val * 1024 < 2 * gap.val) ⦄ := by
    split
    · step as ⟨a, ha'⟩
      step with whole_spec as ⟨b, hb⟩
      step as ⟨c, hc''⟩
      simp only [decide_eq_decide]; scalar_tac
    · simp only [spec_ok]; symm; simp only [decide_eq_false_iff_not]; scalar_tac
  step with wide as ⟨b1, hb1⟩
  have more : (if b1 then ok false else if count = 0#usize then ok true else do
        let i4 ← core.Relay.width LI HI r1
        let i5 ← core.WHOLE
        let i6 ← core.num.Usize.saturating_mul i4 i5
        ok (decide (most1 ≤ i6))) ⦃ b => b = !decide ((least.val ≤ count.val ∧ least.val * 1024 < 2 * gap.val) ∨
          (0 < count.val ∧ C.share.any (· * 1024 < most1.val))) ⦄ := by
    cases b1
    · have hb := of_decide_eq_false hb1.symm
      simp only [Bool.false_eq_true, if_false, hb, false_or]
      split
      · rename_i h0; simp [h0]
      · rename_i h0
        have h0 : 0 < count.val := by scalar_tac
        step with width_spec ht as ⟨w, hw⟩
        step with whole_spec as ⟨b, hb⟩
        step as ⟨c, hc''⟩
        have sh := ht.share_lt
        cases e : C.share with
        | none => simp [e, top_eq] at hw ⊢; scalar_tac
        | some y =>
          have := sh y e
          simp [e, h0] at hw ⊢; scalar_tac
    · simp [of_decide_eq_true hb1.symm]
  step with more as ⟨b2, hb2⟩
  cases b2
  · rw [if_pos (of_decide_eq_true (Bool.not_eq_false' _ ▸ hb2.symm))] at hz
    simp only [Bool.false_eq_true, if_false, spec_ok]
    exact ⟨⟨t, ht, kp, fine, hlen, hacts, hc, hg, by simp, by simp [hz]⟩, by simp⟩
  · rw [if_neg (of_decide_eq_false (Bool.not_eq_true' _ ▸ hb2.symm))] at hz
    simp only [if_true]
    step with cost_spec _ _ h.fixed.words o1 o2 as ⟨c2, hc2, hc2'⟩
    step as ⟨gap1, hgap1⟩
    step with ask_spec now ht (kp.few hv) (kp.peers ▸ hn) (by omega) x1 fine k hk salt hs as ⟨r2, x2, hr2, hx2⟩
    step as ⟨count1, hcount⟩
    obtain ⟨a1, a2, a3, a4⟩ := @ask_facts C t now.nanos salt.val (toWant x1) k.val
    refine ⟨⟨_, hr2, kp.trans a1, hx2 ▸ a4 fine, ?_, by omega, by omega, by omega, fun _ => by omega, ?_⟩, by simp; omega⟩
    · rw [← hx2] at a3; simpa [toWant, hlen] using a3
    · simp only [if_true, hz, hcount, hgap1, hc2, hx2]

end Refine.ChainRelay.Round
