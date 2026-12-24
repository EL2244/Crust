import Refine.ChainRelay.Proof.RoundBasics
import Refine.ChainRelay.Proof.Asker
/-! Rule 5 in the code: the keys of an offer and the survey of the fresh offers. -/
namespace Refine.ChainRelay.Round
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_relay Rust Refine.Maps
variable {L H : Type} {LI : layout.Layout L} {HI : ext.Hash H} {C : Spec.Conf} {r : core.Relay L H} {s : Spec.State}

theorem widen_spec (out : alloc.vec.Vec U64) (b : Slice U8) (h : out.val.length + b.val.length ≤ Usize.max) :
    core.widen out b ⦃ x => nats x.val = nats out.val ++ b.val.map (·.val) ⦄ := by
  unfold core.widen core.widen_loop
  refine index_loop _ (fun k (x : alloc.vec.Vec U64) => nats x.val = nats out.val ++ (b.val.take k).map (·.val))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < b.val.length := by simpa using hi
    have hl : x.val.length = out.val.length + i.val := by
      simpa [nats, min_eq_left hi.le] using congrArg List.length hx
    simp only [core.widen_loop.body, e, bind_tc_ok, uncurry_apply_pair, sidx _ _ hi, lift]
    step as ⟨y, hy⟩
    refine ⟨_, rfl, ?_⟩
    rw [hy, List.take_add_one, List.getElem?_eq_getElem hi]
    simp only [nats, List.map_append] at hx ⊢
    rw [hx]; simp
  · intro it it' x e hx
    simp only [core.widen_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa using hx⟩

theorem busy_spec (h : Rep LI HI C r s) (fine : Spec.Ok C s) : core.Relay.busy LI HI r ⦃ x =>
    x.val.length = C.n ∧ ∀ p (hp : p < x.val.length), x.val[p] = Spec.busy s p ⦄ := by
  unfold core.Relay.busy core.Relay.busy_loop0
  step as ⟨b0, hb0, _⟩
  refine index_loop _ (fun w (x : alloc.vec.Vec Bool) => x.val.length = C.n ∧ ∀ p (hp : p < x.val.length),
    x.val[p] = (s.wants.take w).any (·.offers.any fun o => o.running ∧ o.peer = p)) _ _ _ _ (by simp)
    ⟨by simp [hb0, h.fixed.n], by simp [hb0]⟩ ?_ ?_
  · rintro w it it' x hw e ⟨h1, h2⟩
    have hw : w.val < r.wants.val.length := by simpa using hw
    have hw' : w.val < s.wants.length := by rwa [wants_len h]
    have ew : s.wants[w.val] = toWant r.wants.val[w.val] := by simp [h.wants]
    have ok := fine.wants _ (List.getElem_mem hw')
    simp only [core.Relay.busy_loop0.body, e, bind_tc_ok, uncurry_apply_pair, idx _ _ hw]
    have inner : core.Relay.busy_loop0_loop0 ⟨0#usize, r.wants.val[w.val].offers.len⟩ r.wants x w ⦃ y =>
        y.val.length = C.n ∧ ∀ p (hp : p < y.val.length), y.val[p] = ((s.wants.take w.val).any (·.offers.any fun o =>
          o.running ∧ o.peer = p) || s.wants[w.val].offers.any fun o => o.running ∧ o.peer = p) ⦄ := by
      unfold core.Relay.busy_loop0_loop0
      refine index_loop _ (fun k (y : alloc.vec.Vec Bool) => y.val.length = C.n ∧ ∀ p (hp : p < y.val.length),
        y.val[p] = ((s.wants.take w.val).any (·.offers.any fun o => o.running ∧ o.peer = p) ||
          (s.wants[w.val].offers.take k).any fun o => o.running ∧ o.peer = p)) _ _ _ _ (by simp)
        ⟨h1, fun p hp => by simp [h2 p hp]⟩ ?_ ?_
      · rintro k it it' y hk e ⟨g1, g2⟩
        have hk : k.val < r.wants.val[w.val].offers.val.length := by simpa using hk
        have hk' : k.val < s.wants[w.val].offers.length := by simpa [ew, toWant] using hk
        have ek : s.wants[w.val].offers[k.val] = toOffer r.wants.val[w.val].offers.val[k.val] := by simp [ew, toWant]
        have hp := (ok.1 _ (List.getElem_mem hk')).1
        rw [ek] at hp
        simp only [core.Relay.busy_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, idx _ _ hw, idx _ _ hk, lift]
        simp only [List.take_add_one, List.getElem?_eq_getElem hk', ek, List.any_append, Option.toList_some,
          List.any_cons, List.any_nil, Bool.or_false]
        generalize r.wants.val[w.val].offers.val[k.val] = o at hp ⊢
        have hp' : (UScalar.cast .Usize o.peer).val < y.val.length := by rw [cast32, g1]; exact hp
        split
        · rename_i hr
          simp only [idxm _ _ hp', bind_tc_ok, uncurry_apply_pair, spec_ok]
          refine ⟨_, rfl, by simpa using g1, fun p hp => ?_⟩
          simp only [alloc.vec.Vec.set_val_eq, List.getElem_set, cast32, toOffer, hr]
          split
          · rename_i e; simp [e]
          · rename_i e; rw [g2]; simp [e]
        · rename_i hr
          exact (spec_ok _).2 ⟨_, rfl, g1, fun p hp => by rw [g2]; simp [toOffer, hr]⟩
      · rintro it it' y e ⟨g1, g2⟩
        simp only [core.Relay.busy_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
        refine ⟨_, rfl, g1, fun p hp => ?_⟩
        rw [g2, List.take_of_length_le (l := s.wants[w.val].offers) (by simp [ew, toWant])]
    step with inner as ⟨y, g1, g2⟩
    refine ⟨_, rfl, g1, fun p hp => ?_⟩
    rw [g2, List.take_add_one, List.getElem?_eq_getElem hw', List.any_append]
    simp only [Option.toList_some, List.any_cons, List.any_nil, Bool.or_false]
  · rintro it it' x e ⟨h1, h2⟩
    simp only [core.Relay.busy_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, h1, fun p hp => ?_⟩
    rw [h2, List.take_of_length_le (by simp [wants_len h])]; rfl

theorem keys_spec (h : Rep LI HI C r s) (hn : C.n ≤ s.peers.length) (x : core.Want) (hx : (toWant x).Ok C) (k : Usize)
    (hk : k.val < x.offers.val.length) (missing : Usize) (secret : U64) (b : Bool) :
    core.Relay.keys LI HI r x k missing secret b ⦃ y =>
      nats y.val = Spec.keys C s (toWant x) (toOffer x.offers.val[k.val]) missing.val secret.val b ⦄ := by
  have hm := usize_max h.fixed.words
  have ok := offer_ok hx (k := k.val) (by simpa [toWant] using hk)
  rw [toWant_offer x hk] at ok
  obtain ⟨o1, ⟨o2, o3, -⟩, -⟩ := ok
  have hl : x.offers.val.length ≤ 2 ^ 16 := by simpa [toWant] using hx.offers_le.1.trans h.fixed.fits.n.2
  have hn' := h.fixed.fits.n
  have hz := h.fixed.fits.size.2
  unfold core.Relay.keys
  simp only [idx _ _ hk, bind_tc_ok, lift, bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref]
  generalize x.offers.val[k.val] = o at *
  have hp : (UScalar.cast .Usize o.peer).val < r.peers.val.length := by
    rw [cast32, ← peers_len h]; exact o1.trans_le hn
  have ep : (toOffer o).shape.signers.length = (alloc.vec.Vec.len o.shape.signers).val := by simp [toOffer, toShape, nats]
  have ey := peer32 h hp
  simp only [idx _ _ hp, bind_tc_ok, Spec.keys]
  rw [ep] at o2 o3 ⊢
  rw [show (toOffer o).peer = o.peer.val from rfl, ey]
  generalize alloc.vec.Vec.len o.shape.signers = parts at *
  generalize r.peers.val[(UScalar.cast .Usize o.peer).val] = y
  step with faults_spec h as ⟨f, hf⟩
  have : f.val ≤ 2 ^ 16 := by rw [hf, Spec.Conf.faults]; omega
  step as ⟨f1, hf1⟩
  step with faults_spec h as ⟨f', hf'⟩
  step with umax as ⟨a, ha⟩
  step with umin as ⟨owed, howed⟩
  step with width_spec h as ⟨w, hw⟩
  step as ⟨m1, hm1⟩
  step as ⟨m2, hm2⟩
  have hprice := usub x.offers.len f1
  generalize core.num.Usize.saturating_sub x.offers.len f1 = price at *
  have hb : owed.val * price.val ≤ 2 ^ 17 * 2 ^ 16 := Nat.mul_le_mul (by omega) (by simp at hprice; omega)
  step as ⟨due, hdue⟩
  step with voted_spec C as ⟨v, hv⟩
  step with cost_spec _ _ h.fixed.words o2 o3 as ⟨c, hc, hc'⟩
  rw [to_vec_eq' core.clone.CloneU64, bind_tc_ok]
  step with order_toss_spec h.fixed.hash as ⟨t, ht⟩
  have : t.val.length = C.size := by rw [ht, h.fixed.fits.hash]
  refine spec_mono (widen_spec _ _ (by simp; omega)) fun z hz' => ?_
  have short : (m2 < due) ↔ (toPeer C y).since * C.share.getD Spec.top * parts.val <
      min (max missing.val C.faults) parts.val * ((toWant x).offers.length - (1 + C.faults)) := by
    have e1 : due.val = min (max missing.val C.faults) parts.val * ((toWant x).offers.length - (1 + C.faults)) := by
      rw [hdue, howed, ha, hprice, hf1, hf, hf']; simp [toWant]
    rw [← e1, ← hw]
    show m2.val < due.val ↔ y.since.val * w.val * parts.val < due.val
    rw [hm2, hm1]
    have h1 : y.since.val * w.val ≤ y.since.val * w.val * parts.val := Nat.le_mul_of_pos_right _ o2
    have h2 : Usize.max ≤ Usize.max * parts.val := Nat.le_mul_of_pos_right _ o2
    rcases le_total (y.since.val * w.val) Usize.max with c | c
    · rw [min_eq_left c]; omega
    · rw [min_eq_right c]; omega
  rw [hz', deref_val, ht]
  simp only [nats, vec_mk_val, Array.val_to_slice, Array.make, Array.from_val, List.map_cons, List.map_nil, bit_val,
    show (toOffer o).subject = o.subject.val from rfl, ← hv, short, usize_cast_u64, hc, Option.isNone_map]
  rfl

variable [Ext]
theorem parts_spec (h : Rep LI HI C r s) (o : core.Offer) : core.Relay.parts LI HI r o ⦃ x =>
    toParts x.1.val = (nats o.shape.signers.val).filterMap (Spec.part s o.subject.val) ∧ Rep LI HI C x.2 s ⦄ := by
  unfold core.Relay.parts core.Relay.parts_loop
  refine index_loop _ (fun k (x : core.Relay L H × alloc.vec.Vec (Slice U8 × alloc.vec.Vec U8)) => Rep LI HI C x.1 s ∧
    toParts x.2.val = ((nats o.shape.signers.val).take k).filterMap (Spec.part s o.subject.val))
    _ _ _ _ (by simp) ⟨h, by simp [toParts]⟩ ?_ ?_
  · rintro i it it' ⟨r1, ps⟩ hi e ⟨h1, h2⟩
    have hi : i.val < o.shape.signers.val.length := by simpa using hi
    have hl : ps.val.length ≤ i.val := by
      have := congrArg List.length h2
      simp only [toParts, List.length_map] at this
      exact this ▸ (List.length_filterMap_le ..).trans (by simp)
    have := o.shape.signers.property
    simp only [core.Relay.parts_loop.body, e, bind_tc_ok, uncurry_apply_pair, idx _ _ hi,
      bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref]
    rw [List.take_add_one, List.getElem?_eq_getElem (by simpa [nats] using hi), List.filterMap_append, ← h2]
    simp only [nats, List.getElem_map, Option.toList_some, List.filterMap_cons, List.filterMap_nil]
    step with part_spec h1 as ⟨p, r2, hp, hr⟩
    rw [← hp]
    cases p with
    | none => exact (spec_ok _).2 ⟨_, rfl, hr, by simp⟩
    | some p =>
      dsimp only
      step as ⟨ps1, hps⟩
      exact ⟨_, rfl, hr, by simp [hps, toParts]⟩
  · rintro it it' ⟨r1, ps⟩ e ⟨h1, h2⟩
    simp only [core.Relay.parts_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rw [h2, List.take_of_length_le (by simp [nats])], h1⟩

def toRank (e : core.Rank) : List ℕ × ℕ := (nats e.keys.val, e.offer.val)
def toGiven (e : Usize × Slice U8) : ℕ × Spec.Bytes := (e.1.val, e.2.val)
def toSurvey (v : core.Survey) : Spec.Survey := ⟨v.order.val.map toRank, v.rebuilt.map toGiven, v.again.val.map toGiven⟩

omit [Ext] in
theorem keys_lt (a b : alloc.vec.Vec U64) : core.cmp.PartialOrd.lt.trait_default
    (chain_relay.alloc.vec.Vec.Insts.CoreCmpPartialOrdVec Global Global core.cmp.PartialOrdU64) a b =
      ok (decide (nats a.val < nats b.val)) := by
  have : PCmp (chain_relay.alloc.vec.Vec.Insts.CoreCmpPartialOrdVec Global Global core.cmp.PartialOrdU64) :=
    ⟨fun a b => listCmp_eq _ (fun x y => PCmp.cmp x y) a.val b.val⟩
  rw [@lt_default _ _ _ _ _ this]; congr 1; exact decide_eq_decide.2 Iff.rfl

omit [Ext] in
theorem place_spec (order : alloc.vec.Vec core.Rank) (keys : alloc.vec.Vec U64) (k : Usize)
    (hl : order.val.length < Usize.max) {β : Type} (f : alloc.vec.Vec core.Rank → Result β) (post : β → Prop)
    (hf : ∀ v : alloc.vec.Vec core.Rank, v.val.map toRank =
      Spec.insertBy (·.1 < ·.1) (nats keys.val, k.val) (order.val.map toRank) → f v ⦃ post ⦄) :
    (do let (o, _) ← core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
          (core.Relay.look.closure.Insts.CoreOpsFunctionFnMutTupleSharedRankBool LI HI) ⟨alloc.vec.Vec.deref order, 0⟩ keys
        let v ← core.put order (core.option.Option.unwrap_or o order.len) ({ keys, offer := k } : core.Rank)
        f v) ⦃ post ⦄ := by
  have p := position_spec (core.Relay.look.closure.Insts.CoreOpsFunctionFnMutTupleSharedRankBool LI HI) keys
    (fun e => decide (nats keys.val < nats e.keys.val)) (alloc.vec.Vec.deref order) fun e _ => by
      show core.Relay.look.closure.Insts.CoreOpsFunctionFnMutTupleSharedRankBool.call_mut LI HI keys e = _
      simp only [core.Relay.look.closure.Insts.CoreOpsFunctionFnMutTupleSharedRankBool.call_mut, keys_lt, bind_tc_ok]
  step with p as ⟨o, _, ho⟩
  have at' : (core.option.Option.unwrap_or o order.len).val =
      order.val.findIdx fun e => decide (nats keys.val < nats e.keys.val) := by
    rw [List.findIdx_eq_getD_findIdx?, ← deref_val order, ← ho]
    cases o <;> simp [core.option.Option.unwrap_or]
  have : (core.option.Option.unwrap_or o order.len).val ≤ order.val.length := at' ▸ List.findIdx_le_length
  step as ⟨v, hv⟩
  refine hf v ?_
  rw [hv, at', List.map_insertIdx, Spec.insertBy, List.findIdx_map]; rfl

theorem look_spec (h : Rep LI HI C r s) (fine : Spec.Ok C s) (x : core.Want) (hx : (toWant x).Ok C) (k : Usize)
    (hk : k.val < x.offers.val.length) (secret : U64) (b : Bool) (v : core.Survey)
    (hv : v.order.val.length + v.again.val.length ≤ k.val) : core.Relay.look LI HI r x k secret b v ⦃ y =>
      Rep LI HI C y.1 s ∧ toSurvey y.2 = Spec.look C s (toWant x) secret.val b (toSurvey v) k.val ⦄ := by
  have ok := offer_ok hx (k := k.val) (by simpa [toWant] using hk)
  have := x.offers.property
  have hz := h.fixed.fits.size.2
  unfold core.Relay.look Spec.look
  rw [toWant_offer x hk] at ok ⊢
  simp only [idx _ _ hk, bind_tc_ok, iter_eq, lift]
  have keys := fun r1 (h1 : Rep LI HI C r1 s) m => keys_spec h1 fine.peers.1 x hx k hk m secret b
  generalize x.offers.val[k.val] = o at *
  step with parts_spec h as ⟨ps, r1, hps, h1⟩
  have es : (toOffer o).shape.signers = nats o.shape.signers.val := rfl
  have hl : ps.val.length ≤ o.shape.signers.val.length := by
    have := congrArg List.length hps
    simp only [toParts, List.length_map] at this
    exact this ▸ (List.length_filterMap_le ..).trans (by simp [nats])
  step as ⟨m, hm⟩
  rw [show (toOffer o).subject = o.subject.val from rfl, es, ← hps]
  have em : (nats o.shape.signers.val).length - (toParts ps.val).length = m.val := by simp [nats, toParts, hm]
  rw [em]
  have tail : (if o.running then Result.ok (r1, v) else do
      let keys ← core.Relay.keys LI HI r1 x k m secret b
      let (o, _) ← core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
          (core.Relay.look.closure.Insts.CoreOpsFunctionFnMutTupleSharedRankBool LI HI) ⟨alloc.vec.Vec.deref v.order, 0⟩ keys
      let w ← core.put v.order (core.option.Option.unwrap_or o v.order.len) ({ keys, offer := k } : core.Rank)
      Result.ok (r1, { v with order := w })) ⦃ y => Rep LI HI C y.1 s ∧ toSurvey y.2 =
        if (toOffer o).running then toSurvey v else { toSurvey v with order := (Spec.insertBy (·.1 < ·.1)
          (Spec.keys C s (toWant x) (toOffer o) m.val secret.val b, k.val) (toSurvey v).order) } ⦄ := by
    rw [show (toOffer o).running = o.running from rfl]
    split
    · exact (spec_ok _).2 ⟨h1, rfl⟩
    · step with keys r1 h1 as ⟨ks, hks⟩
      refine place_spec _ _ _ (by omega) _ _ fun w hw => (spec_ok _).2 ⟨h1, ?_⟩
      simp only [toSurvey, hw, hks]
  split
  · rename_i h0
    have h0 : m.val = 0 := by simp [h0]
    have hp : ∀ y ∈ toParts (alloc.vec.Vec.deref ps).val, y.1.length < 2 ^ 32 ∧ y.2.length ≤ 2 ^ 16 := by
      intro y hy
      rw [deref_val, hps] at hy
      obtain ⟨j, -, hj⟩ := List.mem_filterMap.1 hy
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hj
      have hu := List.mem_of_find?_eq_some hu
      have : u.Ok C := by
        by_cases c : j < s.peers.length
        · rw [Spec.State.peer, List.getD_eq_getElem _ _ c] at hu
          exact fine.votes _ (List.getElem_mem c) u hu
        · rw [Spec.State.peer, List.getD_eq_default _ _ (by omega)] at hu; simp at hu
      exact ⟨this.2.1, by rw [this.1, Spec.Conf.partDigest, h.fixed.fits.hash]; exact hz⟩
    have o2 : o.shape.signers.val.length ≤ 2 ^ 17 := by simpa [es, nats] using ok.2.1.2.1
    step with join_spec h1 o ok _ (by rw [deref_val]; omega) hp as ⟨j, hj⟩
    rw [if_pos h0, ← deref_val ps, ← hj]
    cases j with
    | none => exact tail
    | some msg =>
      simp only [Option.map_some, contains_peer, bind_tc_ok, deref_val]
      rw [show (toOffer o).peer = o.peer.val from rfl, show (toWant x).gave = nats x.gave.val from rfl]
      by_cases c : o.peer.val ∈ nats x.gave.val
      · simp only [c, decide_true, if_true]
        step as ⟨a, ha⟩
        exact ⟨h1, by simp [toSurvey, ha, toGiven]⟩
      · simp only [c, decide_false, Bool.false_eq_true, if_false, spec_ok]
        exact ⟨h1, rfl⟩
  · rename_i h0
    have h0 : ¬m.val = 0 := by scalar_tac
    simp only [h0, if_false]
    exact tail

theorem survey_spec (h : Rep LI HI C r s) (fine : Spec.Ok C s) (x : core.Want) (hx : (toWant x).Ok C) (secret : U64) :
    core.Relay.survey LI HI r x secret ⦃ y =>
      toSurvey y.1 = Spec.survey C s (toWant x) secret.val ∧ Rep LI HI C y.2 s ⦄ := by
  unfold core.Relay.survey core.Relay.survey_loop
  step with busy_spec h fine as ⟨busy, b1, b2⟩
  refine index_loop _ (fun k (y : core.Relay L H × core.Survey) => Rep LI HI C y.1 s ∧
    toSurvey y.2 = surveyTo C s (toWant x) secret.val k) _ _ _ _ (by simp) ⟨h, rfl⟩ ?_ ?_
  · rintro k it it' ⟨r1, v⟩ hk e ⟨h1, h2⟩
    have hk : k.val < x.offers.val.length := by simpa using hk
    have ok := offer_ok hx (k := k.val) (by simpa [toWant] using hk)
    have wi := (within_surveyTo (C := C) (s := s) (toWant x) secret.val k.val).count
    dsimp only at h1 h2
    rw [surveyTo_succ, ← h2]
    rw [← h2] at wi
    have look := fun b => look_spec h1 fine x hx k hk secret b v (by simpa [toSurvey] using wi)
    simp only [core.Relay.survey_loop.body, e, bind_tc_ok, uncurry_apply_pair, idx _ _ hk, lift]
    rw [toWant_offer x hk] at ok ⊢
    generalize x.offers.val[k.val] = o at *
    have hp : (UScalar.cast .Usize o.peer).val < r1.peers.val.length := by
      rw [cast32, ← peers_len h1]; exact ok.1.trans_le fine.peers.1
    have hb : (UScalar.cast .Usize o.peer).val < busy.val.length := by rw [cast32, b1]; exact ok.1
    rw [show (toOffer o).peer = o.peer.val from rfl, show (toOffer o).fresh = o.fresh from rfl, peer32 h1 hp]
    simp only [idx _ _ hp, idx _ _ hb, bind_tc_ok, b2, cast32, core.option.Option.is_none,
      show (toSurvey v).rebuilt = none ↔ v.rebuilt.isNone from by simp [toSurvey],
      show ∀ y, (toPeer C y).blocked = y.blocked from fun _ => rfl]
    split
    · split
      · split
        · exact (spec_ok _).2 ⟨_, rfl, h1, by simp [*]⟩
        · step with look as ⟨r2, v2, g1, g2⟩
          exact ⟨_, rfl, g1, by simp [*]⟩
      · exact (spec_ok _).2 ⟨_, rfl, h1, by simp [*]⟩
    · exact (spec_ok _).2 ⟨_, rfl, h1, by simp [*]⟩
  · rintro it it' ⟨r1, v⟩ e ⟨h1, h2⟩
    simp only [core.Relay.survey_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rw [h2]; simp only [alloc.vec.Vec.len_val, toWant, Spec.survey, surveyTo, List.length_map], h1⟩

end Refine.ChainRelay.Round
