import Refine.ChainRelay.Proof.AskerParts
/-! Rule 8 in the code: a refusal or an answer arrives. -/
namespace Refine.ChainRelay
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_relay Rust Refine.Maps
variable {L H : Type} {LI : layout.Layout L} {HI : ext.Hash H} {C : Spec.Conf} {r : core.Relay L H} {s : Spec.State}
  (now : core.time.Duration)

theorem open_since_eq (o : core.Offer) (t : core.time.Duration) : core.Offer.open_since o t =
    ok (decide ((toOffer o).running ∧ (toOffer o).opened.any (t.nanos ≤ ·))) := by
  unfold core.Offer.open_since toOffer
  cases o.open <;> cases o.running <;> simp [time_le]

/-- The relay with offer k of the wanted slot w written anew. -/
theorem Rep.onOffer (h : Rep LI HI C r s) {w k : ℕ} (hw : w < r.wants.val.length)
    (hk : k < r.wants.val[w].offers.val.length) {v : alloc.vec.Vec core.Want} {u : alloc.vec.Vec core.Offer}
    {y : core.Offer} (hu : u.val = r.wants.val[w].offers.val.set k y)
    (hv : v.val = r.wants.val.set w { r.wants.val[w] with offers := u }) (f : Spec.Offer → Spec.Offer)
    (e : toOffer y = f (toOffer r.wants.val[w].offers.val[k])) :
    Rep LI HI C { r with wants := v } (s.onWant w (·.onOffer k f)) :=
  h.onWant hw hv _ (by rw [h.want hw]; simp only [toWant, Spec.Want.onOffer, hu, map_set _ _ hk y f e])

theorem failed_spec [Ext] (h : Rep LI HI C r s) (ok : Spec.Ok C s) (up : Spec.Rising s) (p : U32) (d : Slice U8) :
    core.Relay.failed LI HI r now p d ⦃ x => x.1 = true ∧ Rep LI HI C x.2 (Spec.failed s now.nanos p.val d.val) ⦄ := by
  unfold core.Relay.failed Spec.failed
  refine spec_bind (open_ask_spec h up p d) fun o ho => ?_
  rw [← ho]
  match o, ho with
  | none, _ => exact (spec_ok _).2 ⟨rfl, h⟩
  | some (w, k), ho =>
    obtain ⟨hw, hk, hp⟩ := openAsk_lt ho.symm
    have hw' : w.val < r.wants.val.length := by rwa [← h.wants_len]
    have ew := h.want hw'
    have hk' : k.val < r.wants.val[w.val].offers.val.length := by simpa [ew, toWant] using hk
    have pn : p.val < s.peers.length := by
      have := (ok.wants _ (want_mem hw)).1 ((s.want w.val).offer k.val)
        (by simp [Spec.Want.offer, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk])
      have := this.1
      have := ok.peers.1
      dsimp only at hp; omega
    have l1 : ∀ x, w.val < (r.wants.set w x).val.length := fun x => by simpa using hw'
    have l2 : ∀ x, k.val < (r.wants.val[w.val].offers.set k x).val.length := fun x => by simpa using hk'
    simp only [idx_eq _ _ hw', idx_eq _ _ hk', idx_mut_eq _ _ hw', idx_mut_eq _ _ hk', bind_tc_ok, Std.uncurry_apply_pair,
      idx_mut_eq _ _ (l1 _), alloc.vec.Vec.set_val_eq, List.getElem_set_self, idx_mut_eq _ _ (l2 _), Option.map_some,
      ew, toWant_offer _ hk']
    have h1 : ∀ {v : alloc.vec.Vec core.Want} {u : alloc.vec.Vec core.Offer},
        v.val = r.wants.val.set w.val { r.wants.val[w.val] with offers := u } → u.val = r.wants.val[w.val].offers.val.set
          k.val { r.wants.val[w.val].offers.val[k.val] with «open» := none, running := false } →
        Rep LI HI C { r with wants := v } (s.onWant w.val (·.onOffer k.val fun o =>
          { o with opened := none, running := false })) := fun hv hu => h.onOffer hw' hk' hu hv _ rfl
    have pn1 : p.val < (s.onWant w.val (·.onOffer k.val fun o => { o with opened := none, running := false })).peers.length := pn
    have wn1 : w.val < (s.onWant w.val (·.onOffer k.val fun o => { o with opened := none, running := false })).wants.length := by
      simpa [Spec.State.onWant] using hw
    generalize (s.onWant w.val fun x => x.onOffer k.val fun o => { o with opened := none, running := false }) = s1
      at h1 pn1 wn1 ⊢
    split
    next c =>
      rw [if_neg (by simpa [toOffer] using c)]
      refine spec_bind (mark_spec (h1 (by simp; rfl) (by simp)) p pn1 r.step) fun r1 h2 => ?_
      rw [← h.step] at h2
      have hw1 : w.val < r1.wants.val.length := by rw [← h2.wants_len]; exact wn1
      have e1 : s1.want w.val = toWant r1.wants.val[w.val] := h2.want hw1
      simp only [idx_eq _ _ hw1, idx_mut_eq _ _ hw1, bind_tc_ok, iter_eq, Std.uncurry_apply_pair]
      refine spec_bind (any_spec' _ _ (fun o => decide ((toOffer o).running ∧ (toOffer o).opened.any
        (r1.wants.val[w.val].began.nanos ≤ ·))) _ fun o _ => ?_) fun ⟨b, _⟩ hb => ?_
      · simp only [core.Relay.failed.closure.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool.call_mut, open_since_eq,
          bind_tc_ok]
      have eb : ((s1.want w.val).offers.any fun o => o.running ∧ o.opened.any ((s1.want w.val).began ≤ ·)) = b := by
        rw [deref_val] at hb; rw [e1, toWant, List.any_map]; exact hb.symm
      refine spec_bind (alloc.vec.Vec.is_empty_spec _ _) fun g hg => ?_
      have eg : (s1.want w.val).given = [] ↔ g = true := by rw [e1, hg]; simp [toWant]
      simp only [eb, eg]
      cases g <;> cases b
      · exact (spec_ok _).2 ⟨rfl, by simpa using h2⟩
      · exact (spec_ok _).2 ⟨rfl, by simpa using h2⟩
      · refine (spec_ok _).2 ⟨rfl, ?_⟩
        rw [if_pos (by simp)]
        exact h2.onWant hw1 (by simp; rfl) _ (by rw [h2.want hw1]; rfl)
      · exact (spec_ok _).2 ⟨rfl, by simpa using h2⟩
    next c =>
      rw [if_pos (by simpa [toOffer] using c)]
      exact (spec_ok _).2 ⟨rfl, h1 (by simp; rfl) (by simp)⟩

theorem gather_spec [Ext] (h : Rep LI HI C r s) (subject : Slice U8) (signers : Slice U32) (len : Usize)
    (bits : Slice Bool) (sent : Slice U8) (hl : bits.val.length = signers.val.length)
    (hs : sent.val.length = (signers.val.length + 7) / 8 + bits.val.count true * len.val) :
    core.Relay.gather LI HI r subject signers len bits sent ⦃ x =>
      x.1.map (toParts ·.val) = Spec.gather C s subject.val len.val ((nats signers.val).zip bits.val)
        (sent.val.drop ((signers.val.length + 7) / 8)) ∧ Rep LI HI C x.2 s ⦄ := by
  unfold core.Relay.gather
  refine spec_bind (core.num.Usize.div_ceil_spec _ _ (by simp)) fun a0 e0 => ?_
  replace e0 : a0.val = (signers.val.length + 7) / 8 := by rw [e0]; simp
  rw [← e0] at hs ⊢
  refine spec_bind (Pₘ := fun x => Rep LI HI C x.1 s ∧ (if x.2.2 then some (toParts x.2.1.val) else none) =
    Spec.gather C s subject.val len.val ((nats signers.val).zip bits.val) (sent.val.drop a0.val)) ?_
    fun ⟨r1, parts, whole⟩ ⟨h1, e⟩ => ?_
  swap
  · refine spec_bind (then_some_spec _ _) fun o ho => (spec_ok _).2 ⟨?_, h1⟩
    rw [← e, ho]; cases whole <;> rfl
  unfold core.Relay.gather_loop
  refine index_loop _ (fun j x => Rep LI HI C x.1 s ∧ x.2.1.val.length ≤ j ∧
    (x.2.2.2 = true → x.2.2.1.val + (bits.val.drop j).count true * len.val = sent.val.length) ∧
    (if x.2.2.2 then (Spec.gather C s subject.val len.val (((nats signers.val).zip bits.val).drop j)
      (sent.val.drop x.2.2.1.val)).map (toParts x.2.1.val ++ ·) else none) =
      Spec.gather C s subject.val len.val ((nats signers.val).zip bits.val) (sent.val.drop a0.val)) _ _ _ _ (by simp)
    ⟨h, by simp, fun _ => by simp [hs], by simp [toParts]⟩ ?_ ?_
  · intro i it it' ⟨x, parts, a, whole⟩ hi e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    have hi : i.val < signers.val.length := by simpa using hi
    have hb : i.val < bits.val.length := by omega
    have := signers.property
    have := sent.property
    have hz : i.val < ((nats signers.val).zip bits.val).length := by simp [nats, hi, hb]
    simp only [core.Relay.gather_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, sidx_eq _ _ hi, sidx_eq _ _ hb]
    cases whole
    · exact (spec_ok _).2 ⟨_, rfl, h1, by dsimp only; omega, by simp, h4⟩
    replace h3 := h3 rfl
    rw [List.drop_eq_getElem_cons hz, List.getElem_zip] at h4
    rw [List.drop_eq_getElem_cons hb] at h3
    simp only [if_true] at h4 ⊢
    split
    next c =>
      rw [c] at h3 h4
      rw [List.count_cons_self, Nat.succ_mul] at h3
      step as ⟨b, eb⟩
      refine spec_bind (bytes_slice_between_spec _ _ (by dsimp only; omega) (by dsimp only; omega)) fun pt hpt => ?_
      step as ⟨a', ea⟩
      refine spec_bind (bytes_deref_spec _) fun pt' e' => ?_
      subst e'
      refine spec_bind (part_digest_spec h.fixed.hash _) fun d hd => ?_
      refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun ps hps => (spec_ok _).2
        ⟨_, rfl, h1, by simp [hps]; omega, fun _ => by dsimp only; omega, ?_⟩
      have : pt'.val = (sent.val.drop a.val).take len.val := by rw [hpt]; dsimp only; rw [eb]; simp
      rw [← h4]
      simp [Spec.gather, hps, toParts, hd, this, ea, Function.comp_def]
    next c =>
      rw [Bool.not_eq_true] at c
      rw [c] at h3 h4
      refine spec_bind (part_spec h1 subject _) fun ⟨o, y⟩ ⟨ho, hy⟩ => ?_
      have en : (nats signers.val)[i.val]'(by simpa [nats] using hi) = signers.val[i.val].val := by simp [nats]
      rw [Spec.gather, en, ← ho] at h4
      cases o with
      | none => exact (spec_ok _).2 ⟨_, rfl, hy, by dsimp only; omega, by simp, by simpa using h4⟩
      | some pt =>
        refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun ps hps => (spec_ok _).2
          ⟨_, rfl, hy, by simp [hps]; omega, fun _ => by simpa using h3, ?_⟩
        rw [← h4]
        simp [hps, toParts, Function.comp_def]
  · intro it it' ⟨x, parts, a, whole⟩ e ⟨h1, _, _, h4⟩
    simp only [core.Relay.gather_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, h1, ?_⟩
    rw [← h4, List.drop_of_length_le (by simp [nats, hl])]
    simp [Spec.gather]

theorem gather_small (f : C.Fits) (ok : Spec.Ok C s) (subject : Spec.Bytes) {len : ℕ} (hl : len < 2 ^ 32) :
    ∀ (l : List (ℕ × Bool)) (sent : Spec.Bytes) {parts}, Spec.gather C s subject len l sent = some parts →
      parts.length = l.length ∧ ∀ x ∈ parts, x.1.length < 2 ^ 32 ∧ x.2.length ≤ 2 ^ 16
  | [], _, _, e => by cases e; simp
  | (_, true) :: l, sent, _, e => by
    obtain ⟨ps, a, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨b, c⟩ := gather_small f ok subject hl l _ a
    refine ⟨by simp [b], List.forall_mem_cons.2 ⟨⟨by simp; omega, ?_⟩, c⟩⟩
    simp only [Spec.Conf.partDigest, f.hash]; exact f.size.2
  | (j, false) :: l, sent, _, e => by
    obtain ⟨x, hx, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨ps, a, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨b, c⟩ := gather_small f ok subject hl l _ a
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hx
    obtain ⟨v1, v2, -⟩ := ok.peer j v (List.mem_of_find?_eq_some hv)
    refine ⟨by simp [b], List.forall_mem_cons.2 ⟨⟨v2, ?_⟩, c⟩⟩
    simp only [v1, Spec.Conf.partDigest, f.hash]; exact f.size.2

theorem filled_spec [Ext] (h : Rep LI HI C r s) (ok : Spec.Ok C s) (up : Spec.Rising s)
    (ha : s.actions.length < 2 ^ 62) (p : U32) (d sent : Slice U8) : core.Relay.filled LI HI r now p d sent ⦃ x =>
      x.1 = (Spec.filled C s now.nanos p.val d.val sent.val).1 ∧
      Rep LI HI C x.2 (Spec.filled C s now.nanos p.val d.val sent.val).2 ⦄ := by
  have mx := h.max
  have fail : ∀ {r1 : core.Relay L H}, Rep LI HI C r1 s → (do
      let (_, y) ← core.Relay.failed LI HI r1 now p d
      .ok (false, y) : Result (Bool × core.Relay L H)) ⦃ x => x.1 = false ∧
        Rep LI HI C x.2 (Spec.failed s now.nanos p.val d.val) ⦄ := fun h1 =>
    spec_bind (failed_spec now h1 ok up p d) fun ⟨_, y⟩ hy => (spec_ok _).2 ⟨rfl, hy.2⟩
  unfold core.Relay.filled Spec.filled
  refine spec_bind (open_ask_spec h up p d) fun o ho => ?_
  rw [← ho]
  match o, ho with
  | none, _ => exact (spec_ok _).2 ⟨rfl, h⟩
  | some (w, k), ho =>
    obtain ⟨hw, hk, -⟩ := openAsk_lt ho.symm
    have hw' : w.val < r.wants.val.length := by rwa [← h.wants_len]
    have ew := h.want hw'
    have hk' : k.val < r.wants.val[w.val].offers.val.length := by simpa [ew, toWant] using hk
    have eo : (s.want w.val).offer k.val = toOffer r.wants.val[w.val].offers.val[k.val] := by rw [ew, toWant_offer _ hk']
    have oko : ((s.want w.val).offer k.val).Ok C := (ok.want w.val).1 _
      (by simp [Spec.Want.offer, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk])
    simp only [idx_eq _ _ hw', idx_eq _ _ hk', bind_tc_ok, Std.uncurry_apply_pair, Option.map_some,
      bytes.bytes.Bytes.Insts.CoreCloneClone.clone, bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref,
      vec_clone_eq]
    generalize r.wants.val[w.val].offers.val[k.val] = x at eo
    have ⟨_, ⟨_, f2, f3, _⟩, _⟩ := eo ▸ oko
    have el : (toOffer x).shape.signers.length = x.shape.signers.val.length := by simp [toOffer, toShape, nats]
    have ep : (toOffer x).shape.part = x.shape.part.val := rfl
    rw [eo, el, ep]
    rw [el] at f2
    rw [ep] at f3
    refine spec_bind (read_bits_spec sent _) fun o1 ho1 => ?_
    rw [vec_len_val] at ho1
    rw [← ho1]
    cases o1 with
    | none => exact fail h
    | some bits =>
      obtain ⟨b1, -⟩ := Spec.readBits_length ho1.symm
      replace b1 : bits.val.length = x.shape.signers.val.length := b1
      have b3 := List.count_le_length (a := true) (l := bits.val)
      have b4 : bits.val.count true * x.shape.part.val ≤ 2 ^ 17 * 2 ^ 32 := Nat.mul_le_mul (by omega) f3.le
      refine spec_bind (bytes_len_spec _) fun n1 e1 => ?_
      refine spec_bind (core.num.Usize.div_ceil_spec _ _ (by simp)) fun n2 e2 => ?_
      replace e2 : n2.val = (x.shape.signers.val.length + 7) / 8 := by rw [e2, vec_len_val]; rfl
      refine spec_bind (ones_spec _) fun n3 e3 => ?_
      rw [deref_val] at e3
      rw [← e3] at b4
      step as ⟨n4, e4⟩
      step as ⟨n5, e5⟩
      rw [e4, e3, e2] at e5
      split
      swap
      next c =>
        have : ¬sent.val.length = (x.shape.signers.val.length + 7) / 8 + bits.val.count true * x.shape.part.val := by
          rw [← e5, ← e1]; simpa [UScalar.eq_equiv] using c
        simp only [Option.map_some, Option.filter, this, decide_false, Bool.false_eq_true, if_false]
        exact fail h
      next c =>
        have hs : sent.val.length = (x.shape.signers.val.length + 7) / 8 + bits.val.count true * x.shape.part.val := by
          rw [← e5, ← e1, c]
        rw [Option.map_some, Option.filter, if_pos (decide_eq_true hs)]
        refine spec_bind (gather_spec h _ _ _ _ sent (by simpa using b1) (by simpa using hs)) fun ⟨o2, r1⟩ ⟨ho2, h1⟩ => ?_
        simp only [deref_val] at ho2 h1
        replace ho2 : o2.map (toParts ·.val) = Spec.gather C s (toOffer x).subject x.shape.part.val
          ((toOffer x).shape.signers.zip bits.val) (sent.val.drop ((x.shape.signers.val.length + 7) / 8)) := ho2
        dsimp only
        rw [← ho2]
        cases o2 with
        | none => exact failed_spec now h1 ok up p d
        | some parts =>
          obtain ⟨g1, g2⟩ := gather_small h.fixed.fits ok _ f3 _ _ ho2.symm
          have hw1 : w.val < r1.wants.val.length := by rwa [← h1.wants_len]
          have ew1 := h1.want hw1
          have hk1 : k.val < r1.wants.val[w.val].offers.val.length := by simpa [ew1, toWant] using hk
          have eo1 : toOffer r1.wants.val[w.val].offers.val[k.val] = toOffer x := by rw [← eo, ew1, toWant_offer _ hk1]
          simp only [uidx_eq _ _ hw1, uidx_eq _ _ hk1, uidx_mut_eq _ _ hw1, uidx_mut_eq _ _ hk1, bind_tc_ok,
            Std.uncurry_apply_pair, Option.map_some]
          refine spec_bind (join_spec h1 _ (by rw [eo1, ← eo]; exact oko) _
            (by simp [toParts, el] at g1; simp; omega) (by simpa using g2)) fun o4 ho4 => ?_
          rw [eo1, deref_val] at ho4
          rw [← ho4]
          cases o4 with
          | none => exact fail h1
          | some m =>
            refine spec_bind (message_digest_spec h.fixed.hash m) fun v hv => spec_bind (bump_spec _) fun n hn => ?_
            have h2 := (h1.onOffer hw1 hk1 (y := { r1.wants.val[w.val].offers.val[k.val] with
                «open» := none, running := false, answer := some v }) (alloc.vec.Vec.set_val_eq _ _ _)
              (alloc.vec.Vec.set_val_eq _ _ _) (fun y => { y with opened := none, running := false, answer := some (C.hash m.val) })
              (by simp [toOffer, hv])).count (c := { r1.counts with pulled := n })
              (fun c => { c with pulled := Spec.plus c.pulled 1 }) (by
                rw [show (Spec.State.onWant _ _ _).counts = toCounts r1.counts from h1.counts]; simp [toCounts, hn])
            have ok2 := ok.onWant w.val (f := (·.onOffer k.val fun y =>
              { y with opened := none, running := false, answer := some (C.hash m.val) }))
              fun _ _ hx => hx.onOffer k.val fun _ _ ho => ⟨ho, rfl⟩
            refine spec_bind (deliver_spec now h2 (ok2.count _) (up.onWant w.val fun _ => rfl)
              (by change s.actions.length < _; omega) p m) fun y hy => (spec_ok _).2 ⟨rfl, hy⟩

end Refine.ChainRelay
