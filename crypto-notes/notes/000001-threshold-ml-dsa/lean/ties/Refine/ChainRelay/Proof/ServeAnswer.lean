import Refine.ChainRelay.Proof.ServeCharge
/-! Rule 7 in the code: one answer, and the loop of answers. -/
namespace Refine.ChainRelay
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_relay Rust Refine.Maps
variable {L H : Type} {LI : layout.Layout L} {HI : ext.Hash H} {C : Spec.Conf} {r : core.Relay L H} {s : Spec.State}
  (now : core.time.Duration)

theorem drained_eq (C : Spec.Conf) (s : Spec.State) (t : ℕ) : ∃ c, Spec.drained C s t = { s with cycle := c } := by
  unfold Spec.drained; split <;> exact ⟨_, rfl⟩

theorem answer_spec [Ext] (h : Rep LI HI C r s) (ok : Spec.Ok C s) (ha : s.actions.length < 2 ^ 63) (i : Usize)
    (hi : i.val < s.waiting.length) :
    core.Relay.answer LI HI r now i ⦃ x => Rep LI HI C x (Spec.answer C s now.nanos i.val) ⦄ := by
  obtain ⟨hp, hm, hd⟩ := ask_ok ok hi
  have hs := h.fixed.fits.size.2
  have mx := h.max
  rw [h.waiting_len] at hi
  unfold core.Relay.answer Spec.answer
  rw [h.ask hi] at hp hm hd ⊢
  refine spec_bind (remove_spec _ _ i hi) fun ⟨w, v⟩ ⟨hw, hv⟩ => ?_
  dsimp only at hw hv
  rw [← hw] at hp hm hd ⊢
  have h1 := h.setWaiting (v := v) (l := s.waiting.eraseIdx i.val) (by rw [hv, map_eraseIdx, ← h.waiting])
  refine spec_bind (cycle_of_spec h1 w.peer hp) fun c hc => ?_
  replace hc : c.val = Spec.cycleOf C s (toWaiting w).peer := hc
  have e : (if place w.peer < r.n then .ok (c, r.outer) else .ok (r.cycle, c) : Result (U64 × U64)) =
      .ok (if place w.peer < r.n then c else r.cycle, if place w.peer < r.n then r.outer else c) := by split <;> rfl
  simp only [lift_eq, bind_tc_ok, e, Std.uncurry_apply_pair, ← hc]
  have h2 := (h1.setCycles (if place w.peer < r.n then c else r.cycle) (if place w.peer < r.n then r.outer else c)).to
    (t := if (toWaiting w).peer < C.n then { { s with waiting := s.waiting.eraseIdx i.val } with cycle := c.val }
      else { { s with waiting := s.waiting.eraseIdx i.val } with outer := c.val }) (by
      simp only [UScalar.lt_equiv, place_val, h.n, toWaiting]
      split <;> simp [← h.cycle, ← h.outer])
  refine spec_bind (drained_spec h2 now) fun r1 h3 => ?_
  obtain ⟨a, b, e3⟩ : ∃ a b, Spec.drained C (if (toWaiting w).peer < C.n then
      { { s with waiting := s.waiting.eraseIdx i.val } with cycle := c.val }
      else { { s with waiting := s.waiting.eraseIdx i.val } with outer := c.val }) now.nanos =
      { s with waiting := s.waiting.eraseIdx i.val, cycle := a, outer := b } := by
    obtain ⟨a, e⟩ := drained_eq C (if (toWaiting w).peer < C.n then
      { { s with waiting := s.waiting.eraseIdx i.val } with cycle := c.val }
      else { { s with waiting := s.waiting.eraseIdx i.val } with outer := c.val }) now.nanos
    rw [e]; split <;> exact ⟨_, _, rfl⟩
  rw [e3] at h3 ⊢
  have ok3 : Spec.Ok C { s with waiting := s.waiting.eraseIdx i.val, cycle := a, outer := b } :=
    { ok with waiting := fun x hx => ok.waiting x (List.mem_of_mem_eraseIdx hx) }
  have ek : s.kept = r1.kept.val.map toKept := h3.kept
  have hd' : w.digest.val.length ≤ 2 ^ 16 := by simp only [toWaiting] at hd; omega
  rw [iter_eq, bind_tc_ok]
  refine spec_bind (position_spec _ _ (fun k => decide ((toKept k).digest = (toWaiting w).digest ∧
    (toKept k).digests.length = (toWaiting w).missing.length)) _ fun k _ => ?_) fun ⟨o, _⟩ ho => ?_
  · by_cases c : k.digest.val = w.digest.val <;>
      simp [core.Relay.answer.closure.Insts.CoreOpsFunctionFnMutTupleSharedKeptBool.call_mut,
        core.Relay.answer.closure.Insts.CoreOpsFunctionFnTupleSharedKeptBool.call, bytes_eq, toKept, toWaiting, c,
        UScalar.eq_equiv]
  rw [deref_val] at ho
  have ef : Spec.keptFor s (toWaiting w) = (r1.kept.val.find? fun k => decide ((toKept k).digest = (toWaiting w).digest ∧
      (toKept k).digests.length = (toWaiting w).missing.length)).map toKept := by
    rw [Spec.keptFor, ek, List.find?_map]; rfl
  cases o with
  | none => rw [ef, find_of_none ho.symm]; exact refuse_spec h3 ha _ _ hd'
  | some k =>
    have hk : k.val < r1.kept.val.length := findIdx_lt ho.symm
    have hfit := (List.findIdx?_eq_some_iff_getElem.1 ho.symm).2.1
    rw [ef, find_of_findIdx ho.symm]
    simp only [decide_eq_true_eq] at hfit
    obtain ⟨k1, -, k3, -⟩ := ok.kept (toKept r1.kept.val[k.val]) (by rw [ek]; exact List.mem_map_of_mem (List.getElem_mem hk))
    have hlen : r1.kept.val[k.val].digests.val.length = w.missing.val.length := by simpa [toKept, toWaiting] using hfit.2
    dsimp only [Option.map_some]
    refine spec_bind (ones_spec _) fun n hn => ?_
    rw [deref_val] at hn
    refine spec_bind (charge_spec h3 ok3 k hk w.peer hp n (by rw [hn, hlen]; exact List.count_le_length) w.toss)
      fun ⟨b', r2⟩ ⟨hb, h4⟩ => ?_
    dsimp only at hb h4
    rw [hn] at hb h4
    replace hb : b' = Spec.sends C s (toKept r1.kept.val[k.val]) (toWaiting w).peer
      ((toWaiting w).missing.count true) (toWaiting w).toss := hb
    rw [← hb]
    simp only [Std.uncurry_apply_pair]
    split
    next =>
      have ek2 : r2.kept.val.map toKept = r1.kept.val.map toKept := h4.kept.symm.trans ek
      have hk2 : k.val < r2.kept.val.length := by have := congrArg List.length ek2; simp at this; omega
      have eK : toKept r2.kept.val[k.val] = toKept r1.kept.val[k.val] := by
        have := List.getElem_of_eq ek2 (i := k.val) (by simpa using hk2); simpa using this
      rw [← eK] at k1 k3
      have hlen2 : r2.kept.val[k.val].digests.val.length = w.missing.val.length := by
        have := congrArg (·.digests.length) eK; simp only [toKept, List.length_map] at this; omega
      rw [idx_eq _ _ hk2, bind_tc_ok]
      refine spec_bind (fill_spec h.fixed.words _ _ (by simpa [toWaiting] using hm)
        (by simpa [toKept, hlen2] using k1) k3) fun body ⟨hbody, hbl⟩ => ?_
      rw [eK, deref_val] at hbody
      refine spec_bind (bytes_from_vec_spec _) fun b1 hb1 => ?_
      have hl : (toMessage (.Fill w.digest b1)).encode.length ≤ 2 ^ 42 := by
        simp [toMessage, Spec.Message.encode, hb1]; omega
      refine spec_bind (encode_spec h.fixed.words _ (by omega)) fun fill hfill => ?_
      have ef : fill.val = (Spec.Message.fill (toWaiting w).digest
          ((toKept r1.kept.val[k.val]).fill (toWaiting w).missing)).encode := by
        rw [hfill, toMessage, hb1, hbody]; rfl
      rw [← ef]
      have hp2 : (place w.peer).val < r2.peers.val.length := by
        rw [← h4.peers_len]; simpa [Spec.charge, Spec.State.onPeer, toWaiting] using hp
      have fr : s.freeAt = r2.free_at.nanos := h4.freeAt
      have ec : s.counts = toCounts r2.counts := h4.counts
      have ea : s.actions = r2.actions.val.map toAction := h4.actions
      have la : r2.actions.val.length < Usize.max := by have := h4.actions_len; change s.actions.length = _ at this; omega
      refine spec_bind (Pₘ := fun x => x.1 = r2.settings.rate ∧ x.2.nanos = match C.rate with
        | some rate => Spec.after (max s.freeAt (now.nanos - Spec.slack)) (min (fill.val.length * 10 ^ 9) Spec.top / rate)
        | none => s.freeAt) ?_ fun ⟨o1, d⟩ ⟨e1, e2⟩ => ?_
      · rw [h4.rate]
        cases r2.settings.rate with
        | none => exact (spec_ok _).2 ⟨rfl, fr.symm⟩
        | some rate =>
          have : 0 < rate.val.val := Nat.pos_of_ne_zero rate.property
          dsimp only [Option.map_some]
          refine spec_bind (bytes_len_spec _) fun x1 y1 => ?_
          refine spec_bind (u64_saturating_mul_spec _ _) fun x2 y2 => ?_
          refine spec_bind (nonZero_get_spec _ _) fun x3 y3 => ?_
          replace y3 : x3 = rate.val := y3
          refine spec_bind (U64.div_spec x2 (y := x3) (by rw [y3]; omega)) fun x4 y4 => ?_
          step as ⟨x5, y5⟩
          step as ⟨x6, y6⟩
          step as ⟨x7, y7⟩
          step as ⟨x8, y8⟩
          step as ⟨x9, y9⟩
          rw [y9, after_eq, y8, y7, y6, y5, y4, y3, y2, usize_cast_u64, y1, fr]
          simp [top_eq, U64.max_eq]
      dsimp only at e1 e2
      subst e1
      simp only [Std.uncurry_apply_pair]
      refine spec_bind (bump_spec _) fun n1 m1 => ?_
      refine spec_bind (bytes_len_spec _) fun n2 m2 => ?_
      simp only [idx_mut_eq _ _ hp2, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (alloc.vec.Vec.push_spec _ _ la) fun acts hacts => ?_
      have h5 := h4.onPeer (i := w.peer.val) (by simpa using hp2)
        (v := r2.peers.set (place w.peer) { r2.peers.val[(place w.peer).val] with
          cycle := core.num.U64.saturating_add c 1#u64 }) (by simp; rfl) (fun y => { y with cycle := Spec.plus c.val 1 })
        (by rw [h4.peer (by simpa using hp2)]; simp [toPeer, sat_u64])
      refine (spec_ok _).2 ((h5.sent d acts _).to ?_)
      congr 1
      · simp [ea, hacts, toAction, toWaiting]
      · simp [toCounts, ec, m1, m2, sat_u64]
    next => exact refuse_spec h4 ha _ _ hd'

theorem answer_frame (t i : ℕ) : (Spec.answer C s t i).waiting = s.waiting.eraseIdx i ∧
    (Spec.answer C s t i).actions.length = s.actions.length + 1 := by
  unfold Spec.answer
  obtain ⟨a, e⟩ := drained_eq C (if (s.ask i).peer < C.n then
    { { s with waiting := s.waiting.eraseIdx i } with cycle := Spec.cycleOf C s (s.ask i).peer }
    else { { s with waiting := s.waiting.eraseIdx i } with outer := Spec.cycleOf C s (s.ask i).peer }) t
  simp only [e]
  split
  · split <;> simp [Spec.refuse, Spec.State.emit, Spec.State.count]
  · split <;> split <;> simp [Spec.refuse, Spec.State.emit, Spec.State.count, Spec.charge, Spec.State.onPeer]

theorem next_lt {t i : ℕ} (h : Spec.next C s t = some i) : i < s.waiting.length := by
  unfold Spec.next at h
  split at h
  · cases h
  · exact List.mem_range.1 (List.mem_filter.1 (least_mem h)).1

theorem serve_spec [Ext] (h : Rep LI HI C r s) (ok : Spec.Ok C s) (ha : s.actions.length + s.waiting.length < 2 ^ 63) :
    core.Relay.serve LI HI r now ⦃ x => Rep LI HI C x (Spec.serve C s now.nanos) ⦄ := by
  unfold core.Relay.serve core.Relay.serve_loop
  refine loop.spec_decr_nat (fun x => x.waiting.val.length) (fun x => ∃ t, Rep LI HI C x t ∧ Spec.Ok C t ∧
    t.actions.length + t.waiting.length < 2 ^ 63 ∧ Spec.serve C t now.nanos = Spec.serve C s now.nanos) _ _ _ ?_
    ⟨s, h, ok, ha, rfl⟩
  rintro x ⟨t, ht, okt, hat, e⟩
  unfold core.Relay.serve_loop.body
  refine spec_bind (next_spec now ht okt) fun o ho => ?_
  cases o with
  | none =>
    have : Spec.serveOne C t now.nanos = t := by rw [Spec.serveOne, ← ho]; rfl
    exact (spec_ok _).2 (ht.to (by rw [← e, Spec.serve, Function.iterate_fixed this]))
  | some i =>
    have hi := next_lt ho.symm
    have e1 : Spec.serveOne C t now.nanos = Spec.answer C t now.nanos i.val := by rw [Spec.serveOne, ← ho]; rfl
    obtain ⟨f1, f2⟩ := answer_frame (C := C) (s := t) now.nanos i.val
    have f3 : (Spec.answer C t now.nanos i.val).waiting.length + 1 = t.waiting.length := by
      rw [f1, List.length_eraseIdx_of_lt hi]; omega
    refine spec_bind (answer_spec now ht okt (by omega) i hi) fun y hy => (spec_ok _).2 ⟨⟨_, hy, okt.answer _, by omega, ?_⟩, ?_⟩
    · rw [← e, Spec.serve, Spec.serve, ← f3, Function.iterate_succ_apply, e1]
    · have := hy.waiting_len; have := ht.waiting_len; omega

end Refine.ChainRelay
