import Refine.ChainRelay.Proof.Serve
import Refine.ChainRelay.Proof.RisingAsker
/-! Rule 9 in the code: a delivery, and a block by the engine. -/
namespace Refine.ChainRelay
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_relay Rust Refine.Maps
variable {L H : Type} {LI : layout.Layout L} {HI : ext.Hash H} {C : Spec.Conf} {r : core.Relay L H} {s : Spec.State}
  (now : core.time.Duration)

theorem admit_has (s : Spec.State) (p : ℕ) : p < (s.admit p).peers.length := by simp [Spec.State.admit]; omega
theorem Rep.payload (h : Rep LI HI C r s) : C.payload = r.payload.val := h.fixed.payload
theorem Rep.epoch (h : Rep LI HI C r s) : C.epoch = r.epoch.val := h.fixed.epoch
theorem u64_eq (a b : U64) : a = b ↔ a.val = b.val := ⟨congrArg _, UScalar.eq_of_val_eq⟩
theorem onWant_self (s : Spec.State) (w : ℕ) : s.onWant w (fun x => x) = s := by
  have : (fun x : Spec.Want => x) = id := rfl
  simp [Spec.State.onWant, this]
theorem want_mem {w : ℕ} (hw : w < s.wants.length) : s.want w ∈ s.wants := by
  simp [Spec.State.want, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw]
theorem peer_mem {p : ℕ} (hp : p < s.peers.length) : s.peer p ∈ s.peers := by
  simp [Spec.State.peer, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]

theorem deliver_spec [Ext] (h : Rep LI HI C r s) (ok : Spec.Ok C s) (up : Spec.Rising s)
    (ha : s.actions.length < 2 ^ 63) (p : U32) (m : Slice U8) :
    core.Relay.deliver LI HI r now p m ⦃ x => Rep LI HI C x (Spec.deliver C s now.nanos p.val m.val) ⦄ := by
  have mx := h.max
  have hn := h.fixed.fits.n.2
  unfold core.Relay.deliver Spec.deliver
  refine spec_bind (admit_spec h p) fun r1 h1 => ?_
  have ok1 : Spec.Ok C (s.admit p.val) := ok.admit p.hBounds
  have hp := admit_has s p.val
  have hp' : p.val < r1.peers.val.length := by rwa [← h1.peers_len]
  have hq : (place p).val < r1.peers.val.length := by simpa using hp'
  have est : s.step = r1.step.val := h1.step
  refine spec_bind (bytes_deref_spec _) fun m' e => ?_
  subst e
  refine spec_bind (read_subject_spec m' _) fun o ho => ?_
  rw [← h1.payload] at ho
  rw [← ho]
  have ha1 : (s.admit p.val).actions.length < 2 ^ 63 := ha
  have up1 : Spec.Rising (s.admit p.val) := up
  generalize s.admit p.val = s1 at h1 ok1 hp ha1 up1
  refine spec_bind (Pₘ := fun x => Rep LI HI C x (match ((o.map toSubject).filter fun x =>
      x.epoch = C.epoch ∧ ¬(s1.peer p.val).blocked ∧ p.val < C.n).bind (s1.wanted ·.slot) with
    | none => s1
    | some w => if p.val ∈ (s1.want w).gave then s1.mark p.val (max s.step 1) else s1.onWant w fun x =>
      { x with gave := x.gave ++ [p.val], given := x.given ++ [(p.val, Spec.after now.nanos C.timeout)],
               due := some (Spec.after now.nanos C.timeout) })) ?_ fun r2 h2 => ?_
  · cases o with
    | none => exact (spec_ok _).2 h1
    | some x =>
      have eb : (s1.peer p.val).blocked = r1.peers.val[(place p).val].blocked := by rw [h1.peer hp']; simp [toPeer]
      simp only [lift_eq, bind_tc_ok, idx_eq _ _ hq, Option.map_some, Option.filter, toSubject, h1.epoch, h1.n, eb,
        u64_eq, UScalar.lt_equiv, place_val]
      split
      next c1 =>
        split
        next c2 => exact (spec_ok _).2 (by simpa [c2] using h1)
        next c2 =>
          split
          next c3 =>
            simp only [c1, c2, c3, Bool.false_eq_true, not_false_eq_true, and_self, decide_true, if_true, Option.bind_some]
            refine spec_bind (wanted_spec h1 up1 x.slot) fun o1 ho1 => ?_
            rw [← ho1]
            cases o1 with
            | none => exact (spec_ok _).2 h1
            | some w =>
              have hw : w.val < s1.wants.length := findIdx_lt ho1.symm
              have hw' : w.val < r1.wants.val.length := by rwa [← h1.wants_len]
              have ew := h1.want hw'
              have okw := ok1.wants _ (want_mem hw)
              have ⟨_, _, g3⟩ := okw.offers_le
              rw [ew] at okw g3
              have eg : (toWant r1.wants.val[w.val]).gave = nats r1.wants.val[w.val].gave.val := rfl
              refine spec_bind (saturating_add_spec _ _) fun t ht => ?_
              rw [after_eq, ← h1.timeout] at ht
              simp only [idx_mut_eq _ _ hw', bind_tc_ok, Std.uncurry_apply_pair, Option.map_some, ew, eg]
              refine spec_bind (add_spec _ p h.fixed.words okw.2.2.2.1) fun ⟨b, v⟩ ⟨hb, hv⟩ => ?_
              dsimp only at hb hv
              subst hb
              have l1 : ∀ x, w.val < (r1.wants.set w x).val.length := fun x => by simpa using hw'
              have l2 : ∀ x y, w.val < ((r1.wants.set w x).set w y).val.length := fun x y => by simpa using hw'
              by_cases was : p.val ∈ nats r1.wants.val[w.val].gave.val
              · simp only [was, not_true, decide_false, Std.uncurry_apply_pair, Bool.false_eq_true, if_false, if_true]
                rw [Spec.add, if_pos was] at hv
                have h2 := (h1.onWant hw' (v := r1.wants.set w { r1.wants.val[w.val] with gave := v }) (by simp; rfl)
                  (fun x => x) (by rw [ew]; simp only [toWant, hv])).to (onWant_self _ _)
                refine spec_bind (max_u64 _ _) fun k hk => ?_
                exact spec_mono (mark_spec h2 p hp k) fun y hy => by rwa [hk, ← est] at hy
              · rw [Spec.add, if_neg was] at hv
                simp only [was, not_false_eq_true, decide_true, Std.uncurry_apply_pair, if_false, if_true,
                  idx_mut_eq _ _ (l1 _), bind_tc_ok, alloc.vec.Vec.set_val_eq, List.getElem_set_self]
                refine spec_bind (alloc.vec.Vec.push_spec _ _ (by simp [toWant] at g3; omega)) fun g hg => ?_
                simp only [idx_mut_eq _ _ (l2 _ _), bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.set_val_eq,
                  List.getElem_set_self, spec_ok]
                exact h1.onWant hw' (by simp; rfl) _ (by rw [ew]; simp [toWant, hv, hg, ht])
          next c3 => exact (spec_ok _).2 (by simpa [c3] using h1)
      next c1 => exact (spec_ok _).2 (by simpa [c1] using h1)
  · have : r2.actions.val.length < Usize.max := by
      rw [← h2.actions_len]
      split
      · omega
      · split <;> (change s1.actions.length < _; omega)
    refine spec_bind (alloc.vec.Vec.push_spec _ _ this) fun v hv => (spec_ok _).2 (h2.emit hv)

theorem max_fold (l : List ℕ) (a : ℕ) : l.foldl max a = max a (l.max?.getD 0) := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, List.max?_cons]; cases l.max? <;> simp [max_assoc]

theorem latest_loop (v : alloc.vec.Vec (U32 × core.time.Duration)) (d : core.time.Duration) :
    core.Want.blocked_loop0 ⟨0#usize, v.len⟩ v d ⦃ x => x.nanos = (v.val.map (·.2.nanos)).foldl max d.nanos ⦄ := by
  unfold core.Want.blocked_loop0
  refine index_loop _ (fun k x => x.nanos = ((v.val.take k).map (·.2.nanos)).foldl max d.nanos) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < v.val.length := by simpa using hi
    simp only [core.Want.blocked_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, idx_eq _ _ hi]
    rw [List.take_succ_eq_append_getElem hi, List.map_append, List.foldl_append, ← hx]
    generalize v.val[i.val] = y
    obtain ⟨_, y⟩ := y
    exact spec_bind (time_max_spec _ _) fun z hz => (spec_ok _).2 ⟨_, rfl, hz⟩
  · intro it it' x e hx
    simpa [core.Want.blocked_loop0.body, e] using hx

theorem blocked_spec (x : core.Want) (p : U32) :
    core.Want.blocked x now p ⦃ y => toWant y = (toWant x).blocked now.nanos p.val ⦄ := by
  unfold core.Want.blocked Spec.Want.blocked
  simp only [iter_eq, bind_tc_ok]
  refine spec_bind (any_spec' _ _ (fun g => decide (g.1.val = p.val)) _ fun ⟨a, _⟩ _ => ?_) fun ⟨gave, _⟩ hg => ?_
  · exact congrArg (fun b => ok (b, p)) (decide_eq_decide.2 (peer_eq _ _))
  refine spec_bind (vec_retain_spec _ _ _ (fun g => decide (g.1.val ≠ p.val)) fun ⟨a, _⟩ _ => ?_) fun v hv => ?_
  · exact congrArg (fun b => ok (b, p)) (by by_cases c : a.val = p.val <;> simp [peer_eq, c])
  have e1 : (toWant x).given.filter (·.1 ≠ p.val) = v.val.map fun g => (g.1.val, g.2.nanos) := by
    rw [hv, toWant, List.filter_map]; rfl
  have e2 : ((toWant x).given.any (·.1 = p.val)) = gave := by
    rw [deref_val] at hg; rw [toWant, List.any_map]; exact hg.symm
  have due : (do
      let b ← alloc.vec.Vec.is_empty Global v
      let due ← if b then ok now else core.time.Duration.ZERO
      let due1 ← core.Want.blocked_loop0 ⟨0#usize, v.len⟩ v due
      ok ({ x with due := some due1, given := v } : core.Want)) ⦃ y => toWant y = { toWant x with
        given := v.val.map fun g => (g.1.val, g.2.nanos),
        due := some (((v.val.map fun g => (g.1.val, g.2.nanos)).map (·.2)).max?.getD now.nanos) } ⦄ := by
    refine spec_bind (alloc.vec.Vec.is_empty_spec _ _) fun b hb => ?_
    refine spec_bind (Pₘ := fun d => d.nanos = if v.val = [] then now.nanos else 0) ?_ fun d hd => ?_
    · subst hb; cases v.val <;> simp [zero_spec]
    refine spec_bind (latest_loop v d) fun y hy => (spec_ok _).2 ?_
    rw [max_fold, hd] at hy
    simp only [toWant, Option.map_some, hy, List.map_map]
    cases v.val <;> simp [List.max?_cons, Function.comp_def]
  simp only [e1, e2]
  cases gave
  · simp only [Bool.false_eq_true, if_false, false_or]
    cases hp : x.parked with
    | none => simp [toWant, hp]
    | some _ =>
      simp only [core.option.Option.is_some, Option.isSome_some, if_true]
      refine spec_bind (alloc.vec.Vec.is_empty_spec _ _) fun b hb => ?_
      split
      next c =>
        rw [if_pos (by simpa [toWant, hp, hb] using c), ← hp]; exact due
      next c => rw [if_neg (by simpa [toWant, hp, hb] using c)]; simp [toWant, hp]
  · simp only [if_true, true_or]; exact due

theorem block_spec [Ext] (h : Rep LI HI C r s) (ok : Spec.Ok C s) (p : U32) (b : Bool) :
    core.Relay.block LI HI r now p b ⦃ x => Rep LI HI C x (Spec.block C s now.nanos p.val b) ⦄ := by
  unfold core.Relay.block Spec.block
  refine spec_bind (admit_spec h p) fun r1 h1 => ?_
  have hp := admit_has s p.val
  have hp' : p.val < r1.peers.val.length := by rwa [← h1.peers_len]
  have hq : (place p).val < r1.peers.val.length := by simpa using hp'
  generalize s.admit p.val = s1 at h1 hp
  have h2 := h1.onPeer hp' (v := r1.peers.set (place p) { r1.peers.val[(place p).val] with blocked := b })
    (by simp; rfl) (fun x => { x with blocked := b }) (by rw [h1.peer hp']; simp [toPeer])
  simp only [lift_eq, bind_tc_ok, idx_mut_eq _ _ hq, Std.uncurry_apply_pair]
  cases b
  · exact (spec_ok _).2 h2
  have l1 : ∀ x, (place p).val < (r1.peers.set (place p) x).val.length := fun x => by simpa using hp'
  simp only [if_true, idx_mut_eq _ _ (l1 _), bind_tc_ok, Std.uncurry_apply_pair, not_true, if_false]
  refine spec_bind (vec_retain_spec _ _ _ (fun v => decide (now.nanos < (toVote C v).pinned)) fun v _ => ?_) fun v1 e1 => ?_
  · simp [core.Relay.block.closure.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool.call_mut, time_gt, toVote]
    exact decide_eq_decide.2 Iff.rfl
  refine spec_bind (vec_retain_spec _ _ _ (fun x => decide ((toWaiting x).peer ≠ p.val)) fun x _ => ?_) fun v2 e2 => ?_
  · exact congrArg (fun b => Result.ok (b, p)) (by by_cases c : x.peer.val = p.val <;> simp [peer_eq, c, toWaiting])
  have h3 := (h2.onPeer (i := p.val) (by simpa using hp') (v := (r1.peers.set (place p)
    { r1.peers.val[(place p).val] with blocked := true }).set (place p)
    { (r1.peers.set (place p) { r1.peers.val[(place p).val] with blocked := true }).val[(place p).val]'(l1 _) with
      votes := v1 }) (by simp; rfl) (fun x => { x with votes := x.votes.filter (now.nanos < ·.pinned) })
      (by rw [h2.peer (by simpa using hp')]; simp [toPeer, e1, List.filter_map, Function.comp_def])).setWaiting
    (v := v2) (l := s1.waiting.filter (·.peer ≠ p.val)) (by rw [e2, h1.waiting, List.filter_map]; rfl)
  refine spec_bind (drained_spec h3 now) fun r2 h4 => ?_
  refine spec_bind (Pₘ := fun v => v.val.map toWant = (r2.wants.val.map toWant).map (·.blocked now.nanos p.val)) ?_
    fun v hv => (spec_ok _).2 (h4.setWants (hv.trans (by rw [← h4.wants]; rfl)))
  unfold core.Relay.block_loop
  refine index_loop _ (fun k v => v.val.length = r2.wants.val.length ∧ ∀ j (hj : j < v.val.length) (hj' : j < r2.wants.val.length),
    toWant v.val[j] = if j < k then (toWant r2.wants.val[j]).blocked now.nanos p.val else toWant r2.wants.val[j])
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' v hi e ⟨a1, a2⟩
    have hi : i.val < v.val.length := by simpa [a1] using hi
    simp only [core.Relay.block_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, idx_mut_eq _ _ hi]
    refine spec_bind (blocked_spec now _ p) fun y hy => (spec_ok _).2 ⟨_, rfl, by simpa using a1, fun j hj hj' => ?_⟩
    simp only [alloc.vec.Vec.set_val_eq, List.getElem_set]
    split
    next c => subst c; rw [hy, a2 _ hi hj']; simp
    next c => rw [a2 j _ hj']; exact if_congr (by omega) rfl rfl
  · intro it it' v e ⟨a1, a2⟩
    simp only [core.Relay.block_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, List.ext_getElem (by simp [a1]) fun j x y => ?_⟩
    simp only [List.length_map] at x y
    simp [a2 j x y, y]

end Refine.ChainRelay
