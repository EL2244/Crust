import Refine.ChainRelay.Proof.AskerHear
/-! Rules 3, 8 and 9 in the code: an announcement, and any message on the certificate channel. -/
namespace Refine.ChainRelay
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_relay Rust Refine.Maps
variable {L H : Type} {LI : layout.Layout L} {HI : ext.Hash H} {C : Spec.Conf} {r : core.Relay L H} {s : Spec.State}
  (now : core.time.Duration)

theorem announced_spec [Ext] (h : Rep LI HI C r s) (ok : Spec.Ok C s) (up : Spec.Rising s)
    (hs : s.wants.length < 2 ^ 62) (p : U32)
    (hn : (s.peer p.val).announced.length < 2 ^ 62) (subject frame d : Slice U8) (hf : frame.val.length < 2 ^ 32) :
    core.Relay.announced LI HI r now p subject frame d ⦃ x =>
      x.1 = (Spec.announced C s now.nanos p.val subject.val frame.val d.val).1 ∧
      Rep LI HI C x.2 (Spec.announced C s now.nanos p.val subject.val frame.val d.val).2 ⦄ := by
  have mx := h.max
  have hN := h.fixed.fits.n.2
  unfold core.Relay.announced
  simp only [bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref, bind_tc_ok, lift_eq, iter_eq]
  refine spec_bind (read_subject_spec subject _) fun o ho => ?_
  rw [← h.payload] at ho
  cases o with
  | none => exact (spec_ok _).2 (by simpa [Spec.announced, ← ho] using h)
  | some x =>
  refine spec_bind (shape_spec h frame (by omega)) fun o1 ho1 => ?_
  cases o1 with
  | none => exact (spec_ok _).2 (by simpa [Spec.announced, ← ho, ← ho1] using h)
  | some sh =>
  have e : ((Spec.readSubject subject.val C.payload).bind fun x => (C.layout.shape frame.val).map (x, ·)) =
      some (toSubject x, toShape sh) := by rw [← ho, ← ho1]; rfl
  dsimp only
  split
  next c =>
    have : (toSubject x).epoch ≠ C.epoch := by rw [h.epoch]; simpa [toSubject, u64_eq] using c
    exact (spec_ok _).2 (by simpa [Spec.announced, e, this] using h)
  next c1 =>
  split
  next c =>
    have : C.n ≤ p.val := by rw [h.n]; simpa using c
    exact (spec_ok _).2 (by simpa [Spec.announced, e, this] using h)
  next c2 =>
  have c1 : ¬(toSubject x).epoch ≠ C.epoch := by rw [h.epoch]; simpa [toSubject, u64_eq] using c1
  have c2 : p.val < C.n := by rw [h.n]; simpa using c2
  have es : Spec.announced C s now.nanos p.val subject.val frame.val d.val =
      if (Spec.noted C s now.nanos p.val (toSlot x.slot)).holds (toSlot x.slot) then
        (true, Spec.noted C s now.nanos p.val (toSlot x.slot)) else (true, Spec.trim C (Spec.listed
          (Spec.noted C s now.nanos p.val (toSlot x.slot)) 
          ⟨p.val, subject.val, frame.val, d.val, toShape sh, true, none, false, none⟩
          (toSlot x.slot) (Spec.after now.nanos C.grace)) p.val) := by
    simp only [Spec.announced, e, c1, Nat.not_le.2 c2, or_self, if_false]; rfl
  rw [es]
  have hp : p.val < s.peers.length := lt_of_lt_of_le c2 ok.peers.1
  have hp' : p.val < r.peers.val.length := by rwa [← h.peers_len]
  have hq : (place p).val < r.peers.val.length := by simpa using hp'
  simp only [idx_eq _ _ hq, idx_mut_eq _ _ hq, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (vec_retain_spec _ _ _ (fun y => decide ((toWaiting y).peer ≠ p.val ∨
    ¬(toSlot x.slot).covers (toWaiting y).slot)) fun y _ => ?_) fun v hv => ?_
  · by_cases c : y.peer.val = p.val <;>
      simp [core.Relay.announced.closure.Insts.CoreOpsFunctionFnMutTupleSharedWaitingBool.call_mut, peer_eq, c, covers_eq,
        toWaiting]
  have h1 := (h.onPeer hp' (v := r.peers.set (place p) { r.peers.val[(place p).val] with
      since := core.num.Usize.saturating_add r.peers.val[(place p).val].since 1#usize }) (by simp; rfl)
    (fun y => { y with since := Spec.plus y.since 1 }) (by rw [h.peer hp']; simp [toPeer, sat_usize h.fixed.words])).setWaiting
    (v := v) (l := s.waiting.filter fun w => w.peer ≠ p.val ∨ ¬(toSlot x.slot).covers w.slot)
    (by rw [hv, h.waiting, List.filter_map]; rfl)
  refine spec_bind (drained_spec h1 now) fun r1 h2 => ?_
  refine spec_bind (position_spec _ _ (fun k => decide ((toKept k).slot = toSlot x.slot)) _ fun k _ => ?_)
    fun ⟨o2, _⟩ ho2 => ?_
  · simp [core.Relay.announced.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedKeptBool.call_mut, slot_eq, toKept]
    exact decide_eq_decide.2 Iff.rfl
  rw [deref_val] at ho2
  refine spec_bind (Pₘ := fun v2 => Rep LI HI C { r1 with kept := v2 } (Spec.noted C s now.nanos p.val (toSlot x.slot)))
    ?_ fun v2 h3 => ?_
  · have ek : s.kept = r1.kept.val.map toKept := by
      rw [← h2.kept]; obtain ⟨_, e⟩ := drained_eq C _ now.nanos; rw [e]; rfl
    unfold Spec.noted
    dsimp only [Spec.State.onPeer] at h2 ⊢
    generalize Spec.drained _ _ _ = s2 at h2 ⊢
    rw [h2.kept, List.findIdx?_map]
    erw [← ho2]
    cases o2 with
    | none => exact (spec_ok _).2 h2
    | some k =>
      have hk : k.val < r1.kept.val.length := findIdx_lt ho2.symm
      have okk := ok.kept (toKept r1.kept.val[k.val]) (by rw [ek]; exact List.mem_map_of_mem (List.getElem_mem hk))
      simp only [idx_mut_eq _ _ hk, bind_tc_ok, Std.uncurry_apply_pair, Option.map_some]
      refine spec_bind (add_spec _ p h.fixed.words okk.2.2.2.2.2.2.1) fun ⟨_, u⟩ ⟨_, hu⟩ => (spec_ok _).2 (h2.setKept ?_)
      rw [alloc.vec.Vec.set_val_eq]
      exact map_set _ _ hk _ _ (by dsimp only at hu; simp only [toKept, hu])
  have ok3 : Spec.Ok C (Spec.noted C s now.nanos p.val (toSlot x.slot)) := ok.noted c2 _
  have f3 : (Spec.noted C s now.nanos p.val (toSlot x.slot)).wants = s.wants ∧
      (Spec.noted C s now.nanos p.val (toSlot x.slot)).peers = s.peers.modify p.val
        fun y => { y with since := Spec.plus y.since 1 } := by
    unfold Spec.noted
    dsimp only
    obtain ⟨_, e⟩ := drained_eq C _ now.nanos
    rw [e]; split <;> exact ⟨rfl, rfl⟩
  generalize Spec.noted C s now.nanos p.val (toSlot x.slot) = s3 at h3 ok3 f3
  have up3 : Spec.Rising s3 := up.of (by rw [f3.1])
  refine spec_bind (holds_spec h3 _) fun b hb => ?_
  rw [← hb]
  cases b
  swap
  · exact (spec_ok _).2 ⟨rfl, h3⟩
  simp only [Bool.false_eq_true, if_false]
  refine spec_bind (want_spec h3 up3 (by rwa [f3.1]) _) fun ⟨w, r2⟩ ⟨ew, h4, hw⟩ => ?_
  dsimp only at ew h4 hw
  have f4 : (Spec.join s3 (toSlot x.slot)).2.peers = s3.peers := by unfold Spec.join; split <;> rfl
  have hp2 : p.val < r2.peers.val.length := by rw [← h4.peers_len, f4, f3.2]; simpa using hp
  have hq2 : (place p).val < r2.peers.val.length := by simpa using hp2
  have lo := ((ok3.join (toSlot x.slot)).want w.val).offers_le.1
  rw [h4.want hw] at lo
  simp only [idx_mut_eq _ _ hw, idx_mut_eq _ _ hq2, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (saturating_add_spec _ _) fun t ht => ?_
  rw [after_eq, ← h4.grace] at ht
  refine spec_bind (hear_spec _ _ t (by simp [toWant] at lo; omega)) fun y hy => ?_
  have ea : r2.peers.val[(place p).val].announced.val.length = (s.peer p.val).announced.length := by
    have := congrArg (·.announced.length) (h4.peer hp2)
    simp only [toPeer, List.length_map, Spec.State.peer, f4, f3.2] at this
    simp only [place_val, ← this, Spec.State.peer]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
  refine spec_bind (add_slot_spec _ x.slot (by omega)) fun a ha => ?_
  have h5 := (h4.onWant hw (v := r2.wants.set w y) (alloc.vec.Vec.set_val_eq _ _ _) (·.hear
      ⟨p.val, subject.val, frame.val, d.val, toShape sh, true, none, false, none⟩ (Spec.after now.nanos C.grace))
    (by rw [hy, h4.want hw, ht]; rfl))
  have h6 := h5.onPeer (i := p.val) hp2 (v := r2.peers.set (place p) { r2.peers.val[(place p).val] with announced := a })
    (by simp; rfl) (fun y => { y with announced := Spec.addSlot y.announced (toSlot x.slot) })
    (by rw [h5.peer hp2]; simp only [place_val] at ha; simp [toPeer, ha])
  refine spec_bind (trim_spec h6 ((up3.join _).onWant w.val fun _ => Spec.hear_slot ..) p
    (by rw [h6.peers_len]; simpa using hp2) (.heard (ok3.join _) _ _ _ _ _)) fun z hz => (spec_ok _).2 ⟨rfl, ?_⟩
  rwa [Spec.listed, ← ew]

theorem announced_actions (t p : ℕ) (subject frame d : Spec.Bytes) :
    (Spec.announced C s t p subject frame d).2.actions = s.actions := by
  have noted : ∀ x, (Spec.noted C s t p x).actions = s.actions := fun x => by
    unfold Spec.noted Spec.drained
    dsimp only
    split <;> split <;> rfl
  rcases Spec.announced_cases C s t p subject frame d with e | ⟨x, shape, -, -, e | e⟩ <;> rw [e]
  · exact noted x
  refine Spec.foldl_keeps (P := fun u : Spec.State => u.actions = s.actions) (fun u y _ hu => ?_) _ ?_
  · unfold Spec.withdraw
    dsimp only
    split
    · exact hu
    split
    · exact Spec.foldl_keeps (P := fun u : Spec.State => u.actions = s.actions) (fun _ _ _ h => by exact h) _ (by exact hu)
    · exact hu
  · rw [← noted x]
    unfold Spec.listed Spec.join
    split <;> rfl

theorem ours_spec (h : Rep LI HI C r s) (m : Slice U8) : core.Relay.ours LI HI r m ⦃ b => b = Spec.ours C m.val ⦄ := by
  unfold core.Relay.ours Spec.ours
  refine spec_bind (read_subject_spec m r.payload) fun o ho => ?_
  rw [h.fixed.payload, ← ho, h.fixed.epoch]
  rcases o with _ | x
  · simp
  · simp [toSubject, UScalar.eq_equiv]

theorem heed_spec (h : Rep LI HI C r s) (ha : s.actions.length < 2 ^ 63) (p : U32) (hp : p.val < s.peers.length) :
    core.Relay.heed LI HI r now p ⦃ x => Rep LI HI C x (Spec.heed C s now.nanos p.val) ⦄ := by
  have mx := h.max
  have hp' : p.val < r.peers.val.length := by rwa [← h.peers_len]
  have hq : (place p).val < r.peers.val.length := by simpa using hp'
  have la := h.actions_len
  unfold core.Relay.heed Spec.heed
  refine spec_bind (saturating_add_spec _ _) fun later hl => ?_
  rw [after_eq, ← h.timeout] at hl
  refine spec_bind (Pₘ := fun o : Option core.time.Duration => o.map (·.nanos) =
    if s.turn = none ∧ s.wants ≠ [] then some (Spec.after now.nanos C.timeout) else s.turn) ?_ fun o ho => ?_
  · rw [show s.turn = r.turn.map (·.nanos) by rw [← h.state]; rfl, h.wants]
    cases r.turn <;> by_cases c : r.wants.val = [] <;> simp [core.option.Option.is_none, alloc.vec.Vec.is_empty, c, hl]
  have h1 : Rep LI HI C { r with turn := o } { s with turn := o.map (·.nanos) } := ⟨h.fixed, by rw [← h.state]; rfl⟩
  have eh : (s.peer p.val).heard = r.peers.val[(place p).val].heard.nanos := by rw [h.peer hp']; simp [toPeer]
  simp only [lift_eq, bind_tc_ok, idx_eq _ _ hq, idx_mut_eq _ _ hq, time_le, alloc.vec.Vec.is_empty, ← ho, eh,
    Std.uncurry_apply_pair, bytes.bytes.Bytes.Insts.CoreCloneClone.clone]
  split
  swap
  · rename_i c
    rw [show (s.kept.getLast?.filter fun _ => decide (r.peers.val[(place p).val].heard.nanos ≤ now.nanos)) = none by
      cases s.kept.getLast? <;> simp_all [Option.filter]]
    exact (spec_ok _).2 h1
  rename_i c
  split
  · rename_i d
    have : s.kept = [] := by rw [h.kept]; simpa using d
    rw [show (s.kept.getLast?.filter fun _ => decide (r.peers.val[(place p).val].heard.nanos ≤ now.nanos)) = none by
      rw [this]; rfl]
    exact (spec_ok _).2 h1
  rename_i d
  have d : r.kept.val ≠ [] := by simpa using d
  have lk := List.length_pos_iff.2 d
  step as ⟨i, hi⟩
  step as ⟨k, hk⟩
  step as ⟨v, hv⟩
  have e : (s.kept.getLast?.filter fun _ => decide (r.peers.val[(place p).val].heard.nanos ≤ now.nanos)) = some (toKept k) := by
    rw [h.kept, List.getLast?_map, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), hk]
    simp only [Option.map_some, Option.filter, c, if_true]
    congr 3
    simpa using hi.symm
  rw [e]
  exact (h1.onPeer hp' (y := { r.peers.val[(place p).val] with heard := later }) (by simp) _
    (by rw [h1.peer hp']; simp [toPeer, hl])).emit (a := .Deliver p k.message) hv

/-- What a message of the relay does, and whether it is well formed. -/
def handled (C : Spec.Conf) (s : Spec.State) (t p : ℕ) : Option Spec.Message → Bool × Spec.State
  | some (.announce subject frame digest) =>
    let r := Spec.announced C s t p subject frame digest
    (r.1, if r.1 ∧ p < C.n ∧ Spec.ours C subject then Spec.heed C r.2 t p else r.2)
  | some (.ask digest salt held) => Spec.asked C s t p digest salt held
  | some (.fill digest parts) => Spec.filled C s t p digest parts
  | some (.refuse digest) => (true, Spec.failed s t p digest)
  | none => (false, s)
theorem receive_eq (t p : ℕ) (m : Spec.Bytes) : Spec.receive C s t p m =
    if ¬Spec.isRelay m then Spec.deliver C s t p m else
    if ((s.admit p).peer p).blocked ∨ C.me = some p then s.admit p else
    if (handled C (s.admit p) t p (Spec.Message.decode m C.size C.payload)).1
    then (handled C (s.admit p) t p (Spec.Message.decode m C.size C.payload)).2
    else (handled C (s.admit p) t p (Spec.Message.decode m C.size C.payload)).2.count
      fun c => { c with malformed := Spec.plus c.malformed 1 } := rfl

theorem receive_spec [Ext] (h : Rep LI HI C r s) (ok : Spec.Ok C s) (up : Spec.Rising s)
    (ha : s.actions.length < 2 ^ 62)
    (hw : s.waiting.length < 2 ^ 62) (hs : s.wants.length < 2 ^ 62) (p : U32)
    (hn : (s.peer p.val).announced.length < 2 ^ 62) (m : Slice U8) (hm : m.val.length < 2 ^ 32) :
    core.Relay.receive LI HI r now p m ⦃ x => Rep LI HI C x (Spec.receive C s now.nanos p.val m.val) ⦄ := by
  rw [receive_eq]
  unfold core.Relay.receive
  simp only [bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref, bind_tc_ok, lift_eq]
  refine spec_bind (is_relay_spec m) fun b hb => ?_
  rw [← hb]
  cases b
  · exact deliver_spec now h ok up (by omega) p m
  simp only [if_true, not_true, if_false]
  refine spec_bind (admit_spec h p) fun r1 h1 => ?_
  have ok1 : Spec.Ok C (s.admit p.val) := ok.admit p.hBounds
  have hp := admit_has s p.val
  have hp' : p.val < r1.peers.val.length := by rwa [← h1.peers_len]
  have hq : (place p).val < r1.peers.val.length := by simpa using hp'
  have ha1 : (s.admit p.val).actions.length < 2 ^ 62 := ha
  have hw1 : (s.admit p.val).waiting.length < 2 ^ 62 := hw
  have hs1 : (s.admit p.val).wants.length < 2 ^ 62 := hs
  have hn1 : ((s.admit p.val).peer p.val).announced.length < 2 ^ 62 := by
    by_cases c : p.val < s.peers.length
    · simpa [Spec.State.peer, Spec.State.admit, List.getD_eq_getElem?_getD, List.getElem?_append_left c] using hn
    · simp [Spec.State.peer, Spec.State.admit, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.not_lt.1 c),
        List.getElem?_replicate]
      split <;> simp
  have up1 : Spec.Rising (s.admit p.val) := up
  generalize s.admit p.val = s1 at h1 ok1 hp ha1 hw1 hs1 hn1 up1
  have eb : (s1.peer p.val).blocked = r1.peers.val[(place p).val].blocked := by rw [h1.peer hp']; simp [toPeer]
  rw [idx_eq _ _ hq, bind_tc_ok, eb]
  split
  next c => rw [if_pos (.inl c)]; exact (spec_ok _).2 h1
  next c =>
  refine spec_bind (option_same_spec _ _ _) fun b1 hb1 => ?_
  have em : C.me = some p.val ↔ b1 = true := by
    rw [hb1, h1.fixed.me]; cases r1.me <;> simp [peer_eq, eq_comm]
  simp only [c, em, Bool.false_eq_true, false_or]
  split
  next => exact (spec_ok _).2 h1
  refine spec_bind h1.fixed.hash.size fun size es => spec_bind (decode_spec m size _) fun o ho => ?_
  rw [es, ← h1.payload] at ho
  refine spec_bind (Pₘ := fun x => x.2 = (handled C s1 now.nanos p.val (Spec.Message.decode m.val C.size C.payload)).1 ∧
    Rep LI HI C x.1 (handled C s1 now.nanos p.val (Spec.Message.decode m.val C.size C.payload)).2) ?_
    fun ⟨r2, fine⟩ ⟨e1, h2⟩ => ?_
  · rw [← ho]
    match o, ho with
    | none, _ => exact (spec_ok _).2 ⟨rfl, h1⟩
    | some (.Announce a b c), ho =>
      have fields := Spec.decode_fields ho.symm
      have := fields.2.1
      have ok2 := ok1.announced (now := now.nanos) h1.fixed.fits p.val (subject := a.val) (frame := b.val) (by omega) (by omega)
        fields.1
      simp only [bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref, bind_tc_ok]
      refine spec_bind (ours_spec h1 a) fun mine em => ?_
      refine spec_bind (announced_spec now h1 ok1 up1 hs1 p hn1 a b c (by omega)) fun ⟨fits, r2⟩ ⟨e1, h2⟩ => ?_
      dsimp only at e1 h2
      simp only [Std.uncurry_apply_pair, Option.map_some, toMessage, handled, ← e1, ← em]
      have en : place p < r2.n ↔ p.val < C.n := by rw [h2.n, ← place_val p]; rfl
      cases fits
      · simpa using h2
      by_cases c : p.val < C.n
      · cases mine
        · simp only [if_true, en.2 c, c, Bool.false_eq_true, and_false, if_false, bind_tc_ok]
          exact (spec_ok _).2 ⟨rfl, h2⟩
        simp only [if_true, en.2 c, c, and_self]
        exact spec_bind (heed_spec now h2 (by rw [announced_actions]; omega) p (c.trans_le ok2.peers.1))
          fun r3 h3 => (spec_ok _).2 ⟨rfl, h3⟩
      · simp only [if_true, en.not.2 c, c, false_and, and_false, if_false, bind_tc_ok]
        exact (spec_ok _).2 ⟨rfl, h2⟩
    | some (.Ask a b c), ho =>
      exact spec_bind (asked_spec now h1 ok1 ha1 hw1 p hp a b c (Spec.decode_fields ho.symm)) fun ⟨_, _⟩ x => (spec_ok _).2 x
    | some (.Fill a b), _ => exact spec_bind (filled_spec now h1 ok1 up1 ha1 p a b) fun ⟨_, _⟩ x => (spec_ok _).2 x
    | some (.Refuse a), _ => exact spec_bind (failed_spec now h1 ok1 up1 p a) fun ⟨_, _⟩ x => (spec_ok _).2 x
  · generalize handled _ _ _ _ _ = res at e1 h2 ⊢
    obtain ⟨f, s2⟩ := res
    dsimp only at e1 h2
    subst e1
    cases fine
    · refine spec_bind (bump_spec _) fun n hn => (spec_ok _).2
        (h2.count (fun c => { c with malformed := Spec.plus c.malformed 1 }) ?_)
      rw [h2.counts]; simp [toCounts, hn]
    · exact (spec_ok _).2 h2

end Refine.ChainRelay
