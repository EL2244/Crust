import Refine.ChainRelay.Proof.ServeAnswer
/-! Rule 6 in the code: an ask is refused, dropped or put in the queue. -/
namespace Refine.ChainRelay
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_relay Rust Refine.Maps
variable {L H : Type} {LI : layout.Layout L} {HI : ext.Hash H} {C : Spec.Conf} {r : core.Relay L H} {s : Spec.State}
  (now : core.time.Duration)

theorem map_set' {α β : Type} (g : α → β) (l : List α) (i : ℕ) (x : α) : (l.set i x).map g = (l.map g).set i (g x) :=
  List.map_set

/-- The end of asked: the ask joins the queue, and the lowest is refused if the peer has too many. -/
theorem queue_spec [Ext] (h : Rep LI HI C r s) (ok : Spec.Ok C s) (ha : s.actions.length < 2 ^ 62) (x : core.Waiting)
    (hx : (toWaiting x).peer < s.peers.length ∧ (toWaiting x).missing.length ≤ 2 ^ 17 ∧
      (toWaiting x).digest.length = C.size) (v : alloc.vec.Vec core.Waiting) (hv : v.val = r.waiting.val ++ [x])
    (n : Usize) (hn : n.val = v.val.countP fun y => decide (y.peer = x.peer)) :
    (if n > r.settings.waiting then do
        let o ← core.Relay.lowest LI HI { r with waiting := v } x.peer
        match o with
        | none => .ok (true, { r with waiting := v })
        | some lowest => do
          let y ← core.Relay.turn_away LI HI { r with waiting := v } now lowest
          .ok (true, y)
      else .ok (true, { r with waiting := v }) : Result (Bool × core.Relay L H)) ⦃ y =>
      y.1 = true ∧ Rep LI HI C y.2 (Spec.queue C s now.nanos (toWaiting x)) ⦄ := by
  have h1 := h.setWaiting (v := v) (l := s.waiting ++ [toWaiting x]) (by simp [hv, h.waiting])
  have ok1 : Spec.Ok C { s with waiting := s.waiting ++ [toWaiting x] } := { ok with
    waiting := fun y hy => by
      rcases List.mem_append.1 hy with hy | hy
      · exact ok.waiting y hy
      · rw [List.mem_singleton.1 hy]; exact hx }
  have en : n.val = (s.waiting ++ [toWaiting x]).countP (·.peer = (toWaiting x).peer) := by
    rw [hn, show s.waiting ++ [toWaiting x] = v.val.map toWaiting from h1.waiting, List.countP_map]
    congr 1; funext y; exact decide_eq_decide.2 (peer_eq _ _)
  unfold Spec.queue
  dsimp only
  rw [← en, h.queue]
  split
  next c =>
    have c : r.settings.waiting.val < n.val := c
    refine spec_bind (lowest_spec h1 x.peer) fun o ho => ?_
    replace ho : o.map (·.val) = Spec.lowest { s with waiting := s.waiting ++ [toWaiting x] } (toWaiting x).peer := ho
    rw [← ho]
    cases o with
    | none => exact (spec_ok _).2 ⟨rfl, h1⟩
    | some i =>
      have hi := List.mem_range.1 (List.mem_filter.1 ((Spec.lowest_of _ _).1 _ ho.symm)).1
      refine spec_bind (turn_away_spec now h1 ok1 (by change s.actions.length < _; omega) i hi) fun y hy => ?_
      exact (spec_ok _).2 ⟨rfl, by simpa [c] using hy⟩
  next c =>
    have c : ¬r.settings.waiting.val < n.val := c
    refine (spec_ok _).2 ⟨rfl, h1.to ?_⟩
    split <;> simp [c]

theorem asked_spec [Ext] (h : Rep LI HI C r s) (ok : Spec.Ok C s) (ha : s.actions.length < 2 ^ 62)
    (hw : s.waiting.length < 2 ^ 62) (p : U32) (hp : p.val < s.peers.length) (d salt held : Slice U8)
    (hd : d.val.length = C.size) : core.Relay.asked LI HI r now p d salt held ⦃ x =>
      x.1 = (Spec.asked C s now.nanos p.val d.val salt.val held.val).1 ∧
      Rep LI HI C x.2 (Spec.asked C s now.nanos p.val d.val salt.val held.val).2 ⦄ := by
  have mx := h.max
  have hs := h.fixed.fits.size.2
  have hP : wire.PRINT.val = 8 := by simp [wire.PRINT]
  unfold core.Relay.asked Spec.asked
  simp only [iter_eq, filter_eq, bind_tc_ok]
  refine spec_bind (position_spec _ _ (fun k => decide ((toKept k).digest = d.val)) _ fun k _ => ?_) fun ⟨o, _⟩ ho => ?_
  · simp [core.Relay.asked.closure.Insts.CoreOpsFunctionFnMutTupleSharedKeptBool.call_mut, bytes_eq, toKept]
    exact decide_eq_decide.2 Iff.rfl
  rw [deref_val] at ho
  have ef : s.kept.findIdx? (·.digest = d.val) = o.map (·.val) := by
    rw [h.kept, List.findIdx?_map, ho]; rfl
  rw [ef]
  cases o with
  | none =>
    refine spec_bind (refuse_spec h (by omega) p d (by omega)) fun y hy => (spec_ok _).2 ⟨rfl, hy⟩
  | some k =>
    have hk : k.val < r.kept.val.length := findIdx_lt ho.symm
    have ek : s.kept[k.val]? = some (toKept r.kept.val[k.val]) := by simp [h.kept, hk]
    have okk := ok.kept (toKept r.kept.val[k.val]) (List.mem_of_getElem? ek)
    obtain ⟨-, -, -, k4, -, k6, -⟩ := id okk
    have el : (toKept r.kept.val[k.val]).digests.length = r.kept.val[k.val].digests.val.length := by simp [toKept]
    simp only [Option.map_some, Option.bind_some, ek, idx_eq _ _ hk, bind_tc_ok, Std.uncurry_apply_pair, idx_mut_eq _ _ hk]
    refine spec_bind (read_bits_spec held _) fun o1 ho1 => ?_
    rw [vec_len_val, ← el] at ho1
    rw [← ho1]
    cases o1 with
    | none => exact (spec_ok _).2 ⟨rfl, h⟩
    | some bits =>
      obtain ⟨b1, b2⟩ := Spec.readBits_length ho1.symm
      have b3 := List.count_le_length (a := true) (l := bits.val)
      dsimp only
      refine spec_bind (core.num.Usize.div_ceil_spec _ _ (by simp)) fun hd' e1 => ?_
      replace e1 : hd'.val = ((toKept r.kept.val[k.val]).digests.length + 7) / 8 := by rw [e1, vec_len_val, el]; rfl
      step as ⟨prints, e2, _⟩
      refine spec_bind (ones_spec _) fun n e3 => ?_
      rw [deref_val] at e3
      step as ⟨n8, e4⟩
      rw [e1] at e2
      rw [← e2]
      split
      next c =>
        have : ¬prints.val.length = bits.val.count true * 8 := by rw [← e3, ← hP, ← e4]; simpa [UScalar.eq_equiv] using c
        exact (spec_ok _).2 ⟨by simp [Option.filter, this], by simpa [Option.filter, this] using h⟩
      next c =>
        have hpr : prints.val.length = bits.val.count true * 8 := by
          rw [← e3, ← hP, ← e4]; simpa [UScalar.eq_equiv] using c
        simp only [Option.map_some, Option.filter, hpr, decide_true, if_true]
        refine spec_bind (add_spec _ p h.fixed.words k6) fun ⟨b, v⟩ ⟨hb, hv⟩ => ?_
        dsimp only at hb hv
        have et : (toKept r.kept.val[k.val]).taken = nats r.kept.val[k.val].taken.val := rfl
        have h1 := h.setKept (v := r.kept.set k { r.kept.val[k.val] with taken := v })
          (l := s.kept.set k.val { toKept r.kept.val[k.val] with taken := nats v.val })
          (by rw [alloc.vec.Vec.set_val_eq, map_set', ← h.kept]; rfl)
        rw [hb, et]
        simp only [Std.uncurry_apply_pair]
        by_cases was : p.val ∈ nats r.kept.val[k.val].taken.val
        · have h2 := h1.to (t := s) (by
            rw [hv, Spec.add, if_pos was, ← et]
            have : s.kept.set k.val (toKept r.kept.val[k.val]) = s.kept := by
              rw [← (List.getElem?_eq_some_iff.1 ek).2, List.set_getElem_self]
            exact congrArg (fun l => { s with kept := l }) this)
          simp only [was, not_true, decide_false, Bool.false_eq_true, if_false, if_true]
          refine spec_bind (any_spec' _ _ (fun y => decide ((toWaiting y).peer = p.val ∧ (toWaiting y).digest = d.val)) _
            fun y _ => ?_) fun ⟨b1, _⟩ hb1 => ?_
          · by_cases c : y.peer.val = p.val <;>
              simp [core.Relay.asked.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedWaitingBool.call_mut, peer_eq, c,
                bytes_eq, toWaiting]
          have : (s.waiting.any fun w => w.peer = p.val ∧ w.digest = d.val) = b1 := by
            rw [h.waiting, List.any_map]; rw [deref_val] at hb1; exact hb1.symm
          rw [this]
          simp only [Std.uncurry_apply_pair]
          cases b1
          · exact spec_bind (refuse_spec h2 (by omega) p d (by omega)) fun y hy => (spec_ok _).2 ⟨rfl, hy⟩
          · exact (spec_ok _).2 ⟨rfl, h2⟩
        · have hk1 : k.val < (r.kept.set k { r.kept.val[k.val] with taken := v }).val.length := by simpa using hk
          rw [Spec.add, if_neg was] at hv
          rw [hv] at h1
          have ok1 : Spec.Ok C { s with kept := s.kept.set k.val { toKept r.kept.val[k.val] with
              taken := nats r.kept.val[k.val].taken.val ++ [p.val] } } := { ok with
            kept := fun y hy => by
              rcases List.mem_or_eq_of_mem_set hy with hy | rfl
              · exact ok.kept y hy
              · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := okk
                exact ⟨a1, a2, a3, a4, a5, List.nodup_append.2 ⟨a6, List.nodup_singleton _,
                  fun a b c e f => was (by rw [← List.mem_singleton.1 e, ← f]; exact b)⟩, a7⟩ }
          simp only [was, not_false_eq_true, decide_true, if_true, if_false, uidx_eq _ _ hk1, bind_tc_ok,
            alloc.vec.Vec.set_val_eq, List.getElem_set_self]
          refine spec_bind (missing_spec h.fixed.words h.fixed.hash h.fixed.fits _ salt _ prints
            (by simpa [el] using b1) (by simpa using hpr)) fun ms hms => ?_
          simp only [deref_val] at hms
          refine spec_bind (saturating_add_spec _ _) fun t ht => spec_bind (time_max_spec _ _) fun ready hready => ?_
          refine spec_bind (draw_spec h1) fun ⟨⟨_, toss⟩, r1⟩ ⟨hdraw, h2⟩ => ?_
          dsimp only at hdraw h2
          have lw : r1.waiting.val.length < Usize.max := by have := h2.waiting_len; change s.waiting.length = _ at this; omega
          simp only [Std.uncurry_apply_pair]
          refine spec_bind (alloc.vec.Vec.push_spec _ _ lw) fun v2 hv2 => ?_
          refine spec_bind (count_spec _ _ (fun y => decide (y.peer = p)) _ fun y _ => rfl) fun n2 hn2 => ?_
          refine spec_mono (queue_spec now h2 ok1.stepped ha ⟨p, _, d, ms, ready, toss⟩ ⟨hp, ?_, hd⟩ v2 hv2 n2
            (by simpa using hn2))
            fun y ⟨y1, y2⟩ => ⟨y1, y2.to ?_⟩
          · simp only [toWaiting, hms, missing_length, List.length_zip, List.length_map]; omega
          · rw [← congrArg Prod.snd hdraw]
            simp only [toWaiting, hms, hready, ht, after_eq, h.hold]; rfl

end Refine.ChainRelay
