import Refine.ChainRelay.Proof.HolderHeld
/-! Rule 1 in the code: the store of certificates and the announcement. -/
namespace Refine.ChainRelay
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_relay Rust Refine.Maps
variable {L H : Type} {LI : layout.Layout L} {HI : ext.Hash H} {C : Spec.Conf} {r : core.Relay L H} {s : Spec.State}
  (now : core.time.Duration)

theorem Rep.keep (h : Rep LI HI C r s) : C.keep = r.settings.keep.nanos ∧ C.keepLeast = r.settings.keep_least.val ∧
    C.keepMost = r.settings.keep_most.val ∧ C.votes = r.settings.votes.val :=
  ⟨congrArg (·.keep) h.fixed.settings, congrArg (·.keepLeast) h.fixed.settings,
    congrArg (·.keepMost) h.fixed.settings, congrArg (·.votes) h.fixed.settings⟩
theorem Rep.withKept (h : Rep LI HI C r s) (v : alloc.vec.Vec core.Kept) {l : List Spec.Kept} (e : v.val.map toKept = l) :
    Rep LI HI C { r with kept := v } { s with kept := l } := ⟨h.fixed, by rw [← h.state, ← e]; rfl⟩

theorem stale_spec (h : Rep LI HI C r s) : core.Relay.stale LI HI r now ⦃ b =>
    if b then s.kept ≠ [] ∧ Spec.unexpired C now.nanos s.kept = Spec.unexpired C now.nanos s.kept.tail
    else Spec.unexpired C now.nanos s.kept = s.kept ⦄ := by
  obtain ⟨h1, h2, h3, -⟩ := h.keep
  have hl : s.kept.length = r.kept.val.length := by simp [h.kept]
  unfold core.Relay.stale
  rcases e : s.kept with _ | ⟨k, rest⟩
  · have : r.kept.len.val = 0 := by simpa [e] using hl.symm
    rw [if_neg (by scalar_tac), if_neg (by scalar_tac)]
    simp [Spec.unexpired]
  have hl' : r.kept.len.val = rest.length + 1 := by simpa [e] using hl.symm
  simp only [Spec.unexpired, List.tail_cons]
  split
  · rw [if_pos (.inl (by scalar_tac))]; simp
  have c : ¬C.keepMost < rest.length + 1 := by scalar_tac
  split
  · have c' : C.keepLeast < rest.length + 1 := by scalar_tac
    step as ⟨x, hx⟩
    step as ⟨d, hd⟩
    step as ⟨b, hb⟩
    have : k = toKept x := by
      have := congrArg (·[0]?) (h.kept.symm.trans e)
      simp only [List.getElem?_map, List.getElem?_cons_zero] at this
      rw [List.getElem?_eq_getElem (by scalar_tac)] at this
      rw [hx]; exact (Option.some.inj this).symm
    have e' : Spec.after k.last C.keep = d.nanos := by rw [hd, this, h1]; rfl
    simp only [hb, key_time, c, c', e', false_or, true_and]
    by_cases t : d.nanos < now.nanos <;> simp [t]
  · have c' : ¬C.keepLeast < rest.length + 1 := by scalar_tac
    simp [c, c']

theorem expire_spec (h : Rep LI HI C r s) :
    core.Relay.expire LI HI r now ⦃ x => Rep LI HI C x (Spec.expire C s now.nanos) ⦄ := by
  unfold core.Relay.expire core.Relay.expire_loop
  refine loop.spec_decr_nat (fun x => x.kept.val.length) (fun x => ∃ l, Rep LI HI C x { s with kept := l } ∧
    Spec.unexpired C now.nanos l = Spec.unexpired C now.nanos s.kept) _ _ _ ?_ ⟨s.kept, h, rfl⟩
  rintro x ⟨l, hx, e⟩
  unfold core.Relay.expire_loop.body
  step with stale_spec now hx as ⟨b, hb⟩
  cases b
  · simp only [Bool.false_eq_true, if_false, spec_ok] at hb ⊢
    rw [Spec.expire, ← e, hb]; exact hx
  simp only [if_true] at hb ⊢
  have hl : l = x.kept.val.map toKept := hx.kept
  have : 0 < x.kept.val.length := by
    have := List.length_pos_iff.2 hb.1
    simpa [hl] using this
  step as ⟨_, v, _, hv⟩
  exact ⟨⟨l.tail, hx.withKept v (by simp [hv, hl]), hb.2.symm.trans e⟩, by simp [hv]; omega⟩

theorem length_spec (k : core.Kept) : core.Kept.length k ⦃ x => x.val = (toKept k).length ⦄ := by
  unfold core.Kept.length
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step with core.cmp.Ord.max.trait_default_Usize.spec as ⟨c, hc⟩
  rw [usize_cast_u64, hc, core.cmp.impls.OrdUsize.max, Spec.Kept.length]
  simp only [toKept]
  split <;> scalar_tac

theorem announce_spec (h : Rep LI HI C r s) (ha : s.actions.length < 2 ^ 62) (hk : s.kept.length < 2 ^ 62)
    (k : core.Kept) : core.Relay.announce LI HI r now k ⦃ x => Rep LI HI C x (Spec.announce C s now.nanos (toKept k)) ⦄ := by
  have := usize_max h.fixed.words
  have la : r.actions.val.length < 2 ^ 62 := by simpa [h.actions] using ha
  have lk : r.kept.val.length < 2 ^ 62 := by simpa [h.kept] using hk
  unfold core.Relay.announce Spec.announce
  step with share_spec h as ⟨o, ho⟩
  simp only [lift, bind_tc_ok, bclone]
  step with length_spec as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step as ⟨v, hv⟩
  step as ⟨i3, h3⟩
  step as ⟨v1, hv1⟩
  refine expire_spec now ⟨h.fixed, ?_⟩
  have e : (core.option.Option.unwrap_or o 0#u64).val = C.share.getD 0 := by rw [← ho]; cases o <;> rfl
  have e' : i1.val = min (C.share.getD 0 * (toKept k).length) Spec.top := by
    rw [h1, e, hi, top_eq, show U64.max = 18446744073709551615 by simp [U64.max, U64.numBits]]; rfl
  rw [← h.state]
  simp [toState, hv, hv1, sat_u64, e', h3, toAction, toCounts, toKept, nats]

theorem recall_spec (h : Rep LI HI C r s) (x : wire.Subject) (m : Slice U8) (hm : m.val.length < 2 ^ 32)
    (hx : x.len.val ≤ m.val.length) (heard : alloc.vec.Vec U32) : core.Relay.recall LI HI r now x m heard ⦃ y =>
      match Spec.recall C s now.nanos (toSubject x) m.val (nats heard.val) with
      | some (k, rest) => y.1.map toKept = some k ∧ Rep LI HI C y.2 { s with kept := rest } ∧ rest.length ≤ s.kept.length
      | none => y.1 = none ∧ Rep LI HI C y.2 s ⦄ := by
  have fresh : (do
      let o1 ← core.Relay.cut LI HI r now x m heard
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf with
      | .Continue val => do
        let v ← alloc.vec.Vec.retain Global
          (core.Relay.recall.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedKeptBool LI HI) r.kept (val.slot, val.digest)
        ok (some val, { r with kept := v })
      | .Break residual => do
        let o2 ← core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual core.Kept residual
        ok (o2, r) : Result (Option core.Kept × core.Relay L H)) ⦃ y =>
      match (Spec.cut C now.nanos (toSubject x) m.val (nats heard.val)).map fun new =>
        (new, s.kept.filter fun o => o.slot ≠ new.slot ∧ o.digest ≠ new.digest) with
      | some (k, rest) => y.1.map toKept = some k ∧ Rep LI HI C y.2 { s with kept := rest } ∧ rest.length ≤ s.kept.length
      | none => y.1 = none ∧ Rep LI HI C y.2 s ⦄ := by
    step with cut_spec now h x m hm hx as ⟨o, ho⟩
    rw [← ho]
    rcases o with _ | k
    · simpa using h
    simp only [branch_some, bind_tc_ok, Option.map_some]
    refine spec_bind (vec_retain_spec (F := core.Relay.recall.closure_1 L H) _ _ _ (fun o : core.Kept =>
      decide ((toKept o).slot ≠ (toKept k).slot ∧ (toKept o).digest ≠ (toKept k).digest)) ?_) fun v hv => (spec_ok _).2 ?_
    · intro o _
      simp only [core.Relay.recall.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedKeptBool.call_mut, uncurry_apply_pair,
        ne_of_eq wire.Slot.Insts.CoreCmpPartialEqSlot (slot_eq o.slot k.slot), ne_of_eq bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes (beq_eq o.digest k.digest),
        bind_tc_ok, toKept]
      by_cases c : toSlot o.slot = toSlot k.slot <;> simp [c]
    exact ⟨rfl, h.withKept v (by rw [hv, h.kept, List.filter_map]; rfl), List.length_filter_le ..⟩
  unfold core.Relay.recall Spec.recall
  simp only [iter_eq, bind_tc_ok, beq_eq]
  step with position_spec _ _ (fun o : core.Kept => decide ((toKept o).slot = (toSubject x).slot)) as ⟨o, _, ho⟩
  · intro o _
    simp only [core.Relay.recall.closure.Insts.CoreOpsFunctionFnMutTupleSharedKeptBool.call_mut, slot_eq, bind_tc_ok]
    rfl
  have e : s.kept.findIdx? (·.slot = (toSubject x).slot) = o.map (·.val) := by
    rw [ho, h.kept, List.findIdx?_map, deref_val]; rfl
  rw [e]
  rcases o with _ | k
  · exact fresh
  have hk : k.val < r.kept.val.length := by simpa [h.kept] using idx_lt e
  have e' : s.kept[k.val]? = some (toKept r.kept.val[k.val]) := by simp [h.kept, hk]
  simp only [Option.map_some, Option.bind_some, e']
  step as ⟨y, hy⟩
  rw [← hy]
  split
  · rename_i c
    step as ⟨z, v, hz, hv⟩
    have c' : (toKept y).message = m.val := of_decide_eq_true c
    simp only [Option.filter_some, c', decide_true, if_true, Option.map_some]
    exact ⟨by rw [hz, ← hy]; simp [toKept, ← c'], h.withKept v (by rw [hv, h.kept, List.eraseIdx_map]),
      List.length_eraseIdx_le ..⟩
  · rename_i c
    have c' : ¬(toKept y).message = m.val := fun d => c (decide_eq_true d)
    simp only [Option.filter_some, c', decide_false, Bool.false_eq_true, if_false, Option.map_none]
    exact fresh

theorem markHeld_kept (x : Spec.Slot) : (Spec.markHeld s x).kept = s.kept ∧ (Spec.markHeld s x).actions = s.actions := by
  simp only [Spec.markHeld]; split_ifs <;> exact ⟨rfl, rfl⟩
theorem thank_same (x : Spec.Slot) (m : Spec.Bytes) : (Spec.thank C s x m).kept = s.kept ∧
    (Spec.thank C s x m).actions = s.actions ∧ (Spec.thank C s x m).held = s.held ∧ (Spec.thank C s x m).wants = s.wants := by
  unfold Spec.thank; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
theorem reach_same (t v : ℕ) : (Spec.reach C s t v).kept = s.kept ∧ (Spec.reach C s t v).actions = s.actions ∧
    (Spec.reach C s t v).peers = s.peers := by
  unfold Spec.reach; split_ifs <;> exact ⟨rfl, rfl, rfl⟩

theorem broadcast_spec (h : Rep LI HI C r s) (ok' : Spec.Ok C s) (up : Spec.Rising s)
    (ha : s.actions.length < 2 ^ 62)
    (hk : s.kept.length < 2 ^ 62) (hh : s.held.length < 2 ^ 62) (m : Slice U8) (hm : m.val.length < 2 ^ 32) :
    core.Relay.broadcast LI HI r now m ⦃ x => x.1 = (Spec.broadcast C s now.nanos m.val).1 ∧
      Rep LI HI C x.2 (Spec.broadcast C s now.nanos m.val).2 ⦄ := by
  unfold core.Relay.broadcast Spec.broadcast
  simp only [bderef, bind_tc_ok, kind_ne]
  step with read_subject_spec as ⟨o, ho⟩
  rw [h.fixed.payload, ← ho]
  rcases o with _ | x
  · simpa using h
  have hx : x.len.val ≤ m.val.length := Spec.readSubject_le ho.symm
  simp only [Option.map_some, Option.filter_some, h.fixed.epoch]
  split
  · rename_i c
    have c : ¬(toSubject x).epoch = r.epoch.val := by simpa [toSubject, UScalar.eq_equiv] using c
    simpa [c] using h
  rename_i c
  have c : (toSubject x).epoch = r.epoch.val := by simpa [toSubject, UScalar.eq_equiv] using c
  simp only [c, decide_true, if_true, show (toSubject x).slot = toSlot x.slot from rfl]
  step with passed_spec h as ⟨b, hb⟩
  rw [← hb]
  cases b
  swap
  · simpa using h
  simp only [Bool.false_eq_true, if_false]
  obtain ⟨t1, t2, t3, t4⟩ := thank_same (C := C) (s := s) (toSlot x.slot) m.val
  step with thank_spec h ok' up as ⟨r1, h1⟩
  step with mark_held_spec h1 (up.of (by rw [t4])) (by rwa [t3]) as ⟨heard, r2, hheard, h2⟩
  obtain ⟨m1, m2⟩ := markHeld_kept (s := Spec.thank C s (toSlot x.slot) m.val) (toSlot x.slot)
  rw [show Spec.announcers (Spec.thank C s (toSlot x.slot) m.val) _ = Spec.announcers s (toSlot x.slot) by
    simp only [Spec.announcers, t4]] at hheard
  generalize Spec.markHeld (Spec.thank C s (toSlot x.slot) m.val) (toSlot x.slot) = s1 at h2 m1 m2 ⊢
  obtain ⟨r1', r2', -⟩ := reach_same (C := C) (s := s1) now.nanos (toSlot x.slot).view
  refine spec_bind (Pₘ := fun y => Rep LI HI C y (if (toSlot x.slot).kind = .notarize then s1
    else Spec.reach C s1 now.nanos (toSlot x.slot).view)) ?_ fun r3 h3 => ?_
  · by_cases k : toKind x.slot.kind = .notarize
    · simpa [k, toSlot, show toKind .Notarize = .notarize from rfl] using h2
    · simpa [k, toSlot, show toKind .Notarize = .notarize from rfl] using reach_spec now h2 x.slot.view
  have k3 : (if (toSlot x.slot).kind = .notarize then s1 else Spec.reach C s1 now.nanos (toSlot x.slot).view).kept = s.kept ∧
      (if (toSlot x.slot).kind = .notarize then s1 else Spec.reach C s1 now.nanos (toSlot x.slot).view).actions = s.actions := by
    split <;> simp [*]
  generalize (if (toSlot x.slot).kind = .notarize then s1 else Spec.reach C s1 now.nanos (toSlot x.slot).view) = s2 at h3 k3 ⊢
  rw [h3.fixed.me]
  rcases r3.me with _ | me
  · simpa using h3
  simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false, Option.map_some, reduceCtorEq]
  step with recall_spec now h3 x m hm hx as ⟨o, r4, h4⟩
  rw [hheard] at h4
  rcases e : Spec.recall C s2 now.nanos (toSubject x) m.val (Spec.announcers s (toSlot x.slot)) with _ | ⟨k, rest⟩
  · simp only [e] at h4 ⊢
    obtain ⟨rfl, h4⟩ := h4
    dsimp only
    step as ⟨i, hi⟩
    exact ⟨h4.fixed, by rw [← h4.state]; simp [toState, Spec.State.count, toCounts, hi]⟩
  · simp only [e] at h4 ⊢
    obtain ⟨e4, h4, l4⟩ := h4
    rcases o with _ | k'
    · cases e4
    cases e4
    dsimp only
    step with announce_spec now h4 (by rw [← k3.2] at ha; exact ha) (by rw [← k3.1] at hk; exact lt_of_le_of_lt l4 hk)
      as ⟨r5, h5⟩
    exact h5

end Refine.ChainRelay
