import Refine.ChainRelay.Proof.HolderCut
/-! What the relay notes when its engine holds a slot or reaches a view. -/
namespace Refine.ChainRelay
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_relay Rust Refine.Maps
variable {L H : Type} {LI : layout.Layout L} {HI : ext.Hash H} {C : Spec.Conf} {r : core.Relay L H} {s : Spec.State}
  (now : core.time.Duration)

theorem find_of_idx {α : Type} (p : α → Bool) (l : List α) : l.find? p = (l.findIdx? p).bind (l[·]?) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.find?_cons, List.findIdx?_cons]
    cases p x
    · simp only [ih]; cases l.findIdx? p <;> simp
    · simp
theorem idx_lt {α : Type} {p : α → Bool} {l : List α} {k : ℕ} (h : l.findIdx? p = some k) : k < l.length :=
  (List.findIdx?_eq_some_iff_getElem.1 h).1
/-- The first k items have been changed by f. -/
def Upto {β : Type} (f : β → β) (l : List β) (k : ℕ) : List β := (l.take k).map f ++ l.drop k
theorem upto_length {β : Type} (f : β → β) (l : List β) (k : ℕ) : (Upto f l k).length = l.length := by
  simp [Upto]; omega
theorem upto_get {β : Type} (f : β → β) (l : List β) {k : ℕ} (h : k < l.length) :
    (Upto f l k)[k]? = some l[k] := by
  simp [Upto, Nat.min_eq_left h.le, h]
theorem upto_succ {β : Type} (f : β → β) (l : List β) {k : ℕ} (h : k < l.length) :
    Upto f l (k + 1) = (Upto f l k).set k (f l[k]) := by
  have e : (List.map f (l.take k)).length = k := by simp; omega
  rw [Upto, Upto, List.set_append_right _ _ (by omega), e, Nat.sub_self, List.drop_eq_getElem_cons h, List.set_cons_zero,
    List.take_succ_eq_append_getElem h, List.map_append, List.append_assoc]
  rfl
theorem upto_all {β : Type} (f : β → β) (l : List β) : Upto f l l.length = l.map f := by simp [Upto]
/-- One more item is changed. -/
theorem upto_step {α β : Type} (g : α → β) (f : β → β) {l : List β} {v : List α} {k : ℕ} (e : v.map g = Upto f l k)
    (hk : k < v.length) : ∃ h : k < l.length, g v[k] = l[k] ∧ ∀ y, g y = f (g v[k]) → (v.set k y).map g = Upto f l (k + 1) := by
  have hl : k < l.length := by rw [← upto_length f l k, ← e]; simpa using hk
  have a : g v[k] = l[k] := by simpa [hk] using (congrArg (·[k]?) e).trans (upto_get f l hl)
  exact ⟨hl, a, fun y hy => by rw [List.map_set, e, hy, a, upto_succ f l hl]⟩

theorem kind_ne (a b : wire.Kind) : core.cmp.PartialEq.ne.trait_default wire.Kind.Insts.CoreCmpPartialEqKind a b =
    ok (!decide (toKind a = toKind b)) := ne_of_eq _ (kind_eq a b)

theorem passed_spec (h : Rep LI HI C r s) (x : wire.Slot) :
    core.Relay.passed LI HI r x ⦃ b => b = Spec.passed s (toSlot x) ⦄ := by
  rw [← h.state]
  unfold core.Relay.passed Spec.passed
  simp only [toState, kind_ne, toSlot]
  rcases r.finalized with _ | top
  · simp
  · simp only [Option.map_some, Option.any_some]
    split
    · rename_i c
      have c' : x.view.val < top.val := by scalar_tac
      simp [c']
    · rename_i c
      have c' : ¬x.view.val < top.val := by scalar_tac
      split
      · rename_i e; simp [e, show toKind .Finalize = .finalize from rfl]
      · rename_i e
        have e' : ¬top.val = x.view.val := fun d => e (UScalar.eq_of_val_eq d)
        simp [c', e']

theorem answer_eq (a : Option (alloc.vec.Vec U8)) (v : alloc.vec.Vec U8) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq (core.cmp.PartialEqVec core.cmp.PartialEqU8) a (some v) =
      ok (decide (a.map (·.val) = some v.val)) := by
  rcases a with _ | a
  · simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq]
  · simp only [Option.map_some, Option.some.injEq]
    refine Eq.trans ?_ (slice_eq a.slice v.slice)
    simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, alloc.vec.partial_eq.PartialEqVec.eq,
      core.slice.cmp.PartialEqSlice.eq, UScalar.eq_equiv]
    rfl

theorem announcers_spec (x : core.Want) :
    core.Want.announcers x ⦃ v => nats v.val = (toWant x).offers.map (·.peer) ⦄ := by
  unfold core.Want.announcers core.Want.announcers_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec U32) => v.val = (x.offers.val.take k).map (·.peer)) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · intro i it it' v hi e hv
    have hi : i.val < x.offers.val.length := by simpa using hi
    have := x.offers.property
    have lv : v.val.length = i.val := by rw [hv]; simp; omega
    simp only [core.Want.announcers_loop.body, e, bind_tc_ok]
    step as ⟨o, ho⟩
    step as ⟨v', hv'⟩
    exact ⟨_, rfl, by rw [hv', hv, ho, List.take_succ_eq_append_getElem hi, List.map_append]; rfl⟩
  · intro it it' v e hv
    simp only [core.Want.announcers_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simp [nats, hv, toWant, toOffer]⟩

theorem forget_spec (y : core.PeerState) (x : wire.Slot) :
    core.PeerState.forget y x ⦃ z => toPeer C z = (toPeer C y).forget (toSlot x) ⦄ := by
  unfold core.PeerState.forget
  step with vec_retain_spec _ _ _ (fun o => !(toSlot x).covers (toSlot o)) as ⟨v, hv⟩
  · intro o _; simp [core.PeerState.forget.closure.Insts.CoreOpsFunctionFnMutTupleSharedSlotBool.call_mut, covers_eq]
  step with vec_retain_spec _ _ _ (fun o : core.Vote => !(toSlot x).covers (toSlot o.slot)) as ⟨u, hu⟩
  · intro o _; simp [core.PeerState.forget.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool.call_mut, covers_eq]
  simp [toPeer, Spec.Peer.forget, hv, hu, List.filter_map, Function.comp_def, toVote]

theorem forget_loop (v : alloc.vec.Vec core.PeerState) (x : wire.Slot) :
    core.Relay.mark_held_loop ⟨0#usize, v.len⟩ v x.view x.kind ⦃ u =>
      u.val.map (toPeer C) = (v.val.map (toPeer C)).map (·.forget (toSlot x)) ⦄ := by
  unfold core.Relay.mark_held_loop
  refine index_loop _ (fun k (u : alloc.vec.Vec core.PeerState) =>
    u.val.map (toPeer C) = Upto (·.forget (toSlot x)) (v.val.map (toPeer C)) k) _ _ _ _ (by simp) (by simp [Upto]) ?_ ?_
  · intro i it it' u hi e hu
    have lu : u.val.length = v.val.length := by simpa [upto_length] using congrArg List.length hu
    have hi : i.val < u.val.length := by simpa [lu] using hi
    obtain ⟨_, _, next⟩ := upto_step _ _ hu hi
    simp only [core.Relay.mark_held_loop.body, e, bind_tc_ok]
    step as ⟨y, back, hy, hb⟩
    step with forget_spec (C := C) as ⟨z, hz⟩
    exact ⟨_, rfl, by rw [hb]; simpa using next z (by rw [hz, hy])⟩
  · intro it it' u e hu
    simp only [core.Relay.mark_held_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hu, ← upto_all]; simp⟩

theorem early_eq (y : core.PeerState) (view : U64) : core.PeerState.early y view =
    ok ((toPeer C y).votes.any fun v => v.early ∧ view.val ≤ v.slot.view) := by
  suffices core.PeerState.early y view ⦃ b => b = (toPeer C y).votes.any fun v => v.early ∧ view.val ≤ v.slot.view ⦄ by
    obtain ⟨b, e, rfl⟩ := spec_imp_exists this; exact e
  unfold core.PeerState.early
  simp only [iter_eq, bind_tc_ok]
  step with any_spec' _ _ (fun v : core.Vote => decide (v.early ∧ view.val ≤ v.slot.view.val)) as ⟨b, _, hb⟩
  · intro v _
    cases e : v.early <;>
      simp [core.PeerState.early.closure.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool.call_mut, e]
  simp only [hb, toPeer, List.any_map, deref_val]
  rfl

theorem reach_spec (h : Rep LI HI C r s) (view : U64) :
    core.Relay.reach LI HI r now view ⦃ y => Rep LI HI C y (Spec.reach C s now.nanos view.val) ⦄ := by
  have hr : C.replay = r.settings.replay := congrArg (·.replay) h.fixed.settings
  have hs : s.reached = r.reached.val := by rw [← h.state]; rfl
  have hp : s.replay = r.replay.map (·.nanos) := by rw [← h.state]; rfl
  unfold core.Relay.reach
  split
  · rename_i c
    have c : ¬view.val ≤ s.reached := by scalar_tac
    refine spec_bind (Pₘ := fun x : Bool × Bool => x.1 = r.settings.replay ∧ x.2 = (C.replay &&
      s.peers.any fun p => p.votes.any fun v => v.early ∧ view.val ≤ v.slot.view)) ?_ ?_
    · split
      · rename_i e
        simp only [iter_eq, bind_tc_ok]
        step with any_spec' _ _ (fun y : core.PeerState =>
          (toPeer C y).votes.any fun v => v.early ∧ view.val ≤ v.slot.view) as ⟨b, _, hb⟩
        · intro y _
          simp only [core.Relay.reach.closure.Insts.CoreOpsFunctionFnMutTupleSharedPeerStateBool.call_mut,
            early_eq (C := C), bind_tc_ok]
        simp only [hb, e, hr, h.peers, List.any_map, Function.comp_def, deref_val, Bool.true_and, and_self]
      · rename_i e; simp [hr, e]
    rintro ⟨b, early⟩ ⟨rfl, he⟩
    have plain : Rep LI HI C { r with reached := view } { s with reached := view.val } :=
      ⟨h.fixed, by rw [← h.state]; rfl⟩
    dsimp only at he
    rw [Spec.reach, if_neg c, uncurry_apply_pair]
    cases early
    · rw [if_neg (by simp), if_neg (by rw [← and_assoc, ← Bool.and_eq_true, ← he]; simp)]
      exact (spec_ok _).2 plain
    rw [if_pos rfl]
    rcases e : r.replay with _ | d
    · simp only [core.option.Option.is_none, Option.isNone_none, if_true]
      step as ⟨d, hd⟩
      step as ⟨d', hd'⟩
      rw [if_pos (by rw [← and_assoc, ← Bool.and_eq_true, ← he, hp, e]; simp)]
      exact ⟨h.fixed, by rw [← h.state]; simp [toState, hd', hd, after_eq]⟩
    · simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false]
      rw [if_neg (by rw [hp, e]; simp), ← e]
      exact (spec_ok _).2 plain
  · rw [Spec.reach, if_pos (by scalar_tac)]; exact (spec_ok _).2 h

theorem thank_spec (h : Rep LI HI C r s) (ok' : Spec.Ok C s) (up : Spec.Rising s) (x : wire.Slot) (m : Slice U8) :
    core.Relay.thank LI HI r x m ⦃ y => Rep LI HI C y (Spec.thank C s (toSlot x) m.val) ⦄ := by
  unfold core.Relay.thank Spec.thank
  step with wanted_spec h up as ⟨o, ho⟩
  rw [find_of_idx, show s.wants.findIdx? _ = _ from ho.symm]
  rcases o with _ | w
  · simpa using h
  have hw : w.val < r.wants.val.length := by simpa [h.wants] using idx_lt ho.symm
  have e : s.wants[w.val]? = some (toWant r.wants.val[w.val]) := by simp [h.wants, hw]
  simp only [Option.map_some, Option.bind_some, e, iter_eq, bind_tc_ok]
  step as ⟨y, hy⟩
  step with any_spec' _ _ (fun o : core.Offer => o.answer.isSome) as ⟨b, _, hb⟩
  · intro _ _; rfl
  simp only [deref_val] at hb
  rw [← hy]
  have off : (toWant y).offers = y.offers.val.map toOffer := rfl
  cases b
  · have : (toWant y).offers.find? (fun o => decide (o.answer = some (C.hash m.val))) = none := by
      simp only [off, List.find?_eq_none, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      intro o ho
      have := (List.any_eq_false.1 hb.symm) o ho
      cases ha : o.answer <;> simp_all [toOffer]
    simpa [this] using h
  simp only [if_true]
  step with message_digest_spec h.fixed.hash as ⟨v, hv⟩
  step as ⟨y', hy'⟩
  rw [← hy] at hy'; subst hy'
  step with position_spec _ _ (fun o : core.Offer => decide ((toOffer o).answer = some (C.hash m.val))) as ⟨o, _, ho'⟩
  · intro o _
    simp [core.Relay.thank.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool.call_mut, answer_eq, toOffer, hv]
  simp only [deref_val] at ho'
  rw [find_of_idx, off, List.findIdx?_map, Function.comp_def, ← ho']
  rcases o with _ | k
  · simpa using h
  have hk : k.val < y'.offers.val.length := idx_lt ho'.symm
  simp only [Option.map_some, Option.bind_some, List.getElem?_map, List.getElem?_eq_getElem hk]
  step as ⟨z, hz⟩
  rw [← hy] at hz; subst hz
  step as ⟨o, ho''⟩
  have hp : o.peer.val < s.peers.length := by
    have := (ok'.wants (toWant z) (List.mem_of_getElem? (hy ▸ e))).1 (toOffer o) (by
      rw [off, ho'']; exact List.mem_map_of_mem (List.getElem_mem _))
    exact lt_of_lt_of_le this.1 ok'.peers.1
  rw [← ho'']
  exact mark_spec h o.peer hp 0#u64

/-- A slot that is not held joins the list, whose lowest gives way beyond 1,024. -/
theorem hold_spec (hw : System.Platform.numBits = 64) (v : alloc.vec.Vec wire.Slot) (hv : v.val.length < 2 ^ 62)
    (x : wire.Slot) (b : Bool) : (if b = true then ok v else do
      let v2 ← core.add_slot v x
      if v2.len > core.HELD then do
        let (_, v3) ← alloc.vec.Vec.remove Global v2 0#usize
        ok v3
      else ok v2 : Result _) ⦃ u => u.val.map toSlot = if b then v.val.map toSlot else
        if 1024 < (Spec.addSlot (v.val.map toSlot) (toSlot x)).length then (Spec.addSlot (v.val.map toSlot) (toSlot x)).tail
        else Spec.addSlot (v.val.map toSlot) (toSlot x) ⦄ := by
  have := usize_max hw
  cases b
  · simp only [Bool.false_eq_true, if_false]
    step as ⟨u, hu⟩
    rw [← hu]
    have : core.HELD.val = 1024 := by simp [core.HELD]
    split
    · step as ⟨_, z, _, hz⟩
      rw [if_pos (by simp; scalar_tac), hz]; simp
    · rw [if_neg (by simp; scalar_tac)]; simp
  · simp

theorem mark_held_spec (h : Rep LI HI C r s) (up : Spec.Rising s) (hh : s.held.length < 2 ^ 62) (x : wire.Slot) :
    core.Relay.mark_held LI HI r x ⦃ y =>
      nats y.1.val = Spec.announcers s (toSlot x) ∧ Rep LI HI C y.2 (Spec.markHeld s (toSlot x)) ⦄ := by
  have hf : s.finalized = r.finalized.map (·.val) := by rw [← h.state]; rfl
  have hd : s.held = r.held.val.map toSlot := by rw [← h.state]; rfl
  have lh : r.held.val.length < 2 ^ 62 := by simpa [hd] using hh
  unfold core.Relay.mark_held
  step with wanted_spec h up as ⟨o, ho⟩
  refine spec_bind (Pₘ := fun y : core.Relay L H × alloc.vec.Vec U32 =>
    ∃ v, y = (r, v) ∧ nats v.val = Spec.announcers s (toSlot x)) ?_ ?_
  · rw [Spec.announcers, find_of_idx, show s.wants.findIdx? _ = _ from ho.symm]
    rcases o with _ | w
    · simp [nats]
    have hw : w.val < r.wants.val.length := by simpa [h.wants] using idx_lt ho.symm
    dsimp only
    step as ⟨y, hy⟩
    step with announcers_spec as ⟨v, hv⟩
    simp [hv, h.wants, hw, hy]
  rintro _ ⟨heard, rfl, hheard⟩
  rw [uncurry_apply_pair]
  refine spec_bind (Pₘ := fun y : Option U64 × wire.Slot × Bool =>
    ∃ b, y = (r.finalized, x, b) ∧ b = s.finalized.all (· < x.view.val)) ?_ ?_
  · rw [hf]; cases r.finalized <;> simp
  rintro _ ⟨higher, rfl, hhigh⟩
  simp only [uncurry_apply_pair, kind_eq, bind_tc_ok]
  refine spec_bind (Pₘ := fun y : Option U64 × alloc.vec.Vec wire.Slot =>
    y.1.map (·.val) = (Spec.markHeld s (toSlot x)).finalized ∧ y.2.val.map toSlot = (Spec.markHeld s (toSlot x)).held) ?_ ?_
  · have other (c : ¬((toSlot x).kind = .finalize ∧ s.finalized.all (· < (toSlot x).view))) (b : Bool)
        (hb : b = s.holds (toSlot x)) (u : alloc.vec.Vec wire.Slot) (hu : u.val.map toSlot = if b then r.held.val.map toSlot else
        if 1024 < (Spec.addSlot (r.held.val.map toSlot) (toSlot x)).length then
          (Spec.addSlot (r.held.val.map toSlot) (toSlot x)).tail else Spec.addSlot (r.held.val.map toSlot) (toSlot x)) :
        r.finalized.map (·.val) = (Spec.markHeld s (toSlot x)).finalized ∧
          u.val.map toSlot = (Spec.markHeld s (toSlot x)).held := by
      simp only [Spec.markHeld, if_neg c, ← hb, hu, ← hd]
      cases b <;> simp [hf]
    split
    · rename_i c
      split
      · rename_i c'
        step with vec_retain_spec _ _ _ (fun o : wire.Slot => decide (x.view.val < o.view.val)) as ⟨u, hu⟩
        · intro o _; simp [core.Relay.mark_held.closure.Insts.CoreOpsFunctionFnMutTupleSharedSlotBool.call_mut]
        have : (toSlot x).kind = .finalize ∧ s.finalized.all (· < (toSlot x).view) :=
          ⟨of_decide_eq_true c, hhigh ▸ c'⟩
        simp only [Spec.markHeld, if_pos this, hu, hd, List.filter_map]
        exact ⟨rfl, rfl⟩
      · rename_i c'
        step with holds_spec h as ⟨b, hb⟩
        refine spec_bind (hold_spec h.fixed.words r.held lh x b) fun u hu => (spec_ok _).2 ?_
        exact other (fun d => c' (hhigh ▸ d.2)) b hb u hu
    · rename_i c
      step with holds_spec h as ⟨b, hb⟩
      refine spec_bind (hold_spec h.fixed.words r.held lh x b) fun u hu => (spec_ok _).2 ?_
      exact other (fun d => c (decide_eq_true d.1)) b hb u hu
  rintro ⟨fin, held⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  rw [uncurry_apply_pair]
  step with vec_retain_spec _ _ _ (fun o : core.Want => !(toSlot x).covers (toSlot o.slot)) as ⟨ws, hws⟩
  · intro o _
    simp [core.Relay.mark_held.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedWantBool.call_mut, covers_eq]
  step with forget_loop (C := C) as ⟨ps, hps⟩
  refine ⟨hheard, h.fixed, ?_⟩
  have e : Spec.markHeld s (toSlot x) = { s with
      finalized := (Spec.markHeld s (toSlot x)).finalized, held := (Spec.markHeld s (toSlot x)).held,
      wants := s.wants.filter (!(toSlot x).covers ·.slot), peers := s.peers.map (·.forget (toSlot x)) } := by
    simp only [Spec.markHeld]; split_ifs <;> rfl
  rw [e, ← h1, ← h2, h.peers, ← hps, h.wants, List.filter_map, ← h.state]
  simp only [toState, hws]
  rfl

end Refine.ChainRelay
