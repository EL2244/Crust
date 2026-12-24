import Refine.ChainRelay.Proof.RoundAsk
/-! Rule 11 in the code. -/
namespace Refine.ChainRelay.Round
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_relay Rust Refine.Maps
variable {L H : Type} {LI : layout.Layout L} {HI : ext.Hash H} {C : Spec.Conf} {r : core.Relay L H} {s : Spec.State}
  (now : core.time.Duration)

def toFound (t : core.Turn) : Spec.Found :=
  ⟨t.fresh, t.met.val.map toGoal, t.first.map fun x => (x.1.val, x.2.1.val, x.2.2.val)⟩

theorem meet_spec (t : core.Turn) (last : U64) (w k : Usize) :
    core.Turn.meet t last w k ⦃ x => toFound x = (toFound t).meet last.val w.val k.val ∧ x.met = t.met ⦄ := by
  unfold core.Turn.meet Spec.Found.meet
  rcases e : t.first with _ | ⟨i, a, b⟩
  · simp [toFound, e]
  · by_cases c : last.val < i.val <;> simp [toFound, e, c]

theorem above_eq (h : Rep LI HI C r s) (x : wire.Slot) : core.Relay.above LI HI r x = ok (Spec.above s (toSlot x)) := by
  suffices core.Relay.above LI HI r x ⦃ b => b = Spec.above s (toSlot x) ⦄ by
    obtain ⟨b, e, rfl⟩ := spec_imp_exists this; exact e
  unfold core.Relay.above Spec.above
  rw [show s.held = r.held.val.map toSlot by rw [← h.state]; rfl]
  simp only [alloc.vec.Vec.is_empty, bind_tc_ok]
  split
  · rename_i d
    have : r.held.val = [] := by simpa using d
    simp [this]
  rename_i d
  have lk := List.length_pos_iff.2 (show r.held.val ≠ [] by simpa using d)
  step as ⟨i, hi⟩
  step as ⟨y, hy⟩
  have : r.held.val.getLast? = some y := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), hy]
    congr 2
    simpa using hi.symm
  simp [below_eq, List.getLast?_map, this]

theorem find_idx {α : Type} (q : α → Bool) : ∀ l : List α, l.find? q = (l.findIdx? q).bind (l[·]?)
  | [] => rfl
  | x :: l => by
    rw [List.find?_cons, List.findIdx?_cons, find_idx q l]
    cases q x
    · cases l.findIdx? q <;> simp
    · simp

theorem noted_spec (l : Slice (U32 × wire.Slot)) (p : U32) :
    core.noted l p ⦃ o => o.map toSlot = Spec.goalOf (l.val.map toGoal) p.val ⦄ := by
  unfold core.noted Spec.goalOf
  simp only [iter_eq, bind_tc_ok]
  refine spec_bind (position_spec _ _ (fun y : U32 × wire.Slot => decide (y.1.val = p.val)) l ?_) fun ⟨o, it⟩ ho => ?_
  · rintro ⟨i, y⟩ _
    simp [core.noted.closure.Insts.CoreOpsFunctionFnMutTupleSharedPairU32SlotBool.call_mut, peer_eq]
  dsimp only at ho
  rw [List.find?_map, find_idx, show ((fun x : ℕ × Spec.Slot => decide (x.1 = p.val)) ∘ toGoal) =
    fun y : U32 × wire.Slot => decide (y.1.val = p.val) from rfl, ← ho]
  rcases o with _ | k
  · simp
  obtain ⟨hk, -⟩ := List.findIdx?_eq_some_iff_getElem.1 ho.symm
  simp only [uncurry_apply_pair]
  step as ⟨i, z, hy⟩
  have hk : k.val < l.val.length := hk
  simp [List.getElem?_eq_getElem hk, ← hy, toGoal]

theorem short_spec (h : Rep LI HI C r s) (second : Bool) (p : U32) :
    core.Relay.short LI HI r second p ⦃ b => b = Spec.short s second p.val ⦄ := by
  obtain ⟨g1, g2, eg⟩ : ∃ a b, r.goals = (a, b) := ⟨_, _, rfl⟩
  have e0 : s.goals = (g1.val.map toGoal, g2.val.map toGoal) := by rw [← h.state, toState, eg]
  have eta : { r with goals := (g1, g2) } = r := by rw [← eg]
  unfold core.Relay.short Spec.short
  rw [e0]
  cases second <;> simp only [eg, Bool.false_eq_true, if_false, if_true, bind_tc_ok, uncurry_apply_pair, eta] <;>
    refine spec_bind (noted_spec _ p) fun o ho => ?_
  all_goals
    rw [deref_val] at ho
    rw [← ho]
    rcases o with _ | x
    · simp
    refine spec_bind (holds_spec h x) fun b hb => ?_
    cases c : s.holds (toSlot x) <;> simp [hb, c, above_eq h]

/-- The validators that have been met are distinct. -/
def Apart (t : core.Turn) : Prop := (t.met.val.map (·.1.val)).Nodup

theorem scan_slot_spec (h : Rep LI HI C r s) (fine : Spec.Ok C s) (last : Bool) (w : Usize) (hw : w.val < s.wants.length)
    (waits : Bool) (t : core.Turn) (hn : Apart t) : core.Relay.scan_slot LI HI r last w waits t ⦃ x =>
      toFound x = (List.range (s.want w.val).offers.length).foldl (Spec.scanOffer s last w.val waits) (toFound t) ∧
      Apart x ⦄ := by
  have hw' : w.val < r.wants.val.length := by rwa [← wants_len h]
  have ox := want_ok fine w.val
  have ew := h.want hw'
  have big := usize_max h.fixed.words
  have eta : (⟨r.settings, r.layout, r.epoch, r.n, r.me, r.payload, r.seed, r.finalized, r.held, r.reached, r.owed, r.replay,
      r.kept, r.waiting, r.earned, r.free_at, r.cycle, r.outer, r.wants, r.peers, r.step, r.turn, r.goals, r.actions,
      r.counts, r.hasher⟩ : core.Relay L H) = r := rfl
  unfold core.Relay.scan_slot core.Relay.scan_slot_loop
  simp only [idx _ _ hw', bind_tc_ok]
  rw [show (s.want w.val).offers.length = r.wants.val[w.val].offers.val.length by rw [ew]; simp [toWant]]
  refine index_loop _ (fun k (x : Bool × Bool × core.Turn) => x.1 = last ∧ x.2.1 = waits ∧
    toFound x.2.2 = (List.range k).foldl (Spec.scanOffer s last w.val waits) (toFound t) ∧ Apart x.2.2)
    _ _ _ _ (by simp) ⟨rfl, rfl, rfl, hn⟩ ?_ ?_
  · rintro k it it' ⟨last, waits, u⟩ hk e ⟨rfl, rfl, h1, h2⟩
    have hk : k.val < r.wants.val[w.val].offers.val.length := by simpa using hk
    dsimp only at h1 h2
    have eo : (s.want w.val).offer k.val = toOffer r.wants.val[w.val].offers.val[k.val] := by rw [ew, toWant_offer _ hk]
    have lt := (offer_ok ox (k := k.val) (by rw [ew]; simpa [toWant] using hk)).1.trans_le fine.peers.1
    have es : (s.want w.val).slot = toSlot r.wants.val[w.val].slot := by rw [ew]; rfl
    rw [List.range_succ, List.foldl_append, ← h1, List.foldl_cons, List.foldl_nil, Spec.scanOffer]
    rw [eo] at lt ⊢
    simp only [core.Relay.scan_slot_loop.body, e, bind_tc_ok, uncurry_apply_pair, idx _ _ hw', idx _ _ hk, lift, es, eta]
    generalize r.wants.val[w.val].offers.val[k.val] = o at lt ⊢
    have hp : (UScalar.cast .Usize o.peer).val < r.peers.val.length := by rw [cast32, ← peers_len h]; exact lt
    rw [idx _ _ hp, bind_tc_ok, show (toOffer o).peer = o.peer.val from rfl, peer32 h hp]
    generalize r.peers.val[(UScalar.cast .Usize o.peer).val] = y
    have f1 : (toOffer o).fresh = o.fresh := rfl
    have f2 : (toOffer o).running = o.running := rfl
    have f3 : (toPeer C y).blocked = y.blocked := rfl
    cases c1 : o.fresh
    · exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, by simp [f1, c1], h2⟩
    cases c2 : y.blocked
    swap
    · exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, by simp [f3, c2], h2⟩
    simp only [if_true, Bool.false_eq_true, if_false, bind_tc_ok, f1, f2, f3, c1, c2, not_true, or_self]
    cases c3 : o.running
    swap
    · exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, by simp [toFound], h2⟩
    simp only [Bool.false_eq_true, if_false, false_or]
    refine spec_bind (noted_spec _ o.peer) fun g hg => ?_
    rw [deref_val] at hg
    rw [show (toFound u).met = u.met.val.map toGoal from rfl, ← hg]
    rcases g with _ | g
    swap
    · exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, by simp [toFound], h2⟩
    have new : o.peer.val ∉ u.met.val.map (·.1.val) := fun c => by
      obtain ⟨z, hz, ez⟩ := List.mem_map.1 c
      have := List.find?_eq_none.1 (Option.map_eq_none_iff.1 hg.symm) (toGoal z) (List.mem_map_of_mem hz)
      exact this (decide_eq_true ez)
    have few : u.met.val.length ≤ 2 ^ 32 := by
      have := Spec.length_le_of_nodup h2 (n := 2 ^ 32) fun x hx => by
        obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
        exact z.1.hBounds
      rwa [List.length_map] at this
    simp only [core.option.Option.is_none, Option.isNone_none, if_true, Option.map_none, Option.isSome_none,
      Bool.false_eq_true, if_false]
    step as ⟨met, hmet⟩
    have nd : (met.val.map (·.1.val)).Nodup := by
      rw [hmet, List.map_append]
      exact List.Nodup.append h2 (List.nodup_singleton _) (by simpa using new)
    have em : met.val.map toGoal = u.met.val.map toGoal ++ [(o.peer.val, toSlot r.wants.val[w.val].slot)] := by
      simp [hmet, toGoal]
    rw [← em]
    obtain ⟨a, b, ey⟩ : ∃ a b, y.turned = (a, b) := ⟨_, _, rfl⟩
    have f4 : (toPeer C y).turned = (a.val, b.val) := by simp [toPeer, ey]
    cases waits
    swap
    · simp only [if_true, true_or]
      exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, rfl, nd⟩
    simp only [Bool.false_eq_true, if_false, false_or]
    refine spec_bind (short_spec h last o.peer) fun sh hsh => ?_
    rw [← hsh]
    cases sh
    · simp only [Bool.false_eq_true, if_false, not_false_eq_true, if_true]
      exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, rfl, nd⟩
    cases last <;> simp only [ey, f4, uncurry_apply_pair, Bool.false_eq_true, if_true, if_false, not_true] <;>
      exact spec_bind (meet_spec _ _ _ _) fun z hz => (spec_ok _).2 ⟨_, rfl, rfl, rfl, hz.1, by unfold Apart; rw [hz.2]; exact nd⟩
  · rintro it it' ⟨_, _, u⟩ e ⟨rfl, rfl, h1, h2⟩
    simp only [core.Relay.scan_slot_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa using h1, h2⟩

theorem scan_spec (h : Rep LI HI C r s) (fine : Spec.Ok C s) (last : Bool) :
    core.Relay.scan LI HI r last ⦃ x => toFound x = Spec.scan s last ⦄ := by
  have wl := wants_len h
  have eta : (⟨r.settings, r.layout, r.epoch, r.n, r.me, r.payload, r.seed, r.finalized, r.held, r.reached, r.owed, r.replay,
      r.kept, r.waiting, r.earned, r.free_at, r.cycle, r.outer, r.wants, r.peers, r.step, r.turn, r.goals, r.actions,
      r.counts, r.hasher⟩ : core.Relay L H) = r := rfl
  unfold core.Relay.scan core.Relay.scan_loop Spec.scan
  refine index_loop _ (fun j (x : core.Turn × Bool) =>
    (toFound x.1, x.2) = ((List.range s.wants.length).reverse.take j).foldl (Spec.scanSlot s last) ({}, false) ∧
    Apart x.1) _ _ _ _ (by simp) ⟨rfl, by simp [Apart]⟩ ?_ ?_
  · rintro j it it' ⟨u, covered⟩ hj e ⟨h1, h2⟩
    have hj : j.val < r.wants.val.length := by simpa using hj
    dsimp only at h1 h2
    rw [take_fold _ _ _ (by simpa [wl] using hj), ← h1]
    simp only [core.Relay.scan_loop.body, e, bind_tc_ok, uncurry_apply_pair, eta]
    step as ⟨i, hi⟩
    step as ⟨w, hw⟩
    have hw' : w.val < r.wants.val.length := by simp at hi; omega
    rw [show (List.range s.wants.length).reverse[j.val]'(by simpa [wl] using hj) = w.val by
      simp at hi; simp [wl]; omega, Spec.scanSlot]
    have ew := h.want hw'
    have eg : (s.want w.val).given = [] ↔ r.wants.val[w.val].given.val = [] := by rw [ew]; simp [toWant]
    have es : (s.want w.val).slot = toSlot r.wants.val[w.val].slot := by rw [ew]; rfl
    have ek : toKind r.wants.val[w.val].slot.kind = (s.want w.val).slot.kind := by rw [es]; rfl
    simp only [idx _ _ hw', idx' _ _ hw', bind_tc_ok, alloc.vec.Vec.is_empty, kind_eq, ek, above_eq h, ← es,
      show toKind .Finalize = .finalize from rfl]
    have key : ∀ waits : Bool, core.Relay.scan_slot LI HI r last w waits u ⦃ x => toFound x =
        (List.range (s.want w.val).offers.length).foldl (Spec.scanOffer s last w.val waits) (toFound u) ∧
        Apart x ⦄ := fun waits => scan_slot_spec h fine last w (wl ▸ hw') waits u h2
    by_cases c1 : r.wants.val[w.val].given.val = [] <;> by_cases c2 : (s.want w.val).slot.kind = .finalize <;>
      cases c3 : Spec.above s (s.want w.val).slot <;> cases covered <;> cases last <;>
      simp only [c1, c2, eg, List.isEmpty_iff, List.isEmpty_nil, not_true, not_false_eq_true, decide_true, decide_false,
        Bool.false_eq_true, if_true, if_false, bind_tc_ok, uncurry_apply_pair, ne_eq, or_true, true_or, or_false,
        false_or, and_true, true_and, and_false, false_and, or_self, and_self] <;>
      first
        | exact (spec_ok _).2 ⟨_, rfl, rfl, h2⟩
        | exact spec_bind (key _) fun z hz => (spec_ok _).2 ⟨_, rfl, by rw [hz.1], hz.2⟩
  · rintro it it' ⟨u, covered⟩ e ⟨h1, -⟩
    simp only [core.Relay.scan_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [List.take_of_length_le (by simp [wl])] at h1
    exact ⟨_, rfl, congrArg Prod.fst h1⟩

theorem askInTurn_frame (t : ℕ) (last : Bool) (w k : ℕ) :
    (Spec.askInTurn C s t last w k).wants.length = s.wants.length ∧ (Spec.askInTurn C s t last w k).waiting = s.waiting ∧
    (Spec.askInTurn C s t last w k).peers.map (·.votes.length) = s.peers.map (·.votes.length) ∧
    (Spec.askInTurn C s t last w k).actions.length = s.actions.length + 1 := by
  obtain ⟨a, b, -⟩ := @ask_facts C { s.stepped with wants := s.stepped.wants.set w { slot := (s.stepped.want w).slot } } t
    (Spec.draw C s.stepped).1 (s.stepped.want w) k
  unfold Spec.askInTurn
  dsimp only at a b ⊢
  generalize Spec.ask C _ t _ _ k = z at a b ⊢
  refine ⟨?_, a.waiting, Eq.trans (map_modify _ _ _ _ fun _ => by rfl) a.votes, b⟩
  show (List.set _ _ _).length = _
  rw [List.length_set, a.wants, List.length_set]; rfl

theorem halfTurn_frame (t : ℕ) (last : Bool) :
    (Spec.halfTurn C s t last).wants.length = s.wants.length ∧ (Spec.halfTurn C s t last).waiting = s.waiting ∧
    (Spec.halfTurn C s t last).peers.map (·.votes.length) = s.peers.map (·.votes.length) ∧
    (Spec.halfTurn C s t last).actions.length ≤ s.actions.length + 1 := by
  unfold Spec.halfTurn
  split
  · obtain ⟨a, b, c, d⟩ := @askInTurn_frame C s t last _ _
    exact ⟨a, b, c, d.le⟩
  · exact ⟨rfl, rfl, rfl, by omega⟩

theorem takeTurn_frame (t : ℕ) :
    (Spec.takeTurn C s t).wants.length = s.wants.length ∧ (Spec.takeTurn C s t).waiting = s.waiting ∧
    (Spec.takeTurn C s t).peers.map (·.votes.length) = s.peers.map (·.votes.length) ∧
    (Spec.takeTurn C s t).actions.length ≤ s.actions.length + 2 := by
  obtain ⟨a, b, c, d⟩ := @halfTurn_frame C s t false
  obtain ⟨a', b', c', d'⟩ := @halfTurn_frame C (Spec.halfTurn C s t false) t true
  exact ⟨a'.trans a, b'.trans b, c'.trans c, d'.trans (by omega)⟩

theorem ok_halfTurn (fine : Spec.Ok C s) (t : ℕ) (last : Bool) : Spec.Ok C (Spec.halfTurn C s t last) := by
  unfold Spec.halfTurn
  split
  exacts [fine.askInTurn .., fine]

theorem ask_due (t : ℕ) (salt : Spec.Bytes) (x : Spec.Want) (k : ℕ) : (Spec.ask C s t salt x k).2.due = x.due := by
  rcases e : Spec.claim C t (x.offer k).subject salt (x.offer k).shape.signers s with ⟨bits, prints, u⟩
  rw [ask_eq salt x k e]
  rfl

variable [Ext]

theorem ask_in_turn_spec (h : Rep LI HI C r s) (fine : Spec.Ok C s) (ha : s.actions.length < 2 ^ 63) (hv : Few s)
    (last : Bool) (w k : Usize) (hw : w.val < s.wants.length) (hk : k.val < (s.want w.val).offers.length) :
    core.Relay.ask_in_turn LI HI r now last w k ⦃ x => Rep LI HI C x (Spec.askInTurn C s now.nanos last w.val k.val) ⦄ := by
  unfold core.Relay.ask_in_turn Spec.askInTurn
  have ok1 := fine.stepped
  obtain ⟨⟨⟨salt, secret⟩, r2⟩, e, hd, h2⟩ := spec_imp_exists (draw_spec h)
  dsimp only at hd h2 ⊢
  have hs : salt.val.length ≤ 16 := by
    rw [show salt.val = _ from congrArg Prod.fst hd]; simp [Spec.draw]
  have f1 : Few s.stepped := hv
  have a1 : s.stepped.actions.length < 2 ^ 63 := ha
  have w1 : w.val < s.stepped.wants.length := hw
  have k1 : k.val < (s.stepped.want w.val).offers.length := hk
  generalize s.stepped = t at *
  have hw' : w.val < r2.wants.val.length := by rwa [← wants_len h2]
  have ox := want_ok ok1 w.val
  have lt := (offer_ok ox k1).1.trans_le ok1.peers.1
  rw [h2.want hw'] at ox k1 lt ⊢
  simp only [e, bind_tc_ok, uncurry_apply_pair, idx' _ _ hw', idxm' _ _ hw', idx _ _ hw', idxm _ _ hw', ← hd, lift]
  generalize r2.wants.val[w.val] = x at ox k1 lt ⊢
  have hk' : k.val < x.offers.val.length := by simpa [toWant] using k1
  step as ⟨empty, hempty⟩
  have h3 := setWant h2 (alloc.vec.Vec.set_val_eq r2.wants w empty)
  rw [hempty] at h3
  rw [toWant_offer x hk'] at lt ⊢
  simp only [core.mem.replace, uncurry_apply_pair, idx _ _ hk', idx' _ _ hk', bind_tc_ok, vec_clone_eq]
  obtain ⟨⟨r3, y⟩, e3, h4, hy⟩ := spec_imp_exists (ask_spec now h3 f1 ok1.peers.1 a1 x ox k hk' salt hs)
  obtain ⟨kp, -⟩ := @ask_facts C { t with wants := t.wants.set w.val { slot := toSlot x.slot } } now.nanos salt.val (toWant x) k.val
  have kd := @ask_due C { t with wants := t.wants.set w.val { slot := toSlot x.slot } } now.nanos salt.val (toWant x) k.val
  dsimp only at h4 hy
  rw [show (toWant x).slot = toSlot x.slot from rfl]
  generalize Spec.ask C _ now.nanos salt.val (toWant x) k.val = z at h4 hy kp kd ⊢
  generalize x.offers.val[k.val] = o at lt ⊢
  have w3 : w.val < r3.wants.val.length := by rw [← wants_len h4, kp.wants]; simpa using w1
  have hp : (UScalar.cast .Usize o.peer).val < r3.peers.val.length := by rw [cast32, ← peers_len h4, kp.peers]; exact lt
  simp only [e3, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (Pₘ := fun q : core.Relay L H × Option core.time.Duration => q.1 = r3 ∧
    q.2.map (·.nanos) = some ((toWant x).due.getD (Spec.after now.nanos C.timeout))) ?_ ?_
  · have ed : (toWant x).due = y.due.map (·.nanos) := by rw [← kd, ← hy]; rfl
    rw [ed]
    cases y.due with
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, if_true]
      exact spec_bind (saturating_add_spec _ _) fun d hd => (spec_ok _).2 ⟨rfl, by
        rw [after_eq, ← timeout_eq h4] at hd; simp [hd]⟩
    | some d => simp [core.option.Option.is_none]
  rintro ⟨r4, due⟩ ⟨rfl, hdue⟩
  dsimp only at hdue
  have h5 := setWant h4 (alloc.vec.Vec.set_val_eq r4.wants w { y with due, reach := x.reach, asked := x.asked })
  rw [show toWant { y with due, reach := x.reach, asked := x.asked } =
    { z.2 with reach := (toWant x).reach, asked := (toWant x).asked,
               due := some ((toWant x).due.getD (Spec.after now.nanos C.timeout)) } by rw [← hy, ← hdue]; rfl] at h5
  have es : t.step = r4.step.val := by rw [← step_eq h4, kp.step]
  obtain ⟨a, b, ey⟩ : ∃ a b, r4.peers.val[(UScalar.cast .Usize o.peer).val].turned = (a, b) := ⟨_, _, rfl⟩
  simp only [bind_tc_ok, uncurry_apply_pair, idxm _ _ w3, idxm' _ _ w3, idx _ _ hp, idx' _ _ hp, idxm _ _ hp,
    idxm' _ _ hp, ey]
  cases last <;> simp only [Bool.false_eq_true, if_false, if_true, bind_tc_ok, uncurry_apply_pair, spec_ok] <;>
    exact onPeer32 h5 hp _ _ (by rw [peer32 h5 hp]; simp only [toPeer, ey, es])

theorem half_turn_spec (h : Rep LI HI C r s) (fine : Spec.Ok C s) (ha : s.actions.length < 2 ^ 63) (hv : Few s)
    (last : Bool) : core.Relay.half_turn LI HI r now last ⦃ x =>
      toFound x.1 = Spec.scan s last ∧ Rep LI HI C x.2 (Spec.halfTurn C s now.nanos last) ⦄ := by
  unfold core.Relay.half_turn Spec.halfTurn
  refine spec_bind (scan_spec h fine last) fun u hu => ?_
  have first := @Spec.scan_first s last
  rw [← hu] at first ⊢
  have ef : (toFound u).first = u.first.map fun x => (x.1.val, x.2.1.val, x.2.2.val) := rfl
  rw [ef] at first ⊢
  generalize u.first = q at first ⊢
  rcases q with _ | ⟨a, w, k⟩
  · exact (spec_ok _).2 ⟨rfl, h⟩
  · obtain ⟨f1, f2, -⟩ := first rfl
    exact spec_bind (ask_in_turn_spec now h fine ha hv last w k f1 f2) fun x hx => (spec_ok _).2 ⟨rfl, hx⟩

theorem take_turn_spec (h : Rep LI HI C r s) (fine : Spec.Ok C s) (ha : s.actions.length < 2 ^ 62) (hv : Few s) :
    core.Relay.take_turn LI HI r now ⦃ x => Rep LI HI C x (Spec.takeTurn C s now.nanos) ⦄ := by
  unfold core.Relay.take_turn Spec.takeTurn
  obtain ⟨⟨high, r1⟩, e1, t1, h1⟩ := spec_imp_exists (half_turn_spec now h fine (by omega) hv false)
  obtain ⟨-, -, v1, a1⟩ := @halfTurn_frame C s now.nanos false
  have ok1 := ok_halfTurn fine now.nanos false
  dsimp only at t1 h1
  simp only [e1, bind_tc_ok, uncurry_apply_pair, ← t1]
  generalize Spec.halfTurn C s now.nanos false = s1 at *
  obtain ⟨⟨last, r2⟩, e3, t2, h2⟩ := spec_imp_exists (half_turn_spec now h1 ok1 (by omega) (few_of v1 hv) true)
  dsimp only at t2 h2
  simp only [e3, bind_tc_ok, uncurry_apply_pair, ← t2]
  generalize Spec.halfTurn C s1 now.nanos true = s2 at h2 ⊢
  have fin : ∀ o : Option core.time.Duration, Rep LI HI C { r2 with turn := o, goals := (high.met, last.met) }
      { s2 with goals := ((toFound high).met, (toFound last).met), turn := o.map (·.nanos) } :=
    fun o => ⟨h2.fixed, by rw [← h2.state]; rfl⟩
  have more : (do let d ← core.time.Duration.saturating_add now r2.settings.timeout
                  ok ({ r2 with turn := some d, goals := (high.met, last.met) } : core.Relay L H)) ⦃ x => Rep LI HI C x
      { s2 with goals := ((toFound high).met, (toFound last).met), turn := some (Spec.after now.nanos C.timeout) } ⦄ :=
    spec_bind (saturating_add_spec _ _) fun d hd => (spec_ok _).2 (by
      rw [after_eq, ← timeout_eq h2] at hd; rw [← hd]; exact fin (some d))
  rw [show (toFound high).fresh = high.fresh from rfl, show (toFound last).fresh = last.fresh from rfl]
  cases high.fresh <;> cases c : last.fresh <;>
    simp only [c, Bool.false_eq_true, if_true, if_false, bind_tc_ok, uncurry_apply_pair, or_self, or_true, true_or]
  exacts [(spec_ok _).2 (fin none), more, more, more]

end Refine.ChainRelay.Round
