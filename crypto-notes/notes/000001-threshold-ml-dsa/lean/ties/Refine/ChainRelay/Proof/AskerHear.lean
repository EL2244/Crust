import Refine.ChainRelay.Proof.AskerFill
import Refine.ChainRelay.Proof.RoundBasics
/-! Rule 3 in the code: the offers of a validator. -/
namespace Refine.ChainRelay
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_relay Rust Refine.Maps
variable {L H : Type} {LI : layout.Layout L} {HI : ext.Hash H} {C : Spec.Conf} {r : core.Relay L H} {s : Spec.State}
  (now : core.time.Duration)

theorem bytes_ne (a b : Slice U8) : core.cmp.PartialEq.ne.trait_default
    chain_relay.bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes a b = ok (decide (a.val ≠ b.val)) := by
  rw [ne_of_eq _ (bytes_eq a b)]; simp

theorem hear_spec (x : core.Want) (o : core.Offer) (due : core.time.Duration) (hl : x.offers.val.length < Usize.max) :
    core.Want.hear x o due ⦃ y => toWant y = (toWant x).hear (toOffer o) due.nanos ⦄ := by
  unfold core.Want.hear Spec.Want.hear
  simp only [iter_eq, bind_tc_ok]
  refine spec_bind (position_spec _ _ (fun y => decide ((toOffer y).peer = (toOffer o).peer)) _ fun y _ => ?_)
    fun ⟨k, _⟩ hk => ?_
  · exact congrArg (fun b => ok (b, o.peer)) (decide_eq_decide.2 (peer_eq _ _))
  rw [deref_val] at hk
  rw [show (toWant x).offers = x.offers.val.map toOffer from rfl, List.findIdx?_map]
  erw [← hk]
  cases k with
  | none =>
    refine spec_bind (alloc.vec.Vec.push_spec _ _ hl) fun v hv => ?_
    cases e : x.due <;> simp [core.option.Option.is_none, toWant, hv, e]
  | some k =>
    have hk' : k.val < x.offers.val.length := findIdx_lt hk.symm
    have l1 : ∀ y, k.val < (x.offers.set k y).val.length := fun y => by simpa using hk'
    simp only [idx_eq _ _ hk', idx_mut_eq _ _ hk', idx_mut_eq _ _ (l1 _), bind_tc_ok, Std.uncurry_apply_pair, bytes_ne,
      alloc.vec.Vec.set_val_eq, List.getElem_set_self, Option.map_some, decide_eq_true_eq]
    have w : ∀ y : core.Offer, toOffer y = { (if (toOffer x.offers.val[k.val]).digest = (toOffer o).digest
        then toOffer x.offers.val[k.val] else { toOffer o with running := (toOffer x.offers.val[k.val]).running }) with
          fresh := true } → (x.offers.val.set k.val y).map toOffer = (x.offers.val.map toOffer).modify k.val fun old =>
        { (if old.digest = (toOffer o).digest then old else { toOffer o with running := old.running }) with
          fresh := true } := fun y e => map_set _ _ hk' y _ e
    split
    next c =>
      have := w { o with running := x.offers.val[k.val].running, fresh := true } (by rw [if_neg (by exact c)]; rfl)
      cases e : x.due <;> simp [core.option.Option.is_none, toWant, e, Spec.Want.onOffer, ← this]
    next c =>
      have := w { x.offers.val[k.val] with fresh := true } (by rw [if_pos (by exact not_not.1 c)]; rfl)
      cases e : x.due <;> simp [core.option.Option.is_none, toWant, e, Spec.Want.onOffer, ← this]

theorem map_insertIdx {α β : Type} (g : α → β) (l : List α) (i : ℕ) (x : α) :
    (l.insertIdx i x).map g = (l.map g).insertIdx i (g x) := by
  induction l generalizing i with
  | nil => cases i <;> simp
  | cons y l ih => cases i <;> simp [ih]

theorem want_spec [Ext] (h : Rep LI HI C r s) (up : Spec.Rising s) (hs : s.wants.length < 2 ^ 62) (x : wire.Slot) :
    core.Relay.want LI HI r x ⦃ y => y.1.val = (Spec.join s (toSlot x)).1 ∧ Rep LI HI C y.2 (Spec.join s (toSlot x)).2 ∧
      y.1.val < y.2.wants.val.length ⦄ := by
  have mx := h.max
  have hl := h.wants_len
  unfold core.Relay.want Spec.join
  refine spec_bind (wanted_spec h up x) fun o ho => ?_
  rw [← ho]
  cases o with
  | some w => exact (spec_ok _).2 ⟨rfl, h, hl ▸ findIdx_lt ho.symm⟩
  | none =>
    refine spec_bind (place_spec h up x ho.symm) fun k ek => ?_
    have le : s.wants.findIdx ((toSlot x).below ·.slot) ≤ s.wants.length := List.findIdx_le_length
    refine spec_bind (want_new_spec x) fun y hy => ?_
    refine spec_bind (put_spec _ _ y (by omega) (by omega)) fun v hv => (spec_ok _).2 ⟨ek, h.setWants ?_, ?_⟩
    · rw [hv, map_insertIdx, ek, hy, ← h.wants]; rfl
    · simp only [hv]; rw [List.length_insertIdx_of_le_length (by omega)]; omega

theorem awaited_spec [Ext] (h : Rep LI HI C r s) (up : Spec.Rising s) (p : U32) (x : wire.Slot) :
    core.Relay.awaited LI HI r p x ⦃ b => b = Spec.awaited s p.val (toSlot x) ⦄ := by
  unfold core.Relay.awaited Spec.awaited
  refine spec_bind (wanted_spec h up x) fun o ho => ?_
  cases o with
  | none => rw [find_of_none ho.symm]; simp
  | some w =>
    have hw : w.val < r.wants.val.length := by rw [← h.wants_len]; exact findIdx_lt ho.symm
    rw [find_of_findIdx ho.symm]
    simp only [idx_eq _ _ hw, iter_eq, bind_tc_ok]
    refine spec_bind (any_spec' _ _ (fun o => decide ((toOffer o).peer = p.val ∧ (toOffer o).running)) _ fun o _ => ?_)
      fun ⟨b, _⟩ hb => ?_
    · by_cases c : o.peer.val = p.val <;>
        simp [core.Relay.awaited.closure.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool.call_mut, peer_eq, toOffer, c]
    rw [deref_val] at hb
    simp only [h.wants, List.getElem_map, Option.any_some, toWant, List.any_map, Std.uncurry_apply_pair]
    erw [← hb]
    cases b
    · simp only [Bool.false_eq_true, if_false, Bool.false_or]
      refine spec_bind (any_spec' _ _ (fun g => decide (g.1.val = p.val)) _ fun ⟨i, _⟩ _ => ?_)
        fun ⟨b, _⟩ hb => (spec_ok _).2 ?_
      · simp [core.Relay.awaited.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedPairU32DurationBool.call_mut, peer_eq]
      · rw [deref_val] at hb; exact hb
    · exact (spec_ok _).2 rfl

/-- The senders for which the rounds wait have a state. -/
def Gives (s : Spec.State) : Prop := ∀ x ∈ s.wants, ∀ g ∈ x.given, g.1 < s.peers.length

open Round in
theorem marks_spec [Ext] (h : Rep LI HI C r s) (given : alloc.vec.Vec (U32 × core.time.Duration))
    (hg : ∀ g ∈ given.val, g.1.val < s.peers.length) : core.Relay.withdraw_loop LI HI ⟨0#usize, given.len⟩ r given ⦃ x =>
      Rep LI HI C x ((given.val.map fun g => (g.1.val, g.2.nanos)).foldl (fun t g => t.mark g.1 (max s.step 1)) s) ⦄ := by
  unfold core.Relay.withdraw_loop
  refine index_loop _ (fun k (x : core.Relay L H) => Rep LI HI C x
    (((given.val.map fun g => (g.1.val, g.2.nanos)).take k).foldl (fun t g => t.mark g.1 (max s.step 1)) s))
    _ _ _ _ (by simp) h ?_ ?_
  · intro j it it' x hj e hx
    have hj : j.val < given.val.length := by simpa using hj
    have kp := (marks_facts ((given.val.map fun g => (g.1.val, g.2.nanos)).take j.val) (max s.step 1) s).1
    have hp := hg _ (List.getElem_mem hj)
    rw [take_fold _ _ _ (by simpa using hj), List.getElem_map]
    simp only [core.Relay.withdraw_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, idx _ _ hj]
    generalize given.val[j.val] = g at hp ⊢
    obtain ⟨p, d⟩ := g
    simp only [Std.uncurry_apply_pair]
    step with max64 as ⟨m, hm⟩
    step with mark_spec hx p (kp.peers ▸ hp) as ⟨y, hy⟩
    refine ⟨_, rfl, ?_⟩
    rwa [hm, ← step_eq hx, kp.step] at hy
  · intro it it' x e hx
    simp only [core.Relay.withdraw_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at hx⟩

theorem withdraw_spec [Ext] (h : Rep LI HI C r s) (up : Spec.Rising s) (p : U32) (hp : p.val < s.peers.length)
    (gv : Gives s) (x : wire.Slot) :
    core.Relay.withdraw LI HI r p x ⦃ y => Rep LI HI C y (Spec.withdraw s p.val (toSlot x)) ⦄ := by
  have hp' : p.val < r.peers.val.length := by rwa [← h.peers_len]
  have hq : (place p).val < r.peers.val.length := by simpa using hp'
  unfold core.Relay.withdraw Spec.withdraw
  simp only [lift_eq, bind_tc_ok, idx_mut_eq _ _ hq, Std.uncurry_apply_pair]
  refine spec_bind (vec_retain_spec _ _ _ (fun y => decide (toSlot y ≠ toSlot x)) fun y _ => ?_) fun v hv => ?_
  · simp [core.Relay.withdraw.closure.Insts.CoreOpsFunctionFnMutTupleSharedSlotBool.call_mut, 
      ne_of_eq wire.Slot.Insts.CoreCmpPartialEqSlot (slot_eq y x)]
  have h1 := h.onPeer hp' (v := r.peers.set (place p) { r.peers.val[(place p).val] with announced := v }) (by simp; rfl)
    (fun y => { y with announced := y.announced.filter (· ≠ toSlot x) })
    (by rw [h.peer hp']; simp [toPeer, hv, List.filter_map, Function.comp_def])
  refine spec_bind (wanted_spec h1 up x) fun o ho => ?_
  replace ho : o.map (·.val) = s.wanted (toSlot x) := ho
  rw [← ho]
  cases o with
  | none => exact (spec_ok _).2 h1
  | some w =>
    have hw : w.val < r.wants.val.length := by rw [← h.wants_len]; exact findIdx_lt ho.symm
    have l1 : ∀ y, w.val < (r.wants.set w y).val.length := fun y => by simpa using hw
    simp only [idx_mut_eq _ _ hw, bind_tc_ok, Std.uncurry_apply_pair, Option.map_some]
    refine spec_bind (vec_retain_spec _ _ _ (fun o => decide ((toOffer o).peer ≠ p.val)) fun o _ => ?_) fun u hu => ?_
    · exact congrArg (fun b => ok (b, p)) (by by_cases c : o.peer.val = p.val <;> simp [peer_eq, c, toOffer])
    have eu : (s.want w.val).offers.filter (·.peer ≠ p.val) = u.val.map toOffer := by
      rw [h.want hw, hu, toWant, List.filter_map]; rfl
    simp only [idx_eq _ _ (l1 _), bind_tc_ok, alloc.vec.Vec.set_val_eq, List.getElem_set_self, eu]
    refine spec_bind (alloc.vec.Vec.is_empty_spec _ _) fun b hb => ?_
    split
    next c =>
      rw [if_pos (by simpa [hb] using c)]
      refine spec_bind (remove_spec _ _ w (l1 _)) fun ⟨y, v4⟩ ⟨h3, h4⟩ => ?_
      have eg : (s.want w.val).given = y.given.val.map fun g => (g.1.val, g.2.nanos) := by
        dsimp only at h3
        rw [h.want hw, h3]; simp [toWant]
      have h2 := h1.setWants (v := v4) (l := s.wants.eraseIdx w.val) (by
        dsimp only at h4
        rw [h4, map_eraseIdx, h.wants]; simp [List.eraseIdx_set_eq])
      rw [eg]
      refine marks_spec h2 y.given fun g hg => ?_
      have hs : w.val < s.wants.length := by rwa [h.wants_len]
      have := gv _ (List.getElem_mem hs) (g.1.val, g.2.nanos) (by
        rw [← Spec.want_eq (List.getElem?_eq_getElem hs), eg]; exact List.mem_map_of_mem hg)
      simpa [Spec.State.onPeer] using this
    next c =>
      rw [if_neg (by simpa [hb] using c)]
      exact (spec_ok _).2 (h1.onWant hw (by simp; rfl) _ (by rw [h1.want hw]; rfl))

theorem withdraw_peers (p : ℕ) (x : Spec.Slot) : (Spec.withdraw s p x).peers.length = s.peers.length := by
  simpa [Spec.State.onPeer] using congrArg List.length (Spec.withdraw_parts s p x).2.2.2.1
theorem Gives.heard (ok : Spec.Ok C s) (w p due : ℕ) (o : Spec.Offer) (f : Spec.Peer → Spec.Peer) :
    Gives ((s.onWant w (·.hear o due)).onPeer p f) := by
  intro y hy g hg
  have old : ∀ z ∈ s.wants, g ∈ z.given → g.1 < s.peers.length := fun z hz c =>
    ((ok.wants z hz).2.2.2.2.2.1 g c).trans_le ok.peers.1
  show g.1 < (s.peers.modify p f).length
  rw [List.length_modify]
  rcases Spec.of_mem_modify hy with c | ⟨z, hz, rfl⟩
  · exact old y c hg
  · exact old z (List.mem_of_getElem? hz) (by unfold Spec.Want.hear at hg; split at hg <;> exact hg)
theorem Gives.withdraw (h : Gives s) (p : ℕ) (x : Spec.Slot) : Gives (Spec.withdraw s p x) := by
  intro y hy g hg
  rw [withdraw_peers]
  rcases (Spec.withdraw_parts s p x).2.2.2.2 with ⟨-, e⟩ | ⟨a, u, b, e1, -, ⟨-, e⟩ | ⟨-, e⟩⟩ <;> rw [e] at hy
  · exact h y hy g hg
  · exact h y (by simp [e1] at hy ⊢; tauto) g hg
  · simp only [List.mem_append, List.mem_cons] at hy
    rcases hy with hy | rfl | hy
    exacts [h y (by simp [e1, hy]) g hg, h u (by simp [e1]) g hg, h y (by simp [e1, hy]) g hg]

/-- A loop that withdraws the first n slots of a list. -/
theorem withdraw_loop [Ext] (p : U32) (l : alloc.vec.Vec wire.Slot) (n : Usize) (hn : n.val ≤ l.val.length)
    (body : Span × core.Relay L H → Result (ControlFlow (Span × core.Relay L H) (core.Relay L H)))
    (hb : ∀ it x, body (it, x) = core.Relay.trim_loop1.body LI HI p l it x)
    (h : Rep LI HI C r s) (up : Spec.Rising s) (hp : p.val < s.peers.length) (gv : Gives s) : loop body (⟨0#usize, n⟩, r) ⦃ y =>
      Rep LI HI C y (((l.val.map toSlot).take n.val).foldl (Spec.withdraw · p.val) s) ∧
      p.val < (((l.val.map toSlot).take n.val).foldl (Spec.withdraw · p.val) s).peers.length ∧
      Spec.Rising (((l.val.map toSlot).take n.val).foldl (Spec.withdraw · p.val) s) ∧
      Gives (((l.val.map toSlot).take n.val).foldl (Spec.withdraw · p.val) s) ⦄ := by
  refine index_loop _ (fun k y => Rep LI HI C y (((l.val.map toSlot).take k).foldl (Spec.withdraw · p.val) s) ∧
    p.val < (((l.val.map toSlot).take k).foldl (Spec.withdraw · p.val) s).peers.length ∧
    Spec.Rising (((l.val.map toSlot).take k).foldl (Spec.withdraw · p.val) s) ∧
    Gives (((l.val.map toSlot).take k).foldl (Spec.withdraw · p.val) s)) _ _ _ _ (by simp) ⟨h, hp, up, gv⟩ ?_ ?_
  · intro i it it' y hi e ⟨a, b, c, d⟩
    have hi : i.val < l.val.length := by omega
    rw [List.take_succ_eq_append_getElem (by simpa using hi), List.foldl_append, hb]
    simp only [core.Relay.trim_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, idx_eq _ _ hi, List.getElem_map,
      List.foldl_cons, List.foldl_nil]
    exact spec_bind (withdraw_spec a c p b d _) fun z hz => (spec_ok _).2
      ⟨_, rfl, hz, by rwa [withdraw_peers], c.withdraw _ _, d.withdraw _ _⟩
  · intro it it' y e a
    rw [hb]
    simp only [core.Relay.trim_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, a⟩

theorem trim_spec [Ext] (h : Rep LI HI C r s) (up : Spec.Rising s) (p : U32) (hp : p.val < s.peers.length)
    (gv : Gives s) :
    core.Relay.trim LI HI r p ⦃ y => Rep LI HI C y (Spec.trim C s p.val) ⦄ := by
  have hp' : p.val < r.peers.val.length := by rwa [← h.peers_len]
  have hq : (place p).val < r.peers.val.length := by simpa using hp'
  have ea : (s.peer p.val).announced = r.peers.val[(place p).val].announced.val.map toSlot := by
    rw [h.peer hp']; simp [toPeer]
  unfold core.Relay.trim Spec.trim
  simp only [lift_eq, bind_tc_ok, idx_eq _ _ hq, ea, List.length_map]
  have es := sub_usize r.peers.val[(place p).val].announced.len r.settings.announced
  rw [vec_len_val, ← h.most] at es
  rw [← es]
  generalize core.num.Usize.saturating_sub _ _ = spare at es
  refine spec_bind (Pₘ := fun x =>
    x.1.val.map toSlot = ((r.peers.val[(place p).val].announced.val.map toSlot).take spare.val).filter (Spec.awaited s p.val) ∧
    x.2.val.map toSlot = ((r.peers.val[(place p).val].announced.val.map toSlot).take spare.val).filter (!Spec.awaited s p.val ·))
    ?_ fun ⟨asked, idle⟩ ⟨e1, e2⟩ => ?_
  · unfold core.Relay.trim_loop0
    refine index_loop _ (fun k x => x.1.val.length ≤ k ∧ x.2.val.length ≤ k ∧
      x.1.val.map toSlot = ((r.peers.val[(place p).val].announced.val.map toSlot).take k).filter (Spec.awaited s p.val) ∧
      x.2.val.map toSlot = ((r.peers.val[(place p).val].announced.val.map toSlot).take k).filter (!Spec.awaited s p.val ·))
      _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' ⟨a, b⟩ hi e ⟨a1, a2, a3, a4⟩
      dsimp only at a1 a2 a3 a4
      have hi' : i.val < r.peers.val[(place p).val].announced.val.length := by omega
      have := r.peers.val[(place p).val].announced.property
      rw [List.take_succ_eq_append_getElem (by simpa using hi'), List.filter_append, List.filter_append, ← a3, ← a4]
      simp only [core.Relay.trim_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, lift_eq, idx_eq _ _ hq, idx_eq _ _ hi',
        List.getElem_map]
      generalize r.peers.val[(place p).val].announced.val[i.val] = x
      refine spec_bind (awaited_spec h up p _) fun c hc => ?_
      cases c
      · exact spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun v hv => (spec_ok _).2
          ⟨_, rfl, by dsimp only; omega, by simp [hv]; omega, by simp [← hc], by simp [← hc, hv]⟩
      · exact spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun v hv => (spec_ok _).2
          ⟨_, rfl, by simp [hv]; omega, by dsimp only; omega, by simp [← hc, hv], by simp [← hc]⟩
    · intro it it' ⟨a, b⟩ e ⟨_, _, a3⟩
      simp only [core.Relay.trim_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, a3⟩
  dsimp only at e1 e2
  rw [← e1, ← e2, List.foldl_append]
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (withdraw_loop p idle idle.len (by simp) _ (fun _ _ => rfl) h up hp gv) fun r1 ⟨h1, p1, up1, g1⟩ => ?_
  rw [List.take_of_length_le (by simp)] at h1 p1 up1 g1
  have es2 := sub_usize asked.len r1.settings.announced
  rw [vec_len_val, ← h1.most] at es2
  refine spec_mono (withdraw_loop p asked _ (by omega) _ (fun _ _ => rfl) h1 up1 p1 g1) fun y hy => ?_
  rw [es2] at hy
  simpa using hy.1

end Refine.ChainRelay
