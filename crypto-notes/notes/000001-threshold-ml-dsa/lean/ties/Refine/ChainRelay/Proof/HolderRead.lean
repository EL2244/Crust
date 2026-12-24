import Refine.ChainRelay.Proof.HolderHeld
/-! The calls that start a relay or read it. -/
namespace Refine.ChainRelay
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_relay Rust Refine.Maps
variable {L H : Type} {LI : layout.Layout L} {HI : ext.Hash H} {C : Spec.Conf} {r : core.Relay L H} {s : Spec.State}
  (now : core.time.Duration)

theorem counts_default : core.Counts.Insts.CoreDefaultDefault.default ⦃ c => toCounts c = {} ⦄ := (spec_ok _).2 rfl

theorem new_spec {settings l epoch n me payload seed} (h : Fixed LI HI C settings l epoch n me payload seed) :
    core.Relay.new LI HI settings l epoch n me payload seed ⦃ r => Rep LI HI C r (Spec.start C) ⦄ := by
  have hn := h.fits.n
  have hs := h.fits.size
  have en := h.n
  have := usize_max h.words
  unfold core.Relay.new core.Relay.new_loop
  step
  have hsize := h.hash.size
  step with hsize as ⟨i, hi⟩
  step
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec core.PeerState) => v.val.map (toPeer C) = List.replicate k {})
    (fun v => v.val.map (toPeer C) = List.replicate n.val {}) _ _ _ (by simp) (by simp) ?_ ?_) fun v hv => ?_
  · intro i it it' v hi e hv
    have hi : i.val < n.val := hi
    have lv : v.val.length = i.val := by simpa using congrArg List.length hv
    simp only [core.Relay.new_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step with peer_new_spec h.words C as ⟨y, hy⟩
    step as ⟨v', hv'⟩
    exact ⟨_, rfl, by rw [hv', List.map_append, hv, List.replicate_succ', ← hy]; rfl⟩
  · intro it it' v e hv
    simp only [core.Relay.new_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩
  step with counts_default as ⟨c, hc⟩
  step as ⟨d, hd⟩
  exact ⟨h, by simp [toState, Spec.start, hv, hc, hd, en]⟩

theorem take_spec (h : Rep LI HI C r s) : core.Relay.take LI HI r ⦃ x =>
    x.1.val.map toAction = s.actions ∧ Rep LI HI C x.2 { s with actions := [] } ⦄ := by
  simp only [core.Relay.take, core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok,
    uncurry_apply_pair, spec_ok]
  exact ⟨h.actions.symm, h.fixed, by rw [← h.state]; simp [toState]⟩

theorem take_counts_spec (h : Rep LI HI C r s) : core.Relay.take_counts LI HI r ⦃ x =>
    toCounts x.1 = s.counts ∧ Rep LI HI C x.2 { s with counts := {} } ⦄ := by
  simp only [core.Relay.take_counts, core.mem.take, core.Counts.Insts.CoreDefaultDefault.default, bind_tc_ok,
    uncurry_apply_pair, spec_ok]
  exact ⟨by rw [← h.state]; rfl, h.fixed, by rw [← h.state]; rfl⟩

theorem sooner_spec (a : Option core.time.Duration) (b : core.time.Duration) (l : List ℕ) (e : a.map (·.nanos) = l.min?) :
    core.sooner a b ⦃ x => x.map (·.nanos) = (l ++ [b.nanos]).min? ⦄ := by
  unfold core.sooner
  rcases a with _ | a
  · simp [List.min?_eq_none_iff.1 e.symm]
  · dsimp only
    step as ⟨d, hd⟩
    rcases l with _ | ⟨x, l⟩
    · cases e
    · rw [List.min?_cons', Option.map_some, Option.some.injEq] at e
      rw [List.cons_append, List.min?_cons', List.foldl_append, ← e, Option.map_some, hd]; rfl

theorem wake_spec (h : Rep LI HI C r s) : core.Relay.wake LI HI r ⦃ x => x.map (·.nanos) = Spec.wake s ⦄ := by
  rw [← h.state]
  unfold core.Relay.wake core.Relay.wake_loop0 core.Relay.wake_loop1 Spec.wake
  simp only [toState]
  generalize hl : (r.replay.map (·.nanos)).toList ++ (r.turn.map (·.nanos)).toList = l
  refine spec_bind (Pₘ := fun x : Option core.time.Duration => x.map (·.nanos) = l.min?) ?_ fun x₀ h₀ => ?_
  · rw [← hl]
    cases r.turn with
    | none => cases r.replay <;> simp
    | some t => exact sooner_spec _ t _ (by cases r.replay <;> simp)
  refine spec_bind (index_loop _ (fun k (x : Option core.time.Duration) => x.map (·.nanos) =
      (l ++ ((r.wants.val.take k).map toWant).filterMap (·.due)).min?)
    (fun x => x.map (·.nanos) = (l ++ (r.wants.val.map toWant).filterMap (·.due)).min?) _ _ _ (by simp)
    (by simpa using h₀) ?_ ?_) fun x hx => ?_
  · intro i it it' x hi e hx
    have hi : i.val < r.wants.val.length := by simpa using hi
    simp only [core.Relay.wake_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨w, hw⟩
    rw [List.take_succ_eq_append_getElem hi, List.map_append, List.filterMap_append, ← hw, ← List.append_assoc]
    rcases e' : w.due with _ | d
    · exact (spec_ok _).2 ⟨_, rfl, by simpa [toWant, e'] using hx⟩
    · dsimp only
      step with sooner_spec x d _ hx as ⟨y, hy⟩
      exact ⟨_, rfl, by rw [hy]; simp [toWant, e']⟩
  · intro it it' x e hx
    simp only [core.Relay.wake_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hx⟩
  generalize l ++ (r.wants.val.map toWant).filterMap (·.due) = l' at hx ⊢
  refine index_loop _ (fun k (x : Option core.time.Duration) => x.map (·.nanos) =
      (l' ++ ((r.waiting.val.take k).map toWaiting).map fun x => max x.ready r.free_at.nanos).min?) _ _ _ _ (by simp)
    (by simpa using hx) ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < r.waiting.val.length := by simpa using hi
    simp only [core.Relay.wake_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨w, hw⟩
    step as ⟨d, hd⟩
    step with sooner_spec x d _ hx as ⟨y, hy⟩
    refine ⟨_, rfl, ?_⟩
    rw [hy, List.take_succ_eq_append_getElem hi, List.map_append, List.map_append, ← hw, ← List.append_assoc, hd]
    rfl
  · intro it it' x e hx
    simp only [core.Relay.wake_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hx⟩

/-- A loop that adds g of each item of l to a counter. -/
theorem sum_loop {α : Type} (l : List α) (g : α → ℕ) (n : Usize) (hn : n.val = l.length)
    (body : Span × Usize → Result (ControlFlow (Span × Usize) Usize)) (a : Usize) (t : ℕ) (ha : a.val = min t Spec.top)
    (hs : ∀ (i : Usize) (hi : i.val < l.length) it it' (x : Usize), nextOf it = ok (some i, it') →
      ∀ u, x.val = min u Spec.top → body (it, x) ⦃ y => ∃ x', y = .cont (it', x') ∧ x'.val = min (u + g l[i.val]) Spec.top ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ y => y = .done x ⦄) :
    loop body (⟨0#usize, n⟩, a) ⦃ x => x.val = min (t + (l.map g).sum) Spec.top ⦄ := by
  refine index_loop _ (fun k (x : Usize) => x.val = min (t + ((l.take k).map g).sum) Spec.top) _ _ _ _ (by simp)
    (by simpa using ha) ?_ ?_
  · intro i it it' x hi e hx
    refine spec_mono (hs i (hn ▸ hi) it it' x e _ hx) ?_
    rintro _ ⟨x', rfl, h⟩
    refine ⟨x', rfl, ?_⟩
    rw [h, List.take_succ_eq_append_getElem (hn ▸ hi), List.map_append, List.sum_append]
    simp [Nat.add_assoc]
  · intro it it' x e hx
    refine spec_mono (hd it it' x e) ?_
    rintro _ rfl
    exact ⟨x, rfl, by rwa [hn, List.take_length] at hx⟩
theorem plus_min (u b : ℕ) : Spec.plus (min u Spec.top) b = min (u + b) Spec.top := by unfold Spec.plus; omega
theorem sum_flatMap {α : Type} (l : List α) (g : α → List ℕ) : (l.flatMap g).sum = (l.map fun x => (g x).sum).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

theorem stored_spec (h : Rep LI HI C r s) : core.Relay.stored LI HI r ⦃ x => x.val = Spec.stored s ⦄ := by
  have hw := h.fixed.words
  rw [Spec.stored, h.kept, h.peers, h.wants, sum_flatMap, sum_flatMap]
  simp only [List.map_map]
  unfold core.Relay.stored core.Relay.stored_loop0 core.Relay.stored_loop1 core.Relay.stored_loop2
  refine spec_bind (sum_loop r.kept.val ((·.held) ∘ toKept) _ (by simp) _ _ 0 (by simp) ?_ ?_) fun a ha => ?_
  · intro i hi it it' x e u hx
    simp only [core.Relay.stored_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨k, hk⟩
    exact ⟨_, rfl, by rw [sat_usize hw, hx, plus_min, hk]; rfl⟩
  · intro it it' x e; simp [core.Relay.stored_loop0.body, e]
  rw [Nat.zero_add] at ha
  refine spec_bind (sum_loop r.peers.val ((fun y => (y.votes.map (·.message.length)).sum) ∘ toPeer C) _ (by simp) _ _ _ ha
    ?_ ?_) fun b hb => ?_
  · intro i hi it it' x e u hx
    simp only [core.Relay.stored_loop1.body, core.Relay.stored_loop1_loop0, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨y, hy⟩
    refine spec_bind (sum_loop y.votes.val (·.message.val.length) _ (by simp) _ _ _ hx ?_ ?_) fun z hz => (spec_ok _).2 ?_
    · intro k hk it it' x e u hx
      simp only [core.Relay.stored_loop1_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
      step as ⟨y', hy'⟩
      rw [← hy] at hy'; subst hy'
      step as ⟨v, hv⟩
      step as ⟨n, hn⟩
      exact ⟨_, rfl, by rw [sat_usize hw, hx, plus_min, hn, hv]⟩
    · intro it it' x e; simp [core.Relay.stored_loop1_loop0.body, e]
    · exact ⟨_, rfl, by rw [hz, ← hy]; simp [toPeer, toVote, Function.comp_def]⟩
  · intro it it' x e; simp [core.Relay.stored_loop1.body, e]
  refine sum_loop r.wants.val ((fun y => (y.offers.map fun o => o.subject.length + o.frame.length).sum) ∘ toWant)
    r.wants.len (by simp) _ _ _ hb ?_ ?_
  · intro i hi it it' x e u hx
    simp only [core.Relay.stored_loop2.body, core.Relay.stored_loop2_loop0, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨y, hy⟩
    refine spec_bind (sum_loop y.offers.val (fun o => o.subject.val.length + o.frame.val.length) _ (by simp) _ _ _ hx
      ?_ ?_) fun z hz => (spec_ok _).2 ?_
    · intro k hk it it' x e u hx
      simp only [core.Relay.stored_loop2_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
      step as ⟨y', hy'⟩
      rw [← hy] at hy'; subst hy'
      step as ⟨v, hv⟩
      step as ⟨n, hn⟩
      step as ⟨n', hn'⟩
      exact ⟨_, rfl, by rw [sat_usize hw, sat_usize hw, hx, plus_min, plus_min, hn, hn', hv, Nat.add_assoc]⟩
    · intro it it' x e; simp [core.Relay.stored_loop2_loop0.body, e]
    · exact ⟨_, rfl, by rw [hz, ← hy]; simp [toWant, toOffer, Function.comp_def]⟩
  · intro it it' x e; simp [core.Relay.stored_loop2.body, e]

end Refine.ChainRelay
