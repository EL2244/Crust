import Refine.ChainRelay.Proof.RoundPursue
/-! Rule 4 in the code: slots that wait for a finalization. -/
namespace Refine.ChainRelay.Round
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_relay Rust Refine.Maps
variable {L H : Type} {LI : layout.Layout L} {HI : ext.Hash H} {C : Spec.Conf} {r : core.Relay L H} {s : Spec.State}
  (now : core.time.Duration)

theorem live_eq (o : core.Offer) (d : core.time.Duration) :
    core.Offer.live o now d = ok ((toOffer o).live now.nanos d.nanos) := by
  unfold core.Offer.live Spec.Offer.live toOffer
  cases o.open with
  | none => simp
  | some t =>
    cases o.fresh
    · simp only [Bool.false_eq_true, if_false, time_lt, core.time.Duration.saturating_add, bind_tc_ok, false_or,
        Option.map_some, Option.any_some, Bool.decide_eq_true]
      rfl
    · simp

theorem real_eq (h : Rep LI HI C r s) (x : core.Want) :
    core.Relay.real LI HI r now x = ok (Spec.real C now.nanos (toWant x)) := by
  suffices core.Relay.real LI HI r now x ⦃ b => b = Spec.real C now.nanos (toWant x) ⦄ by
    obtain ⟨b, e, rfl⟩ := spec_imp_exists this; exact e
  unfold core.Relay.real
  simp only [iter_eq, bind_tc_ok]
  erw [filter_eq, bind_tc_ok]
  have c := count_spec (core.Relay.real.closure.Insts.CoreOpsFunctionFnMutTupleSharedSharedOfferBool LI HI)
    (now, r.settings.keep) (fun o => (toOffer o).live now.nanos C.keep) (alloc.vec.Vec.deref x.offers) fun o _ => by
      show core.Relay.real.closure.Insts.CoreOpsFunctionFnMutTupleSharedSharedOfferBool.call_mut LI HI
        (now, r.settings.keep) o = _
      simp only [core.Relay.real.closure.Insts.CoreOpsFunctionFnMutTupleSharedSharedOfferBool.call_mut, Std.uncurry,
        live_eq, bind_tc_ok, keep_eq h]
  step with c as ⟨n, hn⟩
  step with faults_spec h as ⟨f, hf⟩
  rw [Spec.real, ← hf, toWant, List.countP_map, ← deref_val]
  exact decide_eq_decide.2 (by show f.val < n.val ↔ _; rw [hn]; rfl)

theorem better_spec (h : Rep LI HI C r s) (w : Usize) (hw : w.val < s.wants.length) :
    core.Relay.better LI HI r now w ⦃ o => o.map (·.val) = Spec.better C s now.nanos w.val ⦄ := by
  have hw' : w.val < r.wants.val.length := by rwa [← wants_len h]
  have := r.wants.property
  unfold core.Relay.better core.Relay.better_loop
  simp only [idx _ _ hw', bind_tc_ok]
  step as ⟨a, ha⟩
  refine index_loop _ (fun k (o : Option Usize) => w.val < k ∧ o.map (·.val) = ((List.range k).filter fun v =>
    w.val < v ∧ (s.want v).slot.covers (s.want w.val).slot ∧
      ((s.want v).given ≠ [] ∨ Spec.real C now.nanos (s.want v))).getLast?) _ _ _ _ (by simp; omega)
    ⟨by omega, ?_⟩ ?_ ?_
  · rw [List.filter_eq_nil_iff.2 fun v hv => by simp at hv ⊢; omega]; rfl
  · rintro v it it' o hv e ⟨h1, h2⟩
    have hv : v.val < r.wants.val.length := by simpa using hv
    simp only [core.Relay.better_loop.body, e, bind_tc_ok, uncurry_apply_pair, idx _ _ hv, covers_eq,
      alloc.vec.Vec.is_empty, real_eq now h]
    rw [List.range_succ, List.filter_append, List.filter_singleton, h.want hv]
    rw [h.want hw'] at h2 ⊢
    generalize r.wants.val[v.val] = y
    have g : (toWant y).given = [] ↔ y.given.val.isEmpty := by simp [toWant]
    have e1 : (toWant y).slot = toSlot y.slot := rfl
    have e2 : (toWant r.wants.val[w.val]).slot = toSlot r.wants.val[w.val].slot := rfl
    simp only [e1, e2, ne_eq, g] at h2 ⊢
    split
    · split
      · split <;> exact (spec_ok _).2 ⟨_, rfl, by omega, by simp [*]⟩
      · exact (spec_ok _).2 ⟨_, rfl, by omega, by simp [*]⟩
    · exact (spec_ok _).2 ⟨_, rfl, by omega, by simp [*]⟩
  · rintro it it' o e ⟨-, h2⟩
    simp only [core.Relay.better_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rw [h2, Spec.better, wants_len h]; simp⟩

theorem better_lt {t w v : ℕ} (e : Spec.better C s t w = some v) : v < s.wants.length := by
  simpa using (List.mem_filter.1 (List.mem_of_getLast? e)).1

theorem due_spec (h : Rep LI HI C r s) : core.Relay.due LI HI r now ⦃ x => nats x.val = Spec.due s now.nanos ⦄ := by
  have := r.wants.property
  unfold core.Relay.due core.Relay.due_loop
  refine index_loop _ (fun k (x : alloc.vec.Vec Usize) =>
    nats x.val = (List.range k).filter fun w => (s.want w).due.any (· ≤ now.nanos)) _ _ _ _ (by simp) rfl ?_ ?_
  · intro w it it' x hw e hx
    have hw : w.val < r.wants.val.length := by simpa using hw
    have hl : x.val.length ≤ w.val := by
      have := congrArg List.length hx
      rw [nats, List.length_map] at this
      exact this ▸ (List.length_filter_le ..).trans (by simp)
    have d : core.Want.is_due r.wants.val[w.val] now = ok ((s.want w.val).due.any (· ≤ now.nanos)) := by
      rw [h.want hw, core.Want.is_due, toWant]
      cases r.wants.val[w.val].due <;> simp [time_le]
    simp only [core.Relay.due_loop.body, e, bind_tc_ok, uncurry_apply_pair, idx _ _ hw, d]
    rw [List.range_succ, List.filter_append, List.filter_singleton, ← hx]
    split
    · step as ⟨y, hy⟩
      exact ⟨_, rfl, by simp [*, nats]⟩
    · exact (spec_ok _).2 ⟨_, rfl, by simp [*]⟩
  · intro it it' x e hx
    simp only [core.Relay.due_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rw [hx, Spec.due, wants_len h]; simp⟩

theorem due_facts (s : Spec.State) (t : ℕ) :
    (Spec.due s t).length ≤ s.wants.length ∧ ∀ w ∈ Spec.due s t, w < s.wants.length :=
  ⟨(List.length_filter_le ..).trans (by simp), fun w hw => by simpa using (List.mem_filter.1 hw).1⟩

/-- The end of park: the round is closed, and the slot waits. -/
theorem wait_spec (h : Rep LI HI C r s) (fine : Spec.Ok C s) (w v : Usize) (hw : w.val < s.wants.length)
    (hv : v.val < s.wants.length) :
    (do let y ← r.wants.index_usize v
        let r1 ← core.Relay.close LI HI r now w
        let (z, back) ← r1.wants.index_mut_usize w
        Result.ok (true, { r1 with wants := back { z with parked := some y.reach } })) ⦃ x => x.1 = true ∧
      Rep LI HI C x.2 ((Spec.close C s now.nanos w.val).onWant w.val fun y => { y with parked := some (s.want v.val).reach }) ⦄ := by
  have hv' : v.val < r.wants.val.length := by rwa [← wants_len h]
  rw [idx' _ _ hv', bind_tc_ok]
  step with close_spec now h fine w hw as ⟨r1, h1⟩
  have hw' : w.val < r1.wants.val.length := by rw [← wants_len h1, (close_facts ..).1]; exact hw
  simp only [idxm' _ _ hw', bind_tc_ok, uncurry_apply_pair, spec_ok, true_and]
  exact h1.onWant hw' (alloc.vec.Vec.set_val_eq ..) _ (by rw [h1.want hw', h.want hv']; rfl)

theorem park_spec (h : Rep LI HI C r s) (fine : Spec.Ok C s) (w : Usize) (hw : w.val < s.wants.length) :
    core.Relay.park LI HI r now w ⦃ x => x.1 = (Spec.park C s now.nanos w.val).1 ∧
      Rep LI HI C x.2 (Spec.park C s now.nanos w.val).2 ⦄ := by
  have hw' : w.val < r.wants.val.length := by rwa [← wants_len h]
  unfold core.Relay.park Spec.park
  step with better_spec now h w hw as ⟨o, ho⟩
  rw [← ho]
  cases o with
  | none => exact (spec_ok _).2 ⟨rfl, h⟩
  | some v =>
    have hv := better_lt ho.symm
    have hv' : v.val < r.wants.val.length := by rwa [← wants_len h]
    have v2 : ∀ z, v.val < (r.wants.set v z).val.length := fun z => by simpa using hv'
    have plain := wait_spec now h fine w v hw hv
    have ew := h.want hw'
    have ev := h.want hv'
    simp only [Option.map_some]
    simp only [idx' _ _ hw', idx' _ _ hv', idxm' _ _ hv', idxm' _ _ (v2 _), bind_tc_ok, uncurry_apply_pair, real_eq now h,
      alloc.vec.Vec.is_empty, ← ew, set_set, get_set] at plain ⊢
    have gw : (s.want w.val).given = [] ↔ r.wants.val[w.val].given.val.isEmpty := by simp [ew, toWant]
    have gv : (s.want v.val).given = [] ↔ r.wants.val[v.val].given.val.isEmpty := by simp [ev, toWant]
    have rw' : (s.want w.val).reach = r.wants.val[w.val].reach.val := by rw [ew]; rfl
    have rv : (s.want v.val).reach = r.wants.val[v.val].reach.val := by rw [ev]; rfl
    obtain ⟨handed, eh, hh⟩ : ∃ x : Usize, (if r.wants.val[w.val].given.val.isEmpty then Result.ok r.wants.val[w.val].reach
        else Result.ok 0#usize) = Result.ok x ∧ (if (s.want w.val).given = [] then (s.want w.val).reach else 0) = x.val := by
      simp only [gw, rw']; split <;> exact ⟨_, rfl, rfl⟩
    simp only [eh, hh, bind_tc_ok, gv]
    split
    · split
      · rename_i c1 c2
        simp only [c1, c2, not_true, false_and, and_false, if_false, true_and]
        by_cases c : r.wants.val[v.val].reach ≤ handed
        · have c' : (s.want v.val).reach ≤ handed.val := rv ▸ c
          simp only [c, c', if_true, bind_tc_ok]
          have h1 := h.onWant hv' (alloc.vec.Vec.set_val_eq r.wants v
            { r.wants.val[v.val] with reach := handed, due := some now }) (fun y => { y with reach := handed.val, due := some now.nanos })
            (by rw [ev]; rfl)
          have len : (s.onWant v.val fun y => { y with reach := handed.val, due := some now.nanos }).wants.length =
            s.wants.length := by simp [Spec.State.onWant]
          refine wait_spec now h1 ?_ w v (len ▸ hw) (len ▸ hv)
          exact { fine with wants := Spec.forall_modify fine.wants fun _ _ hx => hx }
        · have c' : ¬(s.want v.val).reach ≤ handed.val := rv ▸ c
          simp only [c, c', if_false, bind_tc_ok, idx' _ _ hv']
          exact plain
      · rename_i c1 c2
        simp only [c1, c2, Bool.false_eq_true, not_false_eq_true, true_and, false_and, if_false, rw']
        by_cases c : r.wants.val[w.val].reach > 0#usize
        · have c' : 0 < r.wants.val[w.val].reach.val := c
          simp only [c, c', if_true]; exact (spec_ok _).2 ⟨rfl, h⟩
        · have c' : ¬0 < r.wants.val[w.val].reach.val := c
          simp only [c, c', if_false]; exact plain
    · rename_i c1
      simp only [c1, Bool.false_eq_true, false_and, if_false]; exact plain

theorem park_facts (C : Spec.Conf) (s : Spec.State) (t w : ℕ) :
    (Spec.park C s t w).2.wants.length = s.wants.length ∧ (Spec.park C s t w).2.waiting = s.waiting ∧
    (Spec.park C s t w).2.peers.map (·.votes.length) = s.peers.map (·.votes.length) ∧
    (Spec.park C s t w).2.actions = s.actions := by
  unfold Spec.park
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  rename_i v _
  dsimp only
  generalize (if (s.want w).given = [] then (s.want w).reach else 0) = handed
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  dsimp only
  split
  · obtain ⟨a, b⟩ := close_facts C (s.onWant v fun y => { y with reach := handed, due := some t }) t w
    exact ⟨by simpa [Spec.State.onWant] using a, b⟩
  · obtain ⟨a, b⟩ := close_facts C s t w
    exact ⟨by simpa [Spec.State.onWant] using a, b⟩

end Refine.ChainRelay.Round
