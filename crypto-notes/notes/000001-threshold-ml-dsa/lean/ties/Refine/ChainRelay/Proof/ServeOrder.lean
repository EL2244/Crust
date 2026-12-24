import Refine.ChainRelay.Proof.ServeBasics
/-! The order of waiting asks: the lowest of a peer, and the next to be answered. -/
namespace Refine.ChainRelay
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_relay Rust Refine.Maps
variable {L H : Type} {LI : layout.Layout L} {HI : ext.Hash H} {C : Spec.Conf} {r : core.Relay L H} {s : Spec.State}
  (now : core.time.Duration)

theorem least_range {b : ℕ → ℕ → Bool} {q : ℕ → Bool} (i : ℕ) :
    Spec.least b ((List.range (i + 1)).filter q) = if q i then
      (match Spec.least b ((List.range i).filter q) with
        | some y => if b i y then some i else some y
        | none => some i) else Spec.least b ((List.range i).filter q) := by
  rw [List.range_succ, List.filter_append]
  by_cases h : q i <;> simp [h, Spec.least, List.foldl_append]
  split <;> simp [*]
theorem least_mem {α : Type} {b : α → α → Bool} {l : List α} {x : α} (h : Spec.least b l = some x) : x ∈ l := by
  induction l using List.reverseRecOn generalizing x with
  | nil => simp [Spec.least] at h
  | append_singleton l a ih =>
    simp only [Spec.least, List.foldl_append, List.foldl_cons, List.foldl_nil] at h ih
    split at h
    · next y hy => split at h <;> cases h <;> simp [ih hy]
    · cases h; simp

theorem cycle_of_spec (h : Rep LI HI C r s) (p : U32) (hp : p.val < s.peers.length) :
    core.Relay.cycle_of LI HI r p ⦃ x => x.val = Spec.cycleOf C s p.val ⦄ := by
  rw [h.peers_len] at hp
  have hp' : (place p).val < r.peers.val.length := by simpa using hp
  have e : (if place p < r.n then ok r.cycle else ok r.outer : Result U64) =
      ok (if place p < r.n then r.cycle else r.outer) := by split <;> rfl
  simp only [core.Relay.cycle_of, lift_eq, bind_tc_ok, e, idx_eq _ _ hp']
  refine spec_mono (max_u64 _ _) fun x hx => ?_
  rw [hx, Spec.cycleOf, h.peer hp, h.n, h.cycle, h.outer]
  simp only [place_val, toPeer, UScalar.lt_equiv]
  split <;> rfl

theorem ahead_spec (h : Rep LI HI C r s) (ok : Spec.Ok C s) (i j : Usize) (hi : i.val < s.waiting.length)
    (hj : j.val < s.waiting.length) : core.Relay.ahead LI HI r i j ⦃ b =>
      b = decide (Spec.turn C s (s.ask i.val) < Spec.turn C s (s.ask j.val)) ⦄ := by
  have mem : ∀ k, k < s.waiting.length → (s.ask k).peer < s.peers.length := fun k hk =>
    (ok.waiting _ (by simp [Spec.State.ask, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk])).1
  have pi := mem _ hi
  have pj := mem _ hj
  rw [h.waiting_len] at hi hj
  rw [h.ask hi] at pi ⊢
  rw [h.ask hj] at pj ⊢
  simp only [core.Relay.ahead, idx_eq _ _ hi, idx_eq _ _ hj, lift_eq, bind_tc_ok]
  refine spec_bind (cycle_of_spec h _ pi) fun a ha => spec_bind (cycle_of_spec h _ pj) fun b hb => ?_
  refine spec_mono (Array.Insts.CoreCmpPartialOrdArray.lt_spec _ _ _ _ (listCmp_eq _ (fun x y => PCmp.cmp x y) _ _))
    fun c hc => ?_
  have f : ∀ p : U32, (core.convert.num.FromU64Bool.from (decide (place p ≥ r.n))).val =
      if p.val < r.n.val then 0 else 1 := fun p => by
    by_cases c : p.val < r.n.val
    · simp [core.convert.num.FromU64Bool.from, c, Nat.not_le.2 c]
    · simp [core.convert.num.FromU64Bool.from, c, Nat.not_lt.1 c]
  rw [hc]
  simp only [Spec.turn, toWaiting, h.n, ← ha, ← hb, ← f]
  simp [rank_eq_lt]

theorem least_snoc {α : Type} (b : α → α → Bool) (l : List α) (x : α) : Spec.least b (l ++ [x]) =
    match Spec.least b l with
    | some y => if b x y then some x else some y
    | none => some x := by
  simp only [Spec.least, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

theorem lowest_spec (h : Rep LI HI C r s) (p : U32) :
    core.Relay.lowest LI HI r p ⦃ o => o.map (·.val) = Spec.lowest s p.val ⦄ := by
  unfold core.Relay.lowest core.Relay.lowest_loop Spec.lowest
  refine spec_bind (Pₘ := fun x => x.1.map (·.val) = ((List.range s.waiting.length).filter fun i => (s.ask i).peer = p.val).head? ∧
    x.2.map (·.val) = Spec.least (fun i j => (s.ask i).slot.below (s.ask j).slot)
      ((List.range s.waiting.length).filter fun i => (s.ask i).peer = p.val).tail) ?_ ?_
  swap
  · rintro ⟨oldest, best⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    rw [← h1, ← h2]
    cases best <;> simp [core.option.Option.is_some]
  refine index_loop _ (fun k (x : Option Usize × Option Usize) =>
    x.1.map (·.val) = ((List.range k).filter fun i => (s.ask i).peer = p.val).head? ∧
    x.2.map (·.val) = Spec.least (fun i j => (s.ask i).slot.below (s.ask j).slot)
      ((List.range k).filter fun i => (s.ask i).peer = p.val).tail ∧ ∀ j ∈ x.2, j.val < k) _ _ _ _ (by simp)
    (by simp [Spec.least]) ?_ ?_
  · intro i it it' ⟨oldest, best⟩ hi e ⟨h0, h1, h2⟩
    have hi : i.val < r.waiting.val.length := by simpa using hi
    dsimp only at h0 h1 h2
    have ei := h.ask hi
    rw [List.range_succ, List.filter_append]
    generalize (List.range i.val).filter _ = own at h0 h1
    simp only [core.Relay.lowest_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, idx_eq _ _ hi, peer_eq]
    refine spec_bind (Pₘ := fun b => b = best.all fun j => (s.ask i.val).slot.below (s.ask j.val).slot) ?_ fun lower hl => ?_
    · cases best with
      | none => simp
      | some j =>
        have hj' : j.val < r.waiting.val.length := by have := h2 j rfl; omega
        simp [idx_eq _ _ hj', below_eq, h.ask hj', ei, toWaiting]
    have up : ∀ j ∈ best, j.val < i.val + 1 := fun j hj => Nat.lt_succ_of_lt (h2 j hj)
    by_cases c : r.waiting.val[i.val].peer.val = p.val
    swap
    · rw [if_neg c, List.filter_cons_of_neg (by simpa [ei, toWaiting] using c), List.filter_nil, List.append_nil]
      exact (spec_ok _).2 ⟨_, rfl, h0, h1, up⟩
    rw [if_pos c, List.filter_cons_of_pos (by simpa [ei, toWaiting] using c), List.filter_nil]
    cases own with
    | nil =>
      obtain rfl : oldest = none := by simpa using h0
      exact (spec_ok _).2 ⟨_, rfl, rfl, h1, up⟩
    | cons y own =>
      obtain ⟨z, rfl, hz⟩ := Option.map_eq_some_iff.1 h0
      rw [List.cons_append, List.tail_cons, least_snoc, ← show _ = Spec.least _ own from h1]
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false, hl]
      cases best with
      | none => exact (spec_ok _).2 ⟨_, rfl, h0, rfl, by simp⟩
      | some j =>
        by_cases d : (s.ask i.val).slot.below (s.ask j.val).slot
        · simp only [Option.all_some, d, if_true, Option.map_some]
          exact (spec_ok _).2 ⟨_, rfl, h0, rfl, by simp⟩
        · simp only [Option.all_some, d, Bool.false_eq_true, if_false, Option.map_some]
          exact (spec_ok _).2 ⟨_, rfl, h0, rfl, up⟩
  · intro it it' ⟨oldest, best⟩ e ⟨h0, h1, _⟩
    simp only [core.Relay.lowest_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa [h.waiting_len] using h0, by simpa [h.waiting_len] using h1⟩

theorem oldest_iff (t i : ℕ) : Spec.oldest s t i = true ↔
    (s.ask i).ready ≤ t ∧ ¬∃ j < i, (s.ask j).ready ≤ t ∧ (s.ask j).peer = (s.ask i).peer := by
  simp [Spec.oldest]

theorem next_spec (h : Rep LI HI C r s) (ok : Spec.Ok C s) :
    core.Relay.next LI HI r now ⦃ o => o.map (·.val) = Spec.next C s now.nanos ⦄ := by
  unfold core.Relay.next Spec.next
  rw [time_lt, bind_tc_ok, h.freeAt]
  simp only [decide_eq_true_eq]
  split
  · simp
  refine spec_bind (alloc.vec.from_elem_spec _ false _ rfl) fun seen ⟨hs, _⟩ => ?_
  unfold core.Relay.next_loop
  refine index_loop _ (fun k x => x.2.map (·.val) = Spec.least
    (fun i j => Spec.turn C s (s.ask i) < Spec.turn C s (s.ask j)) ((List.range k).filter (Spec.oldest s now.nanos)) ∧
      (∀ j ∈ x.2, j.val < k) ∧ x.1.val.length = s.peers.length ∧ ∀ p (hp : p < x.1.val.length),
        x.1.val[p] = true ↔ ∃ j < k, (s.ask j).ready ≤ now.nanos ∧ (s.ask j).peer = p) _ _ _ _ (by simp)
    (by simp [Spec.least, hs, h.peers_len]) ?_ ?_
  · intro i it it' ⟨seen, best⟩ hi e ⟨h1, h2, h3, h4⟩
    have hi : i.val < r.waiting.val.length := by simpa using hi
    have hi' : i.val < s.waiting.length := by rwa [h.waiting_len]
    have pi : (s.ask i.val).peer < s.peers.length :=
      (ok.waiting _ (by simp [Spec.State.ask, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'])).1
    have ei := h.ask hi
    dsimp only at h1 h2 h3 h4
    have hp : (place r.waiting.val[i.val].peer).val < seen.val.length := by
      rw [place_val, h3]; rwa [ei] at pi
    have ep : (s.ask i.val).peer = (place r.waiting.val[i.val].peer).val := by rw [ei, place_val]; rfl
    have er : (s.ask i.val).ready = r.waiting.val[i.val].ready.nanos := by rw [ei]; rfl
    rw [least_range, ← h1]
    simp only [core.Relay.next_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, idx_eq _ _ hi, lift_eq, time_le, ← er,
      decide_eq_true_eq, idx_eq _ _ hp, idx_mut_eq _ _ hp]
    have keep : ∀ (hn : ¬Spec.oldest s now.nanos i.val = true) p (hp : p < seen.val.length),
        seen.val[p] = true ↔ ∃ j < i.val + 1, (s.ask j).ready ≤ now.nanos ∧ (s.ask j).peer = p := fun hn p hp => by
      rw [h4 p hp]
      refine ⟨fun ⟨j, a, b⟩ => ⟨j, by omega, b⟩, fun ⟨j, a, b, c⟩ => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 a with a | rfl
      · exact ⟨j, a, b, c⟩
      · rw [oldest_iff] at hn
        obtain ⟨j, x, y, z⟩ := not_not.1 (not_and.1 hn b)
        exact ⟨j, x, y, z.trans c⟩
    have lt : ∀ j ∈ best, j.val < i.val + 1 := fun j hj => Nat.lt_succ_of_lt (h2 j hj)
    split
    next ready =>
      split
      next was =>
        have hn : ¬Spec.oldest s now.nanos i.val = true := by
          rw [oldest_iff, ep]; exact fun c => c.2 ((h4 _ hp).1 was)
        exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg hn], lt, h3, keep hn⟩
      next was =>
        have ho : Spec.oldest s now.nanos i.val = true := by
          rw [oldest_iff, ep]; exact ⟨ready, fun c => was ((h4 _ hp).2 c)⟩
        have new : ∀ p (hp : p < (seen.set (place r.waiting.val[i.val].peer) true).val.length),
            (seen.set (place r.waiting.val[i.val].peer) true).val[p] = true ↔
              ∃ j < i.val + 1, (s.ask j).ready ≤ now.nanos ∧ (s.ask j).peer = p := fun p hp => by
          simp only [alloc.vec.Vec.set_val_eq, List.getElem_set, ← ep]
          split
          · next c => exact ⟨fun _ => ⟨i.val, by omega, ready, c⟩, fun _ => rfl⟩
          · next c =>
            rw [h4]
            refine ⟨fun ⟨j, a, b⟩ => ⟨j, by omega, b⟩, fun ⟨j, a, b, d⟩ => ⟨j, ?_, b, d⟩⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 a with a | rfl
            · exact a
            · exact absurd d c
        rw [if_pos ho]
        cases best with
        | none =>
          simp only [bind_tc_ok, Std.uncurry_apply_pair, if_true]
          exact (spec_ok _).2 ⟨_, rfl, rfl, by simp, by simpa using h3, new⟩
        | some j =>
          obtain ⟨b, eb, hb⟩ := spec_imp_exists (ahead_spec h ok i j hi' (by have := h2 j rfl; omega))
          have eb' : core.Relay.ahead LI HI ⟨r.settings, r.layout, r.epoch, r.n, r.me, r.payload, r.seed, r.finalized,
            r.held, r.reached, r.owed, r.replay, r.kept, r.waiting, r.earned, r.free_at, r.cycle, r.outer, r.wants,
            r.peers, r.step, r.turn, r.goals, r.actions, r.counts, r.hasher⟩ i j = .ok b := eb
          simp only [eb', bind_tc_ok, Option.map_some]
          cases b
          · exact (spec_ok _).2 ⟨_, rfl, by simp [of_decide_eq_false hb.symm], lt, by simpa using h3, new⟩
          · exact (spec_ok _).2 ⟨_, rfl, by simp [of_decide_eq_true hb.symm], by simp, by simpa using h3, new⟩
    next late =>
      have hn : ¬Spec.oldest s now.nanos i.val = true := by rw [oldest_iff]; exact fun c => late c.1
      exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg hn], lt, h3, keep hn⟩
  · intro it it' ⟨seen, best⟩ e ⟨h1, _⟩
    simp [core.Relay.next_loop.body, e, h.waiting_len] at h1 ⊢
    exact h1

end Refine.ChainRelay
