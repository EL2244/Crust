import Refine.Ogive.Proof.Desk.Tools
/-! # The coordinator's record of pools -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive Desk
open Common hiding fixed part
variable [X : ogive.Ext] {y : coordinator.Coordinator} {c : Coordinator}

omit X in
theorem desk_find_at {T : Type} [Inhabited T] {l : List T} {p : T → Bool} {n : ℕ} (h : ∀ j < n, p l[j]! = false) :
    (n < l.length → p l[n]! = true → l.findIdx? p = some n) ∧ (l.length ≤ n → l.findIdx? p = none) := by
  refine ⟨fun hn hp => List.findIdx?_eq_some_iff_getElem.2 ⟨hn, by rwa [getElem!_pos l n hn] at hp, fun j hj => ?_⟩, fun hn => ?_⟩
  · have := h j hj
    rw [getElem!_pos l j (by omega)] at this
    simp [this]
  · rw [List.findIdx?_eq_none_iff]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have := h j (by omega)
    rwa [getElem!_pos l j hj] at this
theorem desk_pool_spec (h : IsDesk y c) (id : Array U8 16#usize) : coordinator.Coordinator.pool y id ⦃ r =>
    Gave (fun n m => n.val = m ∧ m < c.pools.length) r (c.pool (bytes id.val)) ⦄ := by
  have hl := h.pools.length_eq
  have hv := y.pools.property
  unfold coordinator.Coordinator.pool coordinator.Coordinator.pool_loop
  refine spec_bind (Pₘ := fun r => r.1 = y.pools ∧ (∀ j < r.2.val, decide (nameOf c.pools[j]!.seen.pid = bytes id.val) = false) ∧
    (r.2.val < c.pools.length → decide (nameOf c.pools[r.2.val]!.seen.pid = bytes id.val) = true)) ?_ ?_
  · refine loop.spec_decr_nat (fun a => c.pools.length - a.val)
      (fun a => ∀ j < a.val, decide (nameOf c.pools[j]!.seen.pid = bytes id.val) = false) _ _ _ ?_ (by simp)
    intro a ha
    unfold coordinator.Coordinator.pool_loop.body
    dsimp only
    split
    · rename_i lt
      have lt : a.val < y.pools.val.length := by scalar_tac
      refine spec_bind (Desk.vec_at _ _ lt) fun k hk => spec_bind (Desk.name_of_eq _) fun n hn => ?_
      rw [(Desk.rel_get h.pools hk).seen.names.2] at hn
      rw [name_ne, hn, bind_tc_ok]
      split
      · rename_i ne
        step as ⟨b, hb⟩
        refine ⟨fun j hj => ?_, by omega⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 (hb ▸ hj) with k | rfl
        · exact ha j k
        · simpa using ne
      · rename_i ne
        exact (spec_ok _).2 ⟨rfl, ha, fun _ => by simpa using ne⟩
    · rename_i ge
      exact (spec_ok _).2 ⟨rfl, ha, fun k => absurd (by scalar_tac) ge⟩
  rintro ⟨v, a⟩ ⟨rfl, h1, h2⟩
  have f := desk_find_at (p := fun x : Known => decide (nameOf x.seen.pid = bytes id.val)) h1
  dsimp only at h2 f
  show (ite _ _ _) ⦃ _ ⦄
  split
  · rename_i lt
    have lt : a.val < c.pools.length := by scalar_tac
    rw [spec_ok, Coordinator.pool, f.1 lt (h2 lt)]
    exact ⟨rfl, lt⟩
  · rename_i ge
    rw [spec_ok, Coordinator.pool, f.2 (by scalar_tac)]
    rfl
theorem desk_left_spec (h : IsDesk y c) (id : Array U8 16#usize) : coordinator.Coordinator.left y id ⦃ r =>
    Gave (fun a b => (a.1.val, a.2.val) = b) r (c.left (bytes id.val)) ⦄ := by
  unfold coordinator.Coordinator.left Coordinator.left
  refine spec_bind (desk_pool_spec h id) fun r hr => Desk.try_bind hr (fun e => Desk.passed_on e) ?_
  rintro n m - ⟨rfl, lt⟩
  refine spec_bind (Desk.vec_at _ _ (h.pools.length_eq ▸ lt)) fun k hk => ?_
  have g := Desk.rel_get h.pools hk
  have := g.seen.counts; have := g.next; have := g.counter
  step as ⟨i, hi⟩
  simp only [lift, bind_tc_ok]
  step as ⟨j, hj⟩
  show (_, _) = (_, _)
  simp only [core.convert.num.FromUsizeU16.from_val_eq, Prod.mk.injEq]
  omega
theorem desk_lengths_spec (h : IsDesk y c) (replies : Slice (alloc.vec.Vec U8)) (n : Usize) :
    coordinator.Coordinator.lengths y replies n ⦃ r => Gave (fun _ _ => True) r (c.lengths (owned replies.val) n.val) ⦄ := by
  have hp : y.places.val.length = c.places.length := by rw [← h.places, nats_length]
  unfold coordinator.Coordinator.lengths Coordinator.lengths
  dsimp only
  split
  · rename_i ne
    rw [need_neg (by rw [Desk.owned_length, ← hp]; scalar_tac)]
    exact (spec_ok _).2 rfl
  rename_i eq
  have e : replies.val.length = c.places.length := by rw [← hp]; scalar_tac
  rw [need_pos (by rw [Desk.owned_length, e]), Desk.ok_bind]
  unfold coordinator.Coordinator.lengths_loop
  refine span_scan stepsSize _ (fun k => ∀ j < k, (owned replies.val)[j]!.length = n.val) _ _ _ (by simp) ?_ ?_
  · intro i it it' _ hi e' g
    have hi : i.val < replies.val.length := by simpa using hi
    unfold coordinator.Coordinator.lengths_loop.body
    simp only [e', bind_tc_ok]
    refine spec_bind (Desk.slice_index _ _ hi) fun v hv => ?_
    have l : (owned replies.val)[i.val]!.length = v.val.length := by rw [Desk.owned_get _ hi, hv, bytes_length]
    split
    · rename_i ne
      refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
      rw [need_neg fun k => by have := k i.val (by omega); rw [l] at this; scalar_tac]
      rfl
    · rename_i eq
      refine (spec_ok _).2 (.inl ⟨rfl, fun j hj => ?_⟩)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with k | rfl
      · exact g j k
      · rw [l]; scalar_tac
  · intro it it' e' g
    unfold coordinator.Coordinator.lengths_loop.body
    simp only [e', bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [need_pos fun k hk => g k (by simpa [e] using hk)]
    trivial
omit X in
/-- What a passed test of lengths says. -/
theorem lengths_ok {replies : List Bytes} {n : ℕ} (h : c.lengths replies n = .ok ()) :
    replies.length = c.places.length ∧ ∀ p < replies.length, replies[p]!.length = n := by
  unfold Coordinator.lengths at h
  by_cases e : replies.length = c.places.length
  · rw [need_pos e, Desk.ok_bind] at h
    exact ⟨e, fun p hp => by_contra fun k => by rw [need_neg fun a => k (a p (e ▸ hp))] at h; cases h⟩
  · rw [need_neg e] at h; cases h
omit X in
theorem Coordinator.pool_ok {id : Bytes} {n : ℕ} (h : c.pool id = .ok n) : n < c.pools.length ∧ nameOf c.pools[n]!.seen.pid = id := by
  unfold Coordinator.pool at h
  cases e : c.pools.findIdx? (nameOf ·.seen.pid = id) with
  | none => rw [e] at h; cases h
  | some m =>
    rw [e] at h; cases h
    obtain ⟨k, p, -⟩ := List.findIdx?_eq_some_iff_getElem.1 e
    exact ⟨k, by rw [getElem!_pos c.pools _ k]; simpa using p⟩
end Refine.Ogive
