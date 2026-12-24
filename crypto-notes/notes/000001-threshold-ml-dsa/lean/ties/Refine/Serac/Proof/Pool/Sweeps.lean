import Refine.Serac.Proof.Pool.Steps
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust serac Refine.SeedEngine Classical
open Refine.NunatakCores (Ident Stand out)
open Refine.NunatakCores.Pool (index_eq index_mut_eq slice_index_eq swap_eq push_eq out_map out_length succ_eq bytes_eq)

namespace Pool
variable {φ : Type} (ρ : pool.Flight → φ)

/-- A loop that erases at place i where hit holds, and else goes on to the next place. -/
theorem sweep_loop (body : pool.Pool × Usize → Result (ControlFlow (pool.Pool × Usize) (alloc.vec.Vec pool.Held ×
      alloc.vec.Vec (order.Name × items.Kit) × alloc.vec.Vec (Array U8 64#usize × U32 × items.Blinds) × alloc.vec.Vec pool.Open)))
    (len : Memory φ → ℕ) (hit : Memory φ → ℕ → Prop) (act : Memory φ → ℕ → Memory φ)
    (hlen : ∀ m i, i < len m → len (act m i) + 1 = len m)
    (hs : ∀ p (i : Usize), i.val < len (memory ρ p) → body (p, i) ⦃ r =>
      (hit (memory ρ p) i.val ∧ ∃ p', r = cont (p', i) ∧ memory ρ p' = act (memory ρ p) i.val) ∨
      (¬ hit (memory ρ p) i.val ∧ ∃ j : Usize, r = cont (p, j) ∧ j.val = i.val + 1) ⦄)
    (hd : ∀ p (i : Usize), ¬ i.val < len (memory ρ p) → body (p, i) = ok (done (p.items, p.kits, p.pools, p.attempts))) (p : pool.Pool) :
    loop body (p, 0#usize) ⦃ r => memory ρ ⟨r.1, r.2.1, r.2.2.1, r.2.2.2⟩ = sweep hit act (len (memory ρ p)) 0 (memory ρ p) ⦄ := by
  refine loop.spec_decr_nat (fun x => len (memory ρ x.1) - x.2.val) (fun x => x.2.val ≤ len (memory ρ x.1) ∧
    sweep hit act (len (memory ρ x.1) - x.2.val) x.2.val (memory ρ x.1) = sweep hit act (len (memory ρ p)) 0 (memory ρ p))
    _ _ _ ?_ ⟨by simp, by simp⟩
  rintro ⟨q, i⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  by_cases c : i.val < len (memory ρ q)
  · obtain ⟨n, hn⟩ : ∃ n, len (memory ρ q) - i.val = n + 1 := ⟨len (memory ρ q) - i.val - 1, by omega⟩
    rw [hn, sweep] at h2
    refine spec_mono (hs q i c) ?_
    rintro _ (⟨h, p', rfl, e⟩ | ⟨h, j, rfl, e⟩)
    · have := hlen _ _ c
      rw [if_pos h] at h2
      dsimp only
      rw [e]
      exact ⟨⟨by omega, by rw [← h2]; congr 1; omega⟩, by omega⟩
    · rw [if_neg h] at h2
      dsimp only
      exact ⟨⟨by omega, by rw [← h2, e]; congr 1; omega⟩, by omega⟩
  · rw [hd q i c, spec_ok]
    rw [show len (memory ρ q) - i.val = 0 by omega] at h2
    exact h2

theorem closeHolder_items (m : Memory φ) (s : Stand) : (m.closeHolder s).items.length = m.items.length := by
  cases s with
  | bound x =>
    simp only [Memory.closeHolder]
    cases m.attempt x.1 x.2 with
    | none => rfl
    | some i => simp only [Option.elim, Memory.close]; cases m.attempts[i]? <;> simp
  | _ => rfl
theorem close_attempts (m : Memory φ) (i : ℕ) (h : i < m.attempts.length) : (m.close i).attempts.length + 1 = m.attempts.length := by
  simp only [Memory.close, List.getElem?_eq_getElem h, Option.elim, out_length]; omega
theorem erase_items (m : Memory φ) (i : ℕ) (h : i < m.items.length) : (m.erase i).items.length + 1 = m.items.length := by
  simp only [Memory.erase, out_length]; omega
theorem drop_items (m : Memory φ) (i : ℕ) (h : i < m.items.length) : (m.drop i).items.length + 1 = m.items.length := by
  simp only [Memory.drop, List.getElem?_eq_getElem h, Option.elim, closeHolder_items]; exact erase_items m i h

/-- A sweep that erases entries of one list of memory is a sweep of this list. -/
theorem erased {α : Type} (put : Memory φ → List α → Memory φ) (get : Memory φ → List α) (hit : α → Prop) (h1 : ∀ m l, get (put m l) = l)
    (h2 : ∀ m l l', put (put m l) l' = put m l') (h3 : ∀ m, put m (get m) = m) (m : Memory φ) :
    sweep (fun m i => ∃ x ∈ (get m)[i]?, hit x) (fun m i => put m (out (get m) i)) (get m).length 0 m = put m (without hit (get m)) := by
  have := map_sweep (put m) (hit := fun l i => ∃ x ∈ l[i]?, hit x) (act := out) (hit' := fun m i => ∃ x ∈ (get m)[i]?, hit x)
    (act' := fun m i => put m (out (get m) i)) (fun l i => by rw [h1]) (fun l i => by rw [h1, h2]) (get m).length 0 (get m)
  rwa [h3] at this

theorem close_flights_spec (p : pool.Pool) : pool.Pool.close_flights p ⦃ r => memory ρ r = (memory ρ p).closeFlights ⦄ := by
  unfold pool.Pool.close_flights pool.Pool.close_flights_loop
  refine spec_bind (sweep_loop ρ _ (·.attempts.length) (fun m i => ∃ a ∈ m.attempts[i]?, a.flight.isSome) Memory.close close_attempts ?_ ?_ p) ?_
  · intro q i hi
    have hi : i.val < q.attempts.val.length := by simpa using hi
    have hi' : i < alloc.vec.Vec.len q.attempts := by scalar_tac
    simp only [pool.Pool.close_flights_loop.body, if_pos hi', index_eq _ _ hi, bind_tc_ok, attempt_at ρ q hi]
    split <;> rename_i c
    · obtain ⟨p', e, h⟩ := spec_imp_exists (close_spec ρ q i hi)
      simp only [e, bind_tc_ok, spec_ok]
      exact .inl ⟨⟨_, rfl, by rw [openedOf, Option.isSome_map]; exact c⟩, _, rfl, h⟩
    · obtain ⟨j, e, h⟩ := succ_eq i hi q.attempts.property
      simp only [e, bind_tc_ok, spec_ok]
      exact .inr ⟨by rintro ⟨_, ⟨⟩, h⟩; rw [openedOf, Option.isSome_map] at h; exact c h, j, rfl, h⟩
  · intro q i hi
    have hi' : ¬ i < alloc.vec.Vec.len q.attempts := by simp at hi; scalar_tac
    simp only [pool.Pool.close_flights_loop.body, if_neg hi']
  · rintro ⟨v, v1, v2, w⟩ h
    simpa [Memory.closeFlights] using h

theorem fail_spec (p : pool.Pool) (L : view.Limits) : pool.Pool.fail p L ⦃ r => memory ρ r = (memory ρ p).fail ⦄ := by
  unfold pool.Pool.fail pool.Pool.fail_loop
  refine spec_bind (sweep_loop ρ _ (·.items.length) (fun m i => ∃ h ∈ m.items[i]?, h.state = .locked) Memory.erase erase_items ?_ ?_ p) ?_
  · intro q i hi
    have hi : i.val < q.items.val.length := by simpa using hi
    have hi' : i < alloc.vec.Vec.len q.items := by scalar_tac
    obtain ⟨r, er⟩ := drop_ok
    simp only [pool.Pool.fail_loop.body, if_pos hi', index_eq _ _ hi, bind_tc_ok, item_at ρ q hi, state_ne, er, holds_eq, if_true]
    split <;> rename_i c <;> simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at c
    · obtain ⟨j, e, h⟩ := succ_eq i hi q.items.property
      simp only [e, bind_tc_ok, spec_ok]
      exact .inr ⟨by rintro ⟨_, ⟨⟩, h⟩; exact c h, j, rfl, h⟩
    · obtain ⟨w, e, h⟩ := swap_eq Global q.items i hi
      simp only [e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact .inl ⟨⟨_, rfl, c⟩, _, rfl, erase_eq ρ q w _ h⟩
  · intro q i hi
    have hi' : ¬ i < alloc.vec.Vec.len q.items := by simp at hi; scalar_tac
    simp only [pool.Pool.fail_loop.body, if_neg hi']
  · rintro ⟨v, v1, v2, w⟩ h
    exact (spec_ok _).2 <| h.trans (erased (fun (m : Memory φ) l => { m with items := l }) (·.items) (·.state = .locked) (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ => rfl) _)

theorem drop_items_spec (p : pool.Pool) (start : Slice U8) (k : Usize) :
    pool.Pool.drop_items p start k ⦃ r => memory ρ r = (memory ρ p).dropItems (bytes start.val, k.val) ⦄ := by
  unfold pool.Pool.drop_items pool.Pool.drop_items_loop
  refine spec_bind (sweep_loop ρ _ (·.items.length) (fun m i => ∃ h ∈ m.items[i]?, h.id.1.take 8 = bytes start.val ∧ h.id.2 = k.val)
    Memory.drop drop_items ?_ ?_ p) ?_
  · intro q i hi
    have hi : i.val < q.items.val.length := by simpa using hi
    have hi' : i < alloc.vec.Vec.len q.items := by scalar_tac
    obtain ⟨s, es, h2⟩ := head_eq q.items.val[i.val].«name».batch start
    obtain ⟨j, ej, hj⟩ := succ_eq i hi q.items.property
    obtain ⟨w, ew, hw⟩ := swap_eq Global q.items i hi
    obtain ⟨q', eq', hq'⟩ := spec_imp_exists (close_holder_spec ρ { q with items := w } q.items.val[i.val].state)
    rw [erase_eq ρ q w _ hw] at hq'
    simp only [pool.Pool.drop_items_loop.body, if_pos hi', index_eq _ _ hi, bind_tc_ok, item_at ρ q hi, slice_eq, ej, ew,
      uncurry_apply_pair, decide_eq_true_eq]
    refine spec_bind (Pₘ := (· = s)) (by erw [es]; exact (spec_ok _).2 rfl) ?_
    rintro _ rfl
    split <;> rename_i c
    · split <;> rename_i d
      · erw [eq']; rw [bind_tc_ok, spec_ok]; exact .inl ⟨⟨_, rfl, h2.1 c, congrArg UScalar.val d⟩, _, rfl, by rw [hq', Memory.drop_eq (item_at ρ q hi)]; rfl⟩
      · rw [spec_ok]; exact .inr ⟨by rintro ⟨_, ⟨⟩, -, h⟩; exact d (UScalar.eq_of_val_eq h), j, rfl, hj⟩
    · rw [spec_ok]; exact .inr ⟨by rintro ⟨_, ⟨⟩, h, -⟩; exact c (h2.2 h), j, rfl, hj⟩
  · intro q i hi
    have hi' : ¬ i < alloc.vec.Vec.len q.items := by simp at hi; scalar_tac
    simp only [pool.Pool.drop_items_loop.body, if_neg hi']
  · rintro ⟨v, v1, v2, w⟩ h
    exact (spec_ok _).2 h

theorem drop_kits_spec (p : pool.Pool) (start : Slice U8) (k : Usize) : pool.Pool.drop_kits p start k ⦃ r => memory ρ r =
    { memory ρ p with kits := without (fun y => y.1.1.take 8 = bytes start.val ∧ (y.1.2 = k.val ∨ k.val = 65535)) (memory ρ p).kits } ⦄ := by
  unfold pool.Pool.drop_kits pool.Pool.drop_kits_loop
  refine spec_bind (sweep_loop ρ _ (·.kits.length) (fun m i => ∃ y ∈ m.kits[i]?, y.1.1.take 8 = bytes start.val ∧ (y.1.2 = k.val ∨ k.val = 65535))
    (fun m i => { m with kits := out m.kits i }) (fun m i h => by simp only [out_length]; omega) ?_ ?_ p) ?_
  · intro q i hi
    have hi : i.val < q.kits.val.length := by simpa using hi
    have hi' : i < alloc.vec.Vec.len q.kits := by scalar_tac
    obtain ⟨j, ej, hj⟩ := succ_eq i hi q.kits.property
    obtain ⟨w, ew, hw⟩ := swap_eq Global q.kits i hi
    have hq : memory ρ { q with kits := w } = { memory ρ q with kits := out (memory ρ q).kits i.val } := by simp only [memory, hw, out_map]
    simp only [pool.Pool.drop_kits_loop.body, if_pos hi', index_eq _ _ hi, bind_tc_ok, kit_at ρ q hi, ej, ew, uncurry_apply_pair]
    generalize q.kits.val[i.val] = y
    obtain ⟨n, κ⟩ := y
    obtain ⟨s, es, h2⟩ := head_eq n.batch start
    simp only [uncurry_apply_pair, es, bind_tc_ok, slice_eq, decide_eq_true_eq, whole_iff]
    split <;> rename_i c
    · split <;> rename_i d
      · rw [spec_ok]; exact .inl ⟨⟨_, rfl, h2.1 c, .inl (congrArg UScalar.val d)⟩, _, rfl, hq⟩
      · split <;> rename_i d'
        · rw [spec_ok]; exact .inl ⟨⟨_, rfl, h2.1 c, .inr d'⟩, _, rfl, hq⟩
        · rw [spec_ok]; exact .inr ⟨by rintro ⟨_, ⟨⟩, -, h | h⟩; exacts [d (UScalar.eq_of_val_eq h), d' h], j, rfl, hj⟩
    · rw [spec_ok]; exact .inr ⟨by rintro ⟨_, ⟨⟩, h, -⟩; exact c (h2.2 h), j, rfl, hj⟩
  · intro q i hi
    have hi' : ¬ i < alloc.vec.Vec.len q.kits := by simp at hi; scalar_tac
    simp only [pool.Pool.drop_kits_loop.body, if_neg hi']
  · rintro ⟨v, v1, v2, w⟩ h
    exact (spec_ok _).2 <| h.trans (erased (fun (m : Memory φ) l => { m with kits := l }) (·.kits) _ (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) _)

theorem drop_pools_spec (p : pool.Pool) (start : Slice U8) (k : Usize) : pool.Pool.drop_pools p start k ⦃ r => memory ρ r =
    { memory ρ p with pools := without (fun y => y.1.take 8 = bytes start.val ∧ k.val = 65535) (memory ρ p).pools } ⦄ := by
  unfold pool.Pool.drop_pools pool.Pool.drop_pools_loop
  refine spec_bind (sweep_loop ρ _ (·.pools.length) (fun m i => ∃ y ∈ m.pools[i]?, y.1.take 8 = bytes start.val ∧ k.val = 65535)
    (fun m i => { m with pools := out m.pools i }) (fun m i h => by simp only [out_length]; omega) ?_ ?_ p) ?_
  · intro q i hi
    have hi : i.val < q.pools.val.length := by simpa using hi
    have hi' : i < alloc.vec.Vec.len q.pools := by scalar_tac
    obtain ⟨j, ej, hj⟩ := succ_eq i hi q.pools.property
    obtain ⟨w, ew, hw⟩ := swap_eq Global q.pools i hi
    have hq : memory ρ { q with pools := w } = { memory ρ q with pools := out (memory ρ q).pools i.val } := by simp only [memory, hw, out_map]
    simp only [pool.Pool.drop_pools_loop.body, if_pos hi', index_eq _ _ hi, bind_tc_ok, pool_at ρ q hi, ej, ew, uncurry_apply_pair]
    generalize q.pools.val[i.val] = y
    obtain ⟨a, S, β⟩ := y
    obtain ⟨s, es, h2⟩ := head_eq a start
    simp only [uncurry_apply_pair, es, bind_tc_ok, slice_eq, decide_eq_true_eq, whole_iff]
    split <;> rename_i c
    · split <;> rename_i d
      · rw [spec_ok]; exact .inl ⟨⟨_, rfl, h2.1 c, d⟩, _, rfl, hq⟩
      · rw [spec_ok]; exact .inr ⟨by rintro ⟨_, ⟨⟩, -, h⟩; exact d h, j, rfl, hj⟩
    · rw [spec_ok]; exact .inr ⟨by rintro ⟨_, ⟨⟩, h, -⟩; exact c (h2.2 h), j, rfl, hj⟩
  · intro q i hi
    have hi' : ¬ i < alloc.vec.Vec.len q.pools := by simp at hi; scalar_tac
    simp only [pool.Pool.drop_pools_loop.body, if_neg hi']
  · rintro ⟨v, v1, v2, w⟩ h
    exact (spec_ok _).2 <| h.trans (erased (fun (m : Memory φ) l => { m with pools := l }) (·.pools) _ (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) _)

theorem dropItems_rest (m : Memory φ) (x : Ident) : (m.dropItems x).kits = m.kits ∧ (m.dropItems x).pools = m.pools := by
  have close : ∀ (y : Memory φ) i, (y.close i).kits = y.kits ∧ (y.close i).pools = y.pools := fun y i => by
    unfold Memory.close; cases y.attempts[i]? <;> exact ⟨rfl, rfl⟩
  refine sweep_inv (fun y : Memory φ => y.kits = m.kits ∧ y.pools = m.pools) ?_ _ _ _ ⟨rfl, rfl⟩
  rintro i y h ⟨a, ha, -⟩
  rw [Memory.drop_eq ha]
  rcases (y.erase i).closeHolder_cases a.state with c | ⟨j, c⟩ <;> rw [c]
  · exact h
  · rw [(close _ j).1, (close _ j).2]; exact h

theorem drop_named_spec (p : pool.Pool) (start : Slice U8) (k : Usize) :
    pool.Pool.drop_named p start k ⦃ r => memory ρ r = (memory ρ p).dropNamed (bytes start.val, k.val) ⦄ := by
  unfold pool.Pool.drop_named
  refine spec_bind (drop_items_spec ρ p start k) fun a ha => spec_bind (drop_kits_spec ρ a start k) fun b hb =>
    spec_mono (drop_pools_spec ρ b start k) fun c hc => ?_
  rw [hc, hb, ha, (dropItems_rest _ _).1, (dropItems_rest _ _).2]
  rfl

theorem lock_spec (p : pool.Pool) (L : view.Limits) (places : Slice Usize) (hp : ∀ i ∈ places.val, i.val < p.items.val.length) :
    pool.Pool.lock p L places ⦃ r => memory ρ r = (memory ρ p).lock (nats places.val) ⦄ := by
  obtain ⟨r, er⟩ := lock_ok
  unfold pool.Pool.lock pool.Pool.lock_loop
  simp only [er, holds_eq, bind_tc_ok, if_true]
  refine index_loop _ (fun k (q : pool.Pool) => q.items.val.length = p.items.val.length ∧
    memory ρ q = (memory ρ p).lock ((nats places.val).take k)) _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' q hi e ⟨hl, hq⟩
    have hi : i.val < places.val.length := by simpa using hi
    have hj : places.val[i.val].val < q.items.val.length := hl ▸ hp _ (List.getElem_mem hi)
    obtain ⟨q', e', h'⟩ := spec_imp_exists (close_holder_spec ρ q q.items.val[places.val[i.val].val].state)
    have hl' : q'.items.val.length = q.items.val.length := by
      rw [← items_length ρ, h', closeHolder_items, items_length]
    have hj' : places.val[i.val].val < q'.items.val.length := by omega
    simp only [pool.Pool.lock_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_index_eq _ _ hi, index_eq _ _ hj, e',
      index_mut_eq _ _ hj', spec_ok]
    refine ⟨_, rfl, by simp; omega, ?_⟩
    rw [Memory.lock] at hq
    rw [put_eq ρ q' _ hj', List.take_succ_eq_append_getElem (by simpa using hi), Memory.lock, List.foldl_append, ← hq, h']
    simp only [nats, List.getElem_map, List.foldl_cons, List.foldl_nil, item_at ρ q hj, Option.elim]
    rfl
  · rintro it it' q e ⟨-, hq⟩
    simp only [pool.Pool.lock_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact ⟨_, rfl, by rw [hq, List.take_of_length_le (by simp)]⟩
end Pool

end Refine.Serac.Proof
