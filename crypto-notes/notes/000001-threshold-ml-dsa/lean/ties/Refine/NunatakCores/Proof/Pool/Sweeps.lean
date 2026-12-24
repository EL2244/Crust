import Refine.NunatakCores.Proof.Pool.Steps
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust nunatak_cores Refine.SeedEngine Classical

namespace Pool
variable {φ : Type} (ρ : pool.Flight → φ)

/-- A loop that erases at place i where hit holds, and else goes on to the next place. -/
theorem sweep_loop (body : pool.Pool × Usize → Result (ControlFlow (pool.Pool × Usize) (alloc.vec.Vec pool.Held × alloc.vec.Vec pool.Open)))
    (len : Memory φ → ℕ) (hit : Memory φ → ℕ → Prop) (act : Memory φ → ℕ → Memory φ)
    (hlen : ∀ m i, i < len m → len (act m i) + 1 = len m)
    (hs : ∀ p (i : Usize), i.val < len (memory ρ p) → body (p, i) ⦃ r =>
      (hit (memory ρ p) i.val ∧ ∃ p', r = cont (p', i) ∧ memory ρ p' = act (memory ρ p) i.val) ∨
      (¬ hit (memory ρ p) i.val ∧ ∃ j : Usize, r = cont (p, j) ∧ j.val = i.val + 1) ⦄)
    (hd : ∀ p (i : Usize), ¬ i.val < len (memory ρ p) → body (p, i) = ok (done (p.items, p.attempts))) (p : pool.Pool) :
    loop body (p, 0#usize) ⦃ r => memory ρ ⟨r.1, r.2⟩ = Memory.sweep hit act (len (memory ρ p)) 0 (memory ρ p) ⦄ := by
  refine loop.spec_decr_nat (fun x => len (memory ρ x.1) - x.2.val) (fun x => x.2.val ≤ len (memory ρ x.1) ∧
    Memory.sweep hit act (len (memory ρ x.1) - x.2.val) x.2.val (memory ρ x.1) = Memory.sweep hit act (len (memory ρ p)) 0 (memory ρ p))
    _ _ _ ?_ ⟨by simp, by simp⟩
  rintro ⟨q, i⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  by_cases c : i.val < len (memory ρ q)
  · obtain ⟨n, hn⟩ : ∃ n, len (memory ρ q) - i.val = n + 1 := ⟨len (memory ρ q) - i.val - 1, by omega⟩
    rw [hn, Memory.sweep] at h2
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
      exact .inl ⟨⟨_, rfl, by rw [opened, Option.isSome_map]; exact c⟩, _, rfl, h⟩
    · obtain ⟨j, e, h⟩ := succ_eq i hi q.attempts.property
      simp only [e, bind_tc_ok, spec_ok]
      exact .inr ⟨by rintro ⟨_, ⟨⟩, h⟩; rw [opened, Option.isSome_map] at h; exact c h, j, rfl, h⟩
  · intro q i hi
    have hi' : ¬ i < alloc.vec.Vec.len q.attempts := by simp at hi; scalar_tac
    simp only [pool.Pool.close_flights_loop.body, if_neg hi']
  · rintro ⟨v, w⟩ h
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
  · rintro ⟨v, w⟩ h
    simpa [Memory.fail] using h

theorem lock_spec (p : pool.Pool) (L : view.Limits) (places : Slice Usize) (hp : ∀ i ∈ places.val, i.val < p.items.val.length) :
    pool.Pool.lock p L places ⦃ r => memory ρ r = (memory ρ p).lock (nats places.val) ⦄ := by
  unfold pool.Pool.lock pool.Pool.lock_loop
  refine index_loop _ (fun k (q : pool.Pool) => q.items.val.length = p.items.val.length ∧
    memory ρ q = (memory ρ p).lock ((nats places.val).take k)) _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' q hi e ⟨hl, hq⟩
    have hi : i.val < places.val.length := by simpa using hi
    have hj : places.val[i.val].val < q.items.val.length := hl ▸ hp _ (List.getElem_mem hi)
    obtain ⟨r, er⟩ := lock_ok
    obtain ⟨q', e', h'⟩ := spec_imp_exists (close_holder_spec ρ q q.items.val[places.val[i.val].val].state)
    have hl' : q'.items.val.length = q.items.val.length := by
      rw [← items_length ρ, h', closeHolder_items, items_length]
    have hj' : places.val[i.val].val < q'.items.val.length := by omega
    simp only [pool.Pool.lock_loop.body, e, bind_tc_ok, uncurry_apply_pair, er, holds_eq, if_true, slice_index_eq _ _ hi, index_eq _ _ hj, e',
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

end Refine.NunatakCores
