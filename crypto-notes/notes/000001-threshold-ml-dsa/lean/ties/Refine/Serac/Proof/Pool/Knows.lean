import Refine.Serac.Proof.Pool.Steps
/-! # The test on a last digest -/
noncomputable section
namespace Refine.Serac.Proof.Pool
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust serac Refine.SeedEngine Classical
open Refine.NunatakCores.Pool (index_eq bytes_eq)

/-- A loop that raises a flag at each entry that meets a test. -/
theorem some_loop {α : Type} (v : alloc.vec.Vec α) (p : α → Prop) (s : Bool) (body : Span × Bool → Result (ControlFlow (Span × Bool) Bool))
    (hs : ∀ (i : Usize) it it' x (hi : i.val < v.val.length), nextOf it = ok (some i, it') →
      body (it, x) ⦃ r => ∃ b : Bool, r = cont (it', x || b) ∧ (b = true ↔ p v.val[i.val]) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) = ok (done x)) :
    loop body (⟨0#usize, alloc.vec.Vec.len v⟩, s) ⦃ r => (r = true ↔ s = true ∨ ∃ a ∈ v.val, p a) ⦄ := by
  refine index_loop _ (fun k (x : Bool) => x = true ↔ s = true ∨ ∃ a ∈ v.val.take k, p a) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < v.val.length := by simpa using hi
    refine spec_mono (hs i it it' x hi e) ?_
    rintro _ ⟨b, rfl, hb⟩
    refine ⟨_, rfl, ?_⟩
    simp only [Bool.or_eq_true, hx, hb, List.take_succ_eq_append_getElem hi, List.mem_append, List.mem_singleton, or_and_right, exists_or,
      exists_eq_left, or_assoc]
  · intro it it' x e hx
    rw [List.take_of_length_le (by simp)] at hx
    rw [hd it it' x e, spec_ok]
    exact ⟨_, rfl, hx⟩

theorem open_knows (a : pool.Open) (g : Array U8 64#usize) : pool.Open.knows a g ⦃ r =>
    (r = true ↔ a.batch = g ∨ (∃ x ∈ a.names.val, x.batch = g) ∨ ∃ x ∈ a.flight, ∃ y ∈ x.kit, y.1.batch = g) ⦄ := by
  unfold pool.Open.knows pool.Open.knows_loop
  simp only [array_eq, bind_tc_ok]
  refine spec_bind (some_loop a.names (·.batch = g) _ _ (fun i it it' x hi e => ?_) fun it it' x e => ?_) fun r hr => ?_
  · simp only [pool.Open.knows_loop.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hi, array_eq, spec_ok]
    exact ⟨_, rfl, by simp⟩
  · simp only [pool.Open.knows_loop.body, e, bind_tc_ok, uncurry_apply_pair]
  rcases a.flight with _ | x
  · simpa using hr
  rcases e : x.kit with _ | ⟨n, κ, t⟩
  · simpa [e] using hr
  · simp [e, hr, or_assoc]

theorem knows_spec : Recalls := fun p g => by
  unfold pool.Pool.knows pool.Pool.knows_loop0 pool.Pool.knows_loop1 pool.Pool.knows_loop2
  refine spec_bind (pool_spec id p g) fun o ho => ?_
  have h0 : core.option.Option.is_some o = true ↔ ∃ x ∈ p.pools.val, x.1 = g := by
    cases o with
    | none =>
      refine iff_of_false (by simp [core.option.Option.is_some]) fun ⟨x, hx, e⟩ => ?_
      exact lastOf_none ho.symm _ (List.mem_map_of_mem hx) (by simp [e])
    | some i =>
      obtain ⟨x, hx, e⟩ := lastOf_some ho.symm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hx)
      exact iff_of_true (by simp [core.option.Option.is_some]) ⟨y, hy, bytes_eq.1 e⟩
  refine spec_bind (some_loop p.items (·.«name».batch = g) _ _ (fun i it it' x hi e => ?_) fun it it' x e => ?_) fun r1 h1 => ?_
  · simp only [pool.Pool.knows_loop0.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hi, array_eq, spec_ok]
    exact ⟨_, rfl, by simp⟩
  · simp only [pool.Pool.knows_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (some_loop p.kits (·.1.batch = g) _ _ (fun i it it' x hi e => ?_) fun it it' x e => ?_) fun r2 h2 => ?_
  · simp only [pool.Pool.knows_loop1.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hi]
    generalize p.kits.val[i.val] = y
    obtain ⟨n, κ⟩ := y
    simp only [uncurry_apply_pair, array_eq, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simp⟩
  · simp only [pool.Pool.knows_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
  refine spec_mono (some_loop p.attempts (fun a => a.batch = g ∨ (∃ x ∈ a.names.val, x.batch = g) ∨ ∃ x ∈ a.flight, ∃ y ∈ x.kit, y.1.batch = g) _ _
    (fun i it it' x hi e => ?_) fun it it' x e => ?_) fun r h => ?_
  · simp only [pool.Pool.knows_loop2.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hi]
    exact spec_bind (open_knows _ g) fun b hb => (spec_ok _).2 ⟨b, rfl, hb⟩
  · simp only [pool.Pool.knows_loop2.body, e, bind_tc_ok, uncurry_apply_pair]
  rw [h, h2, h1, h0]
  simp only [Memory.Knows, memory, Memory.names, Memory.keys, List.mem_append, List.mem_map, List.mem_flatMap, or_and_right, exists_or,
    and_or_left, exists_exists_and_eq_and, keptOf, openedOf, nameId, bytes_eq, Option.map_id_fun, id_eq]
  constructor
  · rintro (((h | h) | h) | h | ⟨a, ha, x, hx, e⟩ | h)
    · exact .inr (.inl h)
    · exact .inl (.inl (.inl (.inl h)))
    · exact .inl (.inl (.inr h))
    · exact .inl (.inl (.inl (.inr h)))
    · exact .inl (.inr ⟨_, ⟨a, ha, x, hx, rfl⟩, congrArg (bytes ·.val) e⟩)
    · exact .inr (.inr h)
  · rintro ((((h | h) | h) | ⟨_, ⟨a, ha, x, hx, rfl⟩, e⟩) | h | h)
    · exact .inl (.inl (.inr h))
    · exact .inr (.inl h)
    · exact .inl (.inr h)
    · exact .inr (.inr (.inl ⟨a, ha, x, hx, bytes_eq.1 e⟩))
    · exact .inl (.inl (.inl h))
    · exact .inr (.inr (.inr h))

end Refine.Serac.Proof.Pool
