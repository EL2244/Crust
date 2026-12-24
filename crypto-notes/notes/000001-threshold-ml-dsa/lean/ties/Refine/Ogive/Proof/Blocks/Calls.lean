import Refine.Ogive.Proof.Blocks.Keeper
/-! # The public calls on pools and lists as a whole -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (read)
variable [X : ogive.Ext] {φ : Fns}
open Desk (vec_at vec_at_mut remove_at rel_get rel_set rel_erase rel_concat vec_part slice_part vec_index slice_index vec_index_mut nats_part part_get get_set)
open Blocks
variable {x : keeper.Keeper} {K : Keeper}

theorem keeper_new_spec {s : signer.Signer} {S : Signer} (h : IsSigner s S) : keeper.Keeper.new s ⦃ y => IsKeeper y (.new S) ⦄ :=
  (spec_ok _).2 ⟨h, ⟨.nil, by simp [Keeper.new], by simp [Keeper.new]⟩, ⟨.nil, by simp [Keeper.new]⟩, .nil,
    ⟨.nil, by simp [Keeper.new]⟩, ⟨rfl, by simp [Keeper.new]⟩, by simp [Keeper.new, Keeper.load]⟩
theorem keeper_lists_spec (h : IsKeeper x K) : keeper.Keeper.impl.lists x ⦃ v => v.val.map (bytes ·.val) = K.lists.map (·.id) ⦄ := by
  have hl := h.lists.1.length_eq; have := h.lists.2; have := usize_big
  unfold keeper.Keeper.impl.lists keeper.Keeper.impl.lists_loop
  refine index_loop _ (fun i (z : alloc.vec.Vec (Array U8 16#usize)) => z.val.map (bytes ·.val) = (K.lists.take i).map (·.id))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' z hi e hz
    simp only [keeper.Keeper.impl.lists_loop.body, e, bind_tc_ok]
    refine spec_bind (vec_at _ i (by simpa using hi)) fun p hp => ?_
    obtain ⟨y, ey, ry⟩ := rel_at h.lists.1 hp
    have lz : z.val.length ≤ K.lists.length := by have := congrArg List.length hz; simp at this; omega
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun w hw => (spec_ok _).2 ⟨w, rfl, ?_⟩
    rw [hw, List.take_add_one, ey, List.map_append, hz, List.map_append]; simp [ry.names.1]
  · intro it it' z e hz
    simp only [keeper.Keeper.impl.lists_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨z, rfl, by simpa [hl] using hz⟩
theorem names_spec : keeper.NAMES ⦃ m => m.val = 2 ^ 16 ⦄ := by
  have nb : 32 ≤ System.Platform.numBits := by rcases System.Platform.numBits_eq with c | c <;> omega
  unfold keeper.NAMES
  step as ⟨m, hm⟩
  rw [hm]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (by decide : 1 <<< 16 < 2 ^ 32) (by
    rw [show Usize.size = 2 ^ System.Platform.numBits by simp [Usize.size, Usize.numBits, UScalarTy.numBits]]
    exact Nat.pow_le_pow_right (by decide) nb))
theorem keep_spec (h : IsKeeper x K) {τ y a} (hp : IsPool τ y a) (fit : a.gid = K.s.g.gid → τ = K.s.g.τ) :
    keeper.Keeper.keep x y ⦃ r x' => Moves IsKeeper (fun _ _ => True) (K.keep a) r x' ⦄ := by
  have l1 := h.pools.1.length_eq; have big := usize_big
  have l2 : x.named.val.length = K.named.length := by simpa using congrArg List.length h.named.1
  unfold keeper.Keeper.keep keeper.Keeper.keep_loop
  refine spec_bind (pool_name_spec y) fun n hn => ?_
  have en : bytes n.val = a.id := by rw [hn, hp.names.2.1]; rfl
  rw [name_eq, bind_tc_ok, hp.names.1, h.s.group.names.2.1]
  refine spec_bind (Pₘ := fun f => f = true ↔ a.gid = K.s.g.gid ∧ a.i = K.s.i) ?_ fun f hf => ?_
  · have := hp.set.1; have := h.s.party.1
    split
    · exact (spec_ok _).2 (by simp_all [UScalar.eq_equiv])
    · exact (spec_ok _).2 (by simp_all)
  refine spec_bind (all_loop _ (fun j => K.named[j]? ≠ some a.id) _ _ _ (by simp) ?_ ?_) fun g hg => ?_
  · intro i it it' z _ hi e
    simp only [keeper.Keeper.keep_loop.body, e, bind_tc_ok]
    refine spec_bind (vec_at _ i (by simpa using hi)) fun p ep => ?_
    rw [name_ne, bind_tc_ok, en]
    exact (spec_ok _).2 ⟨_, rfl, by simp [← h.named.1, ep]⟩
  · intro it it' z e
    simp [keeper.Keeper.keep_loop.body, e]
  have hg' : g = true ↔ a.gid = K.s.g.gid ∧ a.i = K.s.i ∧ a.id ∉ K.named := by
    rw [hg, hf, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun k m => ?_, fun k j _ _ e => k (List.mem_of_getElem? e)⟩
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem m
    exact k j (by simp) (by simpa [l2] using hj) (by rw [List.getElem?_eq_getElem hj, e])
  have s : keeper.STATES.val = 16 := by unfold keeper.STATES; rfl
  have no (c : ¬ (a.gid = K.s.g.gid ∧ a.i = K.s.i ∧ a.id ∉ K.named ∧ K.pools.length < 16 ∧ K.named.length < 2 ^ 16)) :
      Moves IsKeeper (fun (_ _ : Unit) => True) (K.keep a) (.Err .Refused) x := by
    unfold Keeper.keep; rw [if_neg c]; exact ⟨rfl, h⟩
  split
  swap
  · rename_i c; exact (spec_ok _).2 (no fun k => c (hg'.2 ⟨k.1, k.2.1, k.2.2.1⟩))
  obtain ⟨g1, g2, g3⟩ := hg'.1 ‹_›
  dsimp only
  split
  · exact (spec_ok _).2 (no fun k => by scalar_tac)
  refine spec_bind (Pₘ := fun m => m.val = 2 ^ 16) names_spec fun m hm => ?_
  split
  · exact (spec_ok _).2 (no fun k => by scalar_tac)
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun v hv =>
    spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun w hw => (spec_ok _).2 ?_
  unfold Keeper.keep
  rw [if_pos ⟨g1, g2, g3, by scalar_tac, by scalar_tac⟩]
  refine ⟨trivial, { h with pools := ⟨hw ▸ rel_concat h.pools.1 (fit g1 ▸ hp), by simp; scalar_tac, fun b hb => ?_⟩
                            named := ⟨by simp [hv, h.named.1, en], by simp; scalar_tac⟩ }⟩
  rcases List.mem_append.1 hb with c | c
  exacts [h.pools.2.2 b c, List.mem_singleton.1 c ▸ g2]
theorem close_spec (h : IsKeeper x K) (id : Array U8 16#usize) :
    keeper.Keeper.close x id ⦃ x' => IsKeeper x' (K.close (bytes id.val)) ⦄ := by
  unfold keeper.Keeper.close Keeper.close
  refine spec_bind (take_list_spec h id) ?_
  rintro ⟨r, x'⟩ hr
  refine (spec_ok _).2 ?_
  rw [takeOut_rest]
  revert hr
  cases takeOut K.lists (·.id = bytes id.val) with
  | none => rintro ⟨-, rfl⟩; exact h
  | some z => rintro ⟨y, -, -, k, -⟩; exact k
theorem drop_blocks_spec (h : IsKeeper x K) : keeper.Keeper.drop_blocks x ⦃ x' => IsKeeper x' K.dropBlocks ⦄ := by
  unfold keeper.Keeper.drop_blocks
  refine spec_bind (clear_spec _ _) fun v hv => (spec_ok _).2 { h with blocks := ⟨hv ▸ .nil, by simp [Keeper.dropBlocks]⟩, load := ?_ }
  have := h.load
  simp only [Keeper.load, Keeper.dropBlocks, List.map_nil, List.sum_nil] at *
  omega
theorem take_block_spec (h : IsKeeper x K) (id : Array U8 16#usize) (a : U16) : block.Keeper.take_block x id a ⦃ r x' =>
    match takeOut K.blocks fun y => y.pool = bytes id.val ∧ y.first = a.val with
    | none => r = .Err .Refused ∧ x' = x
    | some (y, rest) => ∃ z, r = .Ok z ∧ IsBlock K.s.g.τ z y ∧ y.pool = bytes id.val ∧ y.first = a.val ∧
        IsKeeper x' { K with blocks := rest } ∧ rest.length < 16 ∧ ({ K with blocks := rest } : Keeper).load + y.count ≤ 1024 ⦄ := by
  have hl := h.blocks.1.length_eq
  unfold block.Keeper.take_block block.Keeper.take_block_loop
  refine spec_bind (search _ K.blocks.length (Meets K.blocks fun y => y.pool = bytes id.val ∧ y.first = a.val)
    (fun i => (x.s, x.pools, x.blocks, x.free, x.lists, x.named, i)) fun i hi => ?_) ?_
  · unfold block.Keeper.take_block_loop.body
    dsimp only
    by_cases c : i.val < K.blocks.length
    · rw [if_pos (by scalar_tac)]
      refine spec_bind (vec_at _ i (by omega)) fun p hp => ?_
      obtain ⟨y, ey, ry⟩ := rel_at h.blocks.1 hp
      have m : Meets K.blocks (fun y => y.pool = bytes id.val ∧ y.first = a.val) i.val ↔ y.pool = bytes id.val ∧ y.first = a.val := by
        simp [Meets, ey]
      have := x.blocks.property
      rw [name_ne, bind_tc_ok, ry.names.1]
      by_cases d : y.pool = bytes id.val
      · rw [if_neg (by simpa using d)]
        refine spec_bind (vec_at _ i (by omega)) fun p' hp' => ?_
        obtain rfl : p = p' := by rw [hp] at hp'; cases hp'; rfl
        have f := ry.names.2.1
        split
        · rename_i e
          step as ⟨j, hj⟩
          exact .inl ⟨c, fun k => by have := (m.1 k).2; simp [UScalar.eq_equiv] at e; omega, j, rfl, hj⟩
        · rename_i e
          exact (spec_ok _).2 (.inr ⟨fun k => k.2 (m.2 ⟨d, by simp [UScalar.eq_equiv] at e; omega⟩), rfl⟩)
      · rw [if_pos (by simpa using d)]
        step as ⟨j, hj⟩
        exact .inl ⟨c, fun k => d (m.1 k).1, j, rfl, hj⟩
    · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 (.inr ⟨by simp [c], rfl⟩)
  rintro _ ⟨i, rfl, h1, h2, h3⟩
  simp only [uncurry_apply_pair]
  by_cases c : i.val < K.blocks.length
  · obtain ⟨l, e1, ⟨p1, p2⟩, e2⟩ := takeOut_found _ _ _ h2 (h3 c)
    rw [if_pos (by scalar_tac), e2]
    refine spec_bind (remove_at _ i (by omega)) ?_
    rintro ⟨y, v⟩ ⟨hy, hv⟩
    obtain ⟨l', e', ry⟩ := rel_at h.blocks.1 hy
    obtain rfl : l = l' := by rw [e1] at e'; cases e'; rfl
    have s1 := sum_eraseIdx K.blocks (·.count) e1
    have s2 := length_eraseIdx K.blocks e1
    have := h.load; have := h.blocks.2
    simp only [Keeper.load] at *
    refine (spec_ok _).2 ⟨y, rfl, ry, p1, p2, { h with blocks := ⟨hv ▸ rel_erase h.blocks.1 _, by dsimp only; omega⟩, load := ?_ },
      by omega, by omega⟩
    simp only [Keeper.load]; omega
  · rw [if_neg (by scalar_tac), takeOut_none _ _ fun j hj => h2 j (by omega)]; exact (spec_ok _).2 ⟨rfl, rfl⟩
theorem pools_mut (h : IsKeeper x K) (n : Usize) (hn : n.val < K.pools.length) : x.pools.index_mut_usize n ⦃ p back =>
    IsPool K.s.g.τ p K.pools[n.val]! ∧ K.pools[n.val]!.i = K.s.i ∧ ∀ p', (back p').val = x.pools.val.set n.val p' ⦄ := by
  rw [← alloc.vec.Vec.index_mut_slice_index]; exact pools_index_mut h n hn
/-- A block goes back, or starts. -/
theorem IsKeeper.pushBlock (h : IsKeeper x K) {z : block.Block} {y : Block} (hz : IsBlock K.s.g.τ z y) (room : K.blocks.length < 16)
    (load : K.load + y.count ≤ 1024) {v : alloc.vec.Vec block.Block} (hv : v.val = x.blocks.val ++ [z]) :
    IsKeeper { x with blocks := v } { K with blocks := K.blocks ++ [y] } :=
  { h with blocks := ⟨hv ▸ rel_concat h.blocks.1 hz, by simp; omega⟩, load := by simp [Keeper.load] at load ⊢; omega }
end Refine.Ogive
