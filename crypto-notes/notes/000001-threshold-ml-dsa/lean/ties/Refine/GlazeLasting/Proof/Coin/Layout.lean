import Refine.GlazeLasting.Proof.Coin.Tape.Rounds
/-! # The calls of the layout -/
noncomputable section
namespace Refine.GlazeLasting.Coin
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting ControlFlow Classical
open Glaze (Words64)

theorem asked_spec (n d : Usize) (tree : Bool) (h : 4 ≤ n.val ∧ n.val ≤ 23) (hd : d.val = 6 ∨ d.val = 7) :
    program.asked n d tree ⦃ r => nats r.val = (rounds n.val d.val tree 0).map List.length ⦄ := by
  have := joinRound_le tree h.1 h.2
  unfold program.asked program.asked_loop
  step with rounds_spec n d tree 0#u64 h hd (by simp) as ⟨all, ha⟩
  have ha : List.Forall₂ (fun v w => List.Forall₂ TimesIs v.val w) all.val (rounds n.val d.val tree 0) := ha
  have l := ha.length_eq
  have l' := rounds_length n.val d.val tree 0
  refine spec_mono (push_loop (fun (a : Usize) (b : ℕ) => a.val = b) (fun r => [(rounds n.val d.val tree 0)[r]!.length]) _ _ _ _ [] (by simp) .nil (by simp)
    (by simp; omega) ?_ ?_) fun r hr => ?_
  · intro r it it' v u _ hr nx hv hl
    have hr : r.val < all.val.length := by simpa using hr
    simp only [program.asked_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨x, hx⟩
    refine spec_bind (push_one hv hl ?_) fun v' hv' => (spec_ok _).2 ⟨v', rfl, hv'⟩
    rw [getElem!_pos _ r.val (by omega)]
    simpa [hx] using (List.Forall₂.get ha hr (by omega)).length_eq
  · intro it it' v n
    simp only [program.asked_loop.body, n, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 rfl
  · rw [flatMap_one, List.nil_append] at hr
    have e : nats r.val = (List.range' 0 all.val.length).map fun r => (rounds n.val d.val tree 0)[r]!.length := by
      refine List.ext_getElem (by simpa [nats] using hr.length_eq) fun i h1 h2 => ?_
      simpa [nats] using List.Forall₂.get hr (by simpa [nats] using h1) (by simpa using h2)
    rw [e]
    refine List.ext_getElem (by simp [l]) fun i h1 h2 => ?_
    simp at h2
    simp [h2]
theorem products_le (n d tree far r) (h : n ≤ 23) : (products n d tree far r).length ≤ 64 := by
  have c1 := chained_length tree r 0 (half n)
  have c2 := chained_length tree r (half n) (n - half n)
  have c3 : half n ≤ n := by unfold half; omega
  have : (points d r).length ≤ 16 := by unfold points; dsimp only; split_ifs <;> simp
  unfold products
  simp only [List.length_append]
  split <;> simp <;> omega
theorem sum_spec (v : alloc.vec.Vec Usize) (hl : v.val.length ≤ 16) (hv : ∀ x ∈ nats v.val, x ≤ 64) :
    layout.Layout.new_loop ⟨0#usize, v.len⟩ v 0#usize ⦃ r => r.val = (nats v.val).sum ∧ r.val ≤ 1024 ⦄ := by
  unfold layout.Layout.new_loop
  refine index_loop _ (fun k (m : Usize) => m.val = ((nats v.val).take k).sum ∧ m.val ≤ 64 * k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro r it it' m hr nx ⟨h1, h2⟩
    have hr : r.val < v.val.length := by simpa using hr
    have := hv v.val[r.val].val (List.mem_map_of_mem (List.getElem_mem _))
    simp only [layout.Layout.new_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨x, hx⟩
    rw [← hx] at this
    step as ⟨y, hy⟩
    refine ⟨_, rfl, ?_, by omega⟩
    rw [List.take_add_one, List.sum_append, hy, h1, List.getElem?_eq_getElem (by simpa [nats] using hr)]
    simp [nats, hx]
  · rintro it it' m nx ⟨h1, h2⟩
    simp only [layout.Layout.new_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    have e : v.len.val = v.val.length := by simp
    exact (spec_ok _).2 ⟨_, rfl, by rw [h1, List.take_of_length_le (by simp [nats])], by omega⟩
/-- used before the test of the caps. -/
theorem used_raw (w : Words64) (l : layout.Layout) (hp : l.per_block.val ≤ 16384) (hb : l.blocks.val ≤ 16384) (hg : l.groups.val ≤ 64)
    (hc : l.chain.val ≤ 23) (hi : l.index.val ≤ 7) (hm : l.masks.val ≤ 1024) :
    l.used ⦃ r => r.val = l.per_block.val * l.blocks.val * (l.chain.val + l.index.val + l.masks.val + 1) + 4 * l.blocks.val +
      5 * l.groups.val * (l.chain.val + l.index.val + l.masks.val + 1) ⦄ := by
  have big : 2 ^ 60 ≤ Usize.max := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, w]; decide
  have := lanes_val; have := link_val
  have b1 : l.per_block.val * l.blocks.val ≤ 16384 * 16384 := Nat.mul_le_mul hp hb
  have b2 : l.per_block.val * l.blocks.val * (l.chain.val + l.index.val + l.masks.val + 1) ≤ 16384 * 16384 * 2048 := Nat.mul_le_mul b1 (by omega)
  have b3 : 5 * l.groups.val * (l.chain.val + l.index.val + l.masks.val + 1) ≤ 320 * 2048 := Nat.mul_le_mul (by omega) (by omega)
  unfold layout.Layout.used layout.Layout.spare layout.Layout.mu layout.Layout.source layout.Layout.coins layout.Layout.squares layout.Layout.sources
  simp only [bind_assoc]
  step as ⟨i1, h1⟩; step as ⟨i2, h2⟩; step as ⟨s, hs⟩; step as ⟨i3, h3⟩; step as ⟨i4, h4⟩
  have e5 : i2.val * i4.val = 5 * l.groups.val * (l.chain.val + l.index.val + l.masks.val + 1) := by simp [*]
  step as ⟨i5, h5⟩; step as ⟨i6, h6⟩; step as ⟨c, hc'⟩; step as ⟨j1, g1⟩; step as ⟨j2, g2⟩
  step as ⟨s', hs'⟩; step as ⟨k1, f1⟩; step as ⟨k2, f2⟩
  have e6 : c.val * k2.val = l.per_block.val * l.blocks.val * (l.chain.val + l.index.val + l.masks.val + 1) := by simp [*]
  step as ⟨k3, f3⟩; step as ⟨r, hr⟩
  scalar_tac

theorem new_spec (w : Words64) (per blocks groups chain comb : Usize) (tree : Bool) : layout.Layout.new per blocks groups chain comb tree ⦃ r =>
    Option.Rel LayoutIs r (Layout.of per.val blocks.val groups.val chain.val comb.val tree) ⦄ := by
  have := most_slots_val; have := most_groups_val
  have no (h : ¬ ((comb.val = 128 ∨ comb.val = 64) ∧ (⟨per.val, blocks.val, groups.val, chain.val, comb.val.log2, tree⟩ : Layout).Fits)) :
      (ok none : Result (Option layout.Layout)) ⦃ r => Option.Rel LayoutIs r (Layout.of per.val blocks.val groups.val chain.val comb.val tree) ⦄ := by
    unfold Layout.of; dsimp only; rw [if_neg h]; exact (spec_ok _).2 .none
  unfold layout.Layout.new
  refine spec_bind (Pₘ := fun c => (c = true ↔ 1 ≤ per.val ∧ per.val ≤ 16384 ∧ 1 ≤ blocks.val ∧ blocks.val ≤ 16384)) ?_ fun counts hc => ?_
  · split_ifs <;> refine (spec_ok _).2 ?_ <;> simp <;> scalar_tac
  have c0 : Array.index_usize layout.CHAIN 0#usize ⦃ r => r.val = 4 ⦄ := by step as ⟨r, hr⟩; simp [hr, layout.CHAIN]
  have c1 : Array.index_usize layout.CHAIN 1#usize ⦃ r => r.val = 23 ⦄ := by step as ⟨r, hr⟩; simp [hr, layout.CHAIN]
  step with c0 as ⟨i, hi⟩
  refine spec_bind (Pₘ := fun c => (c = true ↔ 4 ≤ chain.val ∧ chain.val ≤ 23 ∧ (comb.val = 128 ∨ comb.val = 64))) ?_ fun sized hs => ?_
  · split
    · step with c1 as ⟨i1, h1⟩
      split_ifs <;> refine (spec_ok _).2 ?_ <;> simp <;> scalar_tac
    · exact (spec_ok _).2 (by simp; scalar_tac)
  split
  case isFalse c => exact no fun ⟨_, f⟩ => c (hc.2 ⟨f.1, f.per_le, f.2.1, by have := f.blocks_le; dsimp only at this; omega⟩)
  rename_i c; have hc := hc.1 c
  split
  case isFalse c => exact no fun ⟨e, f⟩ => c (hs.2 ⟨f.2.2.2.2.1, f.2.2.2.2.2.1, e⟩)
  rename_i c; have hs := hs.1 c
  split
  · exact no fun ⟨_, f⟩ => by have := f.2.2.1; dsimp only at this; scalar_tac
  split
  · exact no fun ⟨_, f⟩ => by have := f.2.2.2.1; dsimp only at this; scalar_tac
  have hg : 1 ≤ groups.val ∧ groups.val ≤ 64 := by scalar_tac
  step with core.num.Usize.ilog2_spec comb (by omega) as ⟨i1, h1⟩
  have lg : comb.val.log2 = 6 ∨ comb.val.log2 = 7 := by rcases hs.2.2 with e | e <;> rw [e] <;> decide
  step as ⟨index, hx⟩
  have ex : index.val = comb.val.log2 := by rw [hx, UScalar.cast_val_eq, ← h1]; exact Nat.mod_eq_of_lt (by scalar_tac)
  step with asked_spec chain index tree ⟨hs.1, hs.2.1⟩ (ex ▸ lg) as ⟨asked, ha⟩
  have jr := joinRound_le tree hs.1 hs.2.1
  have la : asked.val.length ≤ 16 := by have := congrArg List.length ha; simp [nats, rounds_length] at this; omega
  step with sum_spec asked la (by
    rw [ha]; intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hw
    exact products_le _ _ _ _ _ hs.2.1) as ⟨masks, hm, hm'⟩
  set L : Layout := ⟨per.val, blocks.val, groups.val, chain.val, comb.val.log2, tree⟩ with hL
  have ea : nats asked.val = L.asked := by rw [ha, ex]; rfl
  have em : masks.val = L.masks := by rw [hm, ea]; rfl
  step with used_raw w ⟨per, blocks, groups, chain, index, tree, asked, masks⟩ hc.2.1 hc.2.2.2 hg.2 hs.2.1 (by dsimp only; omega) hm' as ⟨i3, h3⟩
  have eu : i3.val = L.used := by rw [h3, L.used_eq, ex, em]; rfl
  split
  case isFalse c => exact no fun ⟨_, f⟩ => c (by have := f.used_le; scalar_tac)
  rename_i c
  unfold layout.Layout.sevens layout.Layout.sources
  dsimp only
  have : chain.val + index.val ≤ 30 := by omega
  step as ⟨i4, h4⟩; step as ⟨i5, h5⟩
  have es : i5.val = L.sources := by rw [h5, ex]; rfl
  split
  case isFalse c => exact no fun ⟨_, f⟩ => c (by have := f.2.2.2.2.2.2.2.2; scalar_tac)
  have f : L.Fits := ⟨hc.1, hc.2.2.1, hg.1, hg.2, hs.1, hs.2.1, lg, by scalar_tac, by scalar_tac⟩
  unfold Layout.of; dsimp only; rw [if_pos ⟨hs.2.2, f⟩]
  exact (spec_ok _).2 (.some ⟨by rw [← ex], ⟨ea, em⟩, f⟩)

variable {l : layout.Layout} {L : Layout} (h : LayoutIs l L)
include h
theorem used_spec : l.used ⦃ r => r.val = L.used ⦄ := by
  have := h.fits.used_le
  unfold layout.Layout.used
  exact spec_mono (spare_spec h _ _ _ (by rw [h.groups]; exact this.trans (by decide))) fun r hr => by rw [hr, h.groups]; rfl
theorem asked_length : l.asked.val.length = L.rounds := by simpa [nats, Layout.rounds] using congrArg List.length h.asked.1
theorem count_spec : l.rounds ⦃ r => r.val = L.rounds ⦄ := by simp [layout.Layout.rounds, asked_length h]
omit h in
theorem clone_eq : layout.Layout.Insts.CoreCloneClone.clone l = .ok l := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneUsize.clone) (s := l.asked.slice) fun _ _ => rfl)
  simp [layout.Layout.Insts.CoreCloneClone.clone, alloc.vec.CloneVec.clone, e, ← h, Std.lift]
theorem openings_spec (r : Usize) : l.openings r ⦃ n => n.val = L.openings r.val ⦄ := by
  have := h.fits.rounds_le; have := h.fits.openings_le r.val; have := asked_length h; have := lanes_val; have := h.groups; have := h.fits.2.2.2.1
  unfold layout.Layout.openings Layout.openings Layout.each at *
  step with count_spec h as ⟨i, hi⟩
  split
  · rw [if_neg (by scalar_tac), if_neg (by scalar_tac)]
    exact spec_mono (coins_spec h) fun r hr => by omega
  · have lt : r.val < L.rounds := by scalar_tac
    rw [if_pos lt] at *
    step with coins_spec h as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    have e2 : i2.val = L.asked[r.val]! := by rw [← h.asked.1, getElem!_pos _ r.val (by simp [nats]; omega)]; simp [nats, h2]
    have : i1.val * i2.val ≤ 2 ^ 20 := by rw [h1, e2]; omega
    step as ⟨i3, h3⟩
    refine spec_bind (Pₘ := fun x => x.val = if r.val = 0 then 5 * L.groups else 0) ?_ fun i4 h4 => ?_
    · split
      · rw [if_pos (by scalar_tac)]; step as ⟨x, hx⟩; simp [*]
      · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 rfl
    have : i4.val ≤ 320 := by rw [h4]; split <;> omega
    step as ⟨x, hx⟩
    rw [hx, h3, h1, e2, h4]
theorem plan_spec (lanes : Usize) : l.plan lanes ⦃ p => p.opened.val = L.opened ∧ p.groups.val = L.groups ∧ p.lanes = lanes ⦄ := by
  have := h.fits.used_le; have := degree_val
  let N := (L.used + 255) / 256 * 256
  have hN : L.used ≤ N := by omega
  let at' (k i : ℕ) : List Bool := (List.range N).map fun x => decide ((∃ k' < k, ∃ i' < L.sources, x = L.source k' i') ∨ ∃ i' < i, x = L.source k i')
  unfold layout.Layout.plan
  step with used_spec h as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  have e1 : i1.val = (L.used + 255) / 256 := by rw [h1, hi, degree_val]; rfl
  step as ⟨i2, h2⟩
  have e2 : i2.val = N := by rw [h2, e1, degree_val]
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v hv => ?_
  step with coins_spec h as ⟨c, hc⟩
  refine spec_bind (Pₘ := fun r => r.val = at' L.coins 0) ?_ fun o ho => (spec_ok _).2 ⟨by rw [ho]; simp [at', Layout.opened, N], h.groups, rfl⟩
  unfold layout.Layout.plan_loop0
  refine index_loop _ (fun k (y : alloc.vec.Vec Bool) => y.val = at' k 0) _ _ _ _ (by simp) (by rw [hv.1, e2]; simp [at']) ?_ ?_
  · intro k it it' y hk nx hy
    simp only [layout.Layout.plan_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step with sources_spec h as ⟨s, hs⟩
    refine spec_bind (Pₘ := fun r => r.val = at' (k.val + 1) 0) ?_ fun z hz => (spec_ok _).2 ⟨_, rfl, hz⟩
    unfold layout.Layout.plan_loop0_loop0
    refine index_loop _ (fun j (y : alloc.vec.Vec Bool) => y.val = at' k.val j) _ _ _ _ (by simp) hy ?_ ?_
    · intro j it it' y hj nx hy
      have lt := Layout.source_lt_used (L := L) (k := k.val) (i := j.val) (by omega) (by unfold Layout.squares; omega)
      have ly : y.val.length = N := by simp [hy, at']
      simp only [layout.Layout.plan_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      step with source_spec h k j (by omega) as ⟨x, hx⟩
      step as ⟨b, back, hb0, hb⟩
      refine ⟨_, rfl, ?_⟩
      rw [hb, alloc.vec.Vec.set_val_eq, hy, hx]
      refine List.ext_getElem (by simp [at']) fun z h1 h2 => ?_
      simp only [at', List.getElem_set, List.getElem_map, List.getElem_range]
      split
      · rename_i e; exact (decide_eq_true (.inr ⟨j.val, by omega, e.symm⟩)).symm
      · rename_i e
        refine decide_eq_decide.2 (or_congr_right ⟨fun ⟨i', a, b⟩ => ⟨i', by omega, b⟩, fun ⟨i', a, b⟩ => ⟨i', ?_, b⟩⟩)
        rcases Nat.lt_succ_iff_lt_or_eq.1 a with q | rfl
        exacts [q, absurd b.symm e]
    · intro it it' y nx hy
      simp only [layout.Layout.plan_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      refine (spec_ok _).2 ⟨_, rfl, hy.trans (List.map_congr_left fun z _ => decide_eq_decide.2 ⟨?_, ?_⟩)⟩
      · rintro (⟨k', a, b⟩ | b)
        exacts [.inl ⟨k', by omega, b⟩, .inl ⟨k.val, by omega, hs ▸ b⟩]
      · rintro (⟨k', a, b⟩ | ⟨_, a, -⟩)
        · rcases Nat.lt_succ_iff_lt_or_eq.1 a with q | rfl
          exacts [.inl ⟨k', q, b⟩, .inr (hs ▸ b)]
        · omega
  · intro it it' y nx hy
    simp only [layout.Layout.plan_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hc ▸ hy⟩

end Refine.GlazeLasting.Coin
