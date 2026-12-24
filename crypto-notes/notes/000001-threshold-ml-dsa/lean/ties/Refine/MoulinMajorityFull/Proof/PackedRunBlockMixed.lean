import Refine.MoulinMajorityFull.Proof.PackedProgMixed
import Refine.MoulinMajorityFull.Proof.PackedRunBlockCovers
import Refine.MoulinMajorityFull.Proof.PackedRunBlockNamed
open Common Refine.MoulinMajorityFull.Packed Moulin MoulinMajority.Packed
open moulin_majority_full.dist
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Function Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
open Classical
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V : Dealt} {vq : ℕ → Fq} {cov : ℕ → Fp} {γ : ℕ → Broadcast G} {mw ms : Prog}
  {p : packed.program.Packed}

theorem mixed_loop_spec (y : Std.Array program.Wires 22#usize) (la : alloc.vec.Vec program.Wires) (hl : la.val.length = 14)
    {xs ys : alloc.vec.Vec program.Wires} (hx : xs.val = []) (hy : ys.val = []) :
    packed.prepare.block_mixed_loop ⟨0#usize, SIGNS⟩ y la xs ys ⦃ z => z.1.val = la.val ∧ z.2.val = y.val.take 14 ⦄ := by
  unfold packed.prepare.block_mixed_loop SIGNS
  refine span_loop _ (fun k (z : alloc.vec.Vec program.Wires × alloc.vec.Vec program.Wires) => z.1.val = la.val.take k ∧ z.2.val = y.val.take k)
    _ _ _ _ (by simp) ⟨by simp [hx], by simp [hy]⟩ ?_ ?_
  · rintro i it it' ⟨u, v⟩ _ hi e ⟨I, J⟩
    have hi : i.val < 14 := hi
    have lu : u.val.length ≤ 14 := by rw [show u.val = _ from I]; simp; omega
    have lv : v.val.length ≤ 14 := by rw [show v.val = _ from J]; simp; omega
    simp only [packed.prepare.block_mixed_loop.body, e, bind_tc_ok]
    step as ⟨w, hw⟩
    step as ⟨u1, hu1⟩
    step as ⟨w1, hw1⟩
    step as ⟨v1, hv1⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [hu1, show u.val = _ from I, hw, List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
    · rw [hv1, show v.val = _ from J, hw1, List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]; rfl
  · rintro it it' ⟨u, v⟩ e ⟨I, J⟩
    simp only [packed.prepare.block_mixed_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I.trans (List.take_of_length_le (by simp [hl])), J⟩

theorem allWired_snoc {c m n f g} {l : List program.Wires} {w} (h : AllWired c m l n f) (hw : Wired c m w n g) :
    AllWired c m (l ++ [w]) n fun i => if i < l.length then f i else g := fun i hi => by
  dsimp only
  by_cases e : i < l.length
  · rw [List.getElem_append_left e, if_pos e]; exact h i e
  · rw [List.getElem_append_right (by omega), if_neg e]; simpa using hw

theorem block_mixed_spec (ht : Ok t) (h3 : Packed.Test t γ 3) (h : Packed.Is p t seat keeps V vq cov γ 5 mw ms) {o : ℕ} (cc b : Usize)
    (hc : cc.val = polysPerUnit t) (hb : b.val < t.attempts / 4) (hl : Leads t (γ 3) 5 .Mixed o b.val p)
    (hn : mw.count = placesTo t 5 + 44 * polysPerUnit t * b.val) {x y : Std.Array program.Wires 22#usize} {X Y lb lc : ℕ → Fp}
    (hx : RunsAt mw x X (44 * polysPerUnit t) b.val) (hy : RunsAt mw y Y (44 * polysPerUnit t) b.val) {sums : Std.Array program.Masked 3#usize}
    (h0 : Circ.Holds mw (sums.val[0]'(by simp)).values (44 * polysPerUnit t) fun _ => lb) (h1 : Circ.Holds mw (sums.val[1]'(by simp)).values (44 * polysPerUnit t) fun _ => lc)
    (sp : Space mw (64 * (44 * polysPerUnit t))) :
    packed.prepare.block_mixed p x y sums cc b ⦃ r => ∃ mw', Packed.Is r.2 t seat keeps V vq cov γ 5 mw' ms ∧
      Did (ptsW t V) p.wide mw r.2.wide mw' (64 * (44 * polysPerUnit t))
        ((List.range (44 * polysPerUnit t)).map fun q => (halfSigns X Y (44 * polysPerUnit t) b.val q Nonce.M ++ [(lb q, lc q)], 0)) 0 0 ∧
      mw'.kept = mw.kept ∧ Leads t (γ 3) 5 .Mixed o (b.val + 1) r.2 ∧ r.2.summed = p.summed ∧ r.2.reads = p.reads ∧
      (wv r.1).listed = 0 ∧ mw'.Has (wv r.1) (44 * polysPerUnit t)
        fun ys j => V false (mixAt t (44 * polysPerUnit t * b.val + j)) + ys (mw.count + j) ⦄ := by
  have F := ht.facts
  have := F.c_le; have := F.c_pos
  have f := h.wide.2.1
  have d0 := Did.refl h.wide.1 f 0
  unfold packed.prepare.block_mixed
  refine spec_bind (head_runs x) fun s hs => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (half_row _ _ dist_rows.1) fun v hv => ?_
  refine spec_bind (scaled_spec h.wide.1 f s _ (hx.wired d0.went 0 hs.2) (by rw [hs.1]; exact hv) (sp.mono (by rw [hs.1]; omega))) ?_
  rintro ⟨la, c1⟩ ⟨m1, d1, k1, l1, w1⟩
  rw [hs.1] at d1 l1
  have e14 : SIGNS.val = 14 := by unfold SIGNS; rfl
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  refine spec_bind (mixed_loop_spec y la l1 rfl rfl) ?_
  rintro ⟨xs, ys⟩ ⟨ex, ey⟩
  dsimp only at ex ey l1 w1
  have lx : xs.val.length = 14 := ex ▸ l1
  have ly : ys.val.length = 14 := by rw [ey]; simp
  step as ⟨s0, hs0⟩
  step as ⟨xs2, hxs2⟩
  step as ⟨s1, hs1⟩
  step as ⟨ys2, hys2⟩
  have W1 := allWired_snoc (ex ▸ w1) (hs0 ▸ Wired.of_holds (h0.grows d1.went.grows) c1)
  have W2 := allWired_snoc (hy.wired d1.went (s := ys.val) 0 fun j hj => ⟨by simp; omega, by simp [ey]⟩)
    (hs1 ▸ Wired.of_holds (h1.grows d1.went.grows) c1)
  rw [← hxs2, lx] at W1
  rw [← hys2, ly] at W2
  refine spec_bind (by_value_spec d1.went.is d1.went.fine _ (e := 15) (by simp [alloc.vec.Vec.deref, hxs2, lx]) (by omega) (deref_wired W1)
    (sp.rest d1 (by omega))) ?_
  rintro ⟨x3, c2⟩ ⟨m2, d2, k2, w2⟩
  have D2 := d1.trans d2
  refine spec_bind (by_value_spec d2.went.is d2.went.fine _ (e := 15) (by simp [alloc.vec.Vec.deref, hys2, ly]) (by omega)
    (deref_wired (W2.went d2.went)) (sp.rest D2 (by omega))) ?_
  rintro ⟨y3, c3⟩ ⟨m3, d3, k3, w3⟩
  have D3 := D2.trans d3
  refine spec_bind (mixing_places_spec ht h.layout.width cc b hc hb) fun at' hat => ?_
  have ea : (alloc.vec.Vec.deref at').val.map (·.val) = blockCovers t (γ 3) 5 b.val := by
    rw [show (alloc.vec.Vec.deref at').val = at'.val by simp [alloc.vec.Vec.deref]]
    refine hat.trans (List.map_congr_left fun j hj => ?_)
    rw [coverOf, if_pos ⟨rfl, block_lt ht hb (List.mem_range.1 hj)⟩]
  have la' : (alloc.vec.Vec.deref at').val.length = 44 * polysPerUnit t := by simpa [blockCovers] using congrArg List.length ea
  have I3 := is_went h D3.went
  have L3 := hl.went h D3.went
  have fr := L3.fresh ht h3 (.inl rfl) hb
  obtain ⟨pre, fP, B⟩ := products_calls d3.went.fine (per := 15) (w2.went d3.went) w3 (by omega) (by omega)
  have C3 : m3.count = mw.count := D3.count.1
  refine spec_mono (mixed_spec I3 (w2.went d3.went).isW w3.isW _ ⟨ea ▸ fr.1, fun a ha => ⟨?_, fr.2 _ (ea ▸ List.mem_map_of_mem ha)⟩⟩
    ⟨la' ▸ pre, by omega, by
      have s3 := sp.rest D3 (k' := 20 * (44 * polysPerUnit t)) (by omega)
      rw [la', (w2.went d3.went).len]
      exact ⟨s3.1.mono (by omega), by have := s3.2.1; omega, by have := s3.2.2; omega⟩⟩) ?_
  · have : a.val ∈ blockCovers t (γ 3) 5 b.val := ea ▸ List.mem_map_of_mem ha
    obtain ⟨j, hj, e⟩ := List.mem_map.1 this
    have lt := block_lt ht hb (List.mem_range.1 hj)
    rw [← e, coverOf, if_pos ⟨rfl, lt⟩]
    exact F.mixAt_lt lt
  rintro ⟨w, p4⟩ ⟨i4, w4, e4, g4, s4, -, a4, n4, h4⟩
  rw [la'] at i4 w4 g4 a4 h4
  rw [ea] at i4 w4 g4 n4 h4
  set P := m3.showProducts (wv x3) (wv y3) none (44 * polysPerUnit t) with hP
  have lm : (maskWires t (blockCovers t (γ 3) 5 b.val)).length = 44 * polysPerUnit t := by simp [maskWires, blockCovers]
  have q4 : P.2.Quiet (((P.2.list (maskWires t (blockCovers t (γ 3) 5 b.val))).2.unmasked
    (P.2.list (maskWires t (blockCovers t (γ 3) 5 b.val))).1 P.1).2) := ⟨rfl, rfl⟩
  have a5 := list_adds fP (maskWires t (blockCovers t (γ 3) 5 b.val))
  have g5 := (a5.trans (lanes_adds a5.fine (l := [((P.2.list (maskWires t (blockCovers t (γ 3) 5 b.val))).1, .one),
    (Wv.rep (P.2.list (maskWires t (blockCovers t (γ 3) 5 b.val))).2.one
      (P.2.list (maskWires t (blockCovers t (γ 3) 5 b.val))).1.len, .shown P.1.1)]) rfl)).grows
  have D4 := Did.mk (k := 19 * (44 * polysPerUnit t)) (a := 0) (b := 0) ⟨i4.wide.1, e4, g4.mono (by omega), i4.wide.2.1⟩
    (fun zs => ((q4.boards fP g5).1.trans (List.append_nil _)).trans (B.1 zs)) ⟨rfl, rfl⟩
    ⟨q4.count.trans (B.2.1.trans (by rw [List.length_map, List.length_range])), by rw [List.length_map, List.length_range]; omega⟩ (q4.products.le.trans (B.2.2.le.trans (by omega)))
  refine ⟨_, i4, (D3.trans D4).cast (by omega) ?_ rfl rfl, by rw [← k1, ← k2, ← k3]; rfl,
    L3.snoc I3.wide.1 (C3.trans hn) s4.next a4 n4 nofun, s4.summed, s4.reads, by rw [← w4.1]; rfl, w4.1 ▸ h4.congr fun zs j hj => ?_⟩
  · simp only [List.nil_append]
    refine List.map_congr_left fun q _ => congrArg (·, _) ?_
    rw [List.range_succ (n := 14), List.map_append, List.map_singleton, (pair_at (by omega : 14 < 15)).1, (pair_at (by omega : 14 < 15)).2,
      if_neg (lt_irrefl _), if_neg (lt_irrefl _), halfSigns]
    congr 1
    refine List.map_congr_left fun r hr => ?_
    have hr := List.mem_range.1 hr
    rw [(pair_at (by omega : r < 15)).1, (pair_at (by omega : r < 15)).2, if_pos hr, if_pos hr, Nat.zero_add]; rfl
  · have := congrArg (·.getD j 0) ea
    have hj' := la' ▸ hj
    rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getD_eq_getElem _ _ (by simpa [blockCovers] using hj)] at this
    simp only [List.getElem_map, blockCovers, List.getElem_range] at this
    rw [C3, List.getD_eq_getElem _ _ hj', this, coverOf, if_pos ⟨rfl, block_lt ht hb hj⟩]
end Refine.MoulinMajorityFull.PackedRun
