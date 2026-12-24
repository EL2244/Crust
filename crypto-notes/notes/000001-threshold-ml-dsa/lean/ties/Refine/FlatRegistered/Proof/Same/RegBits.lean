-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.RegBases
/-! # The bits of the exponents -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Finset Rust Aggregate.Iop Refine.Aggregate Refine.Flat aggregate_flat_verify_registered
open Aggregate.Registered (Pub Mid base bits bitAt generator)
open Aggregate.Flat (cat eqR)
open Flat203.Reg (packed blockAt blockWeight atBits)
variable {n : ℕ} {p q : ℕ → L}

theorem power_zeros (n : ℕ) : Pt IsL (List.replicate n e.E.ZERO) n fun _ => 0 :=
  ⟨List.length_replicate, fun k hk => by rw [getElem!_pos _ _ (by rwa [List.length_replicate]), List.getElem_replicate]; exact toL_ZERO⟩
theorem add_at_bits_spec (sums : Slice e.E) (a : Usize) (v : U64) (w : Usize) (x : e.E) (h : Pt IsL sums.val 256 p)
    (hw : w.val ≤ 64) (ha : a.val + w.val ≤ 256) : registered.powers.plain.add_at_bits sums a v w x ⦃ r => Pt IsL r.val 256 fun k =>
      p k + if a.val ≤ k ∧ k < a.val + w.val ∧ v.val.testBit (k - a.val) then toL x else 0 ⦄ := by
  unfold registered.powers.plain.add_at_bits registered.powers.plain.add_at_bits_loop
  refine range_loop _ w.val (fun j s => Pt IsL s.val 256 fun k =>
    p k + if a.val ≤ k ∧ k < a.val + j ∧ v.val.testBit (k - a.val) then toL x else 0) _ _ _ rfl (by simp)
    (h.congr fun k _ => by rw [if_neg (by simp; omega), add_zero]) ?_ ?_
  · intro i it it' s hi e hs
    simp only [registered.powers.plain.add_at_bits_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨t, ht⟩
    have hb : t = 1#u64 ↔ v.val.testBit i.val = true := by
      rw [← Math.Field.shift_and_one, UScalar.eq_equiv, ht, UScalar.val_and, hu]; rfl
    split
    · have hl := hs.1
      step as ⟨j, hj⟩
      step as ⟨y, back, hy, hback⟩
      step as ⟨z, hz⟩
      refine ⟨_, rfl, ?_⟩
      have hg := hs.get (i := j.val) (by omega)
      rw [if_neg (by omega), add_zero] at hg
      rw [hback, Slice.set_val_eq]
      refine (hs.set (k := j.val) (y := p j.val + toL x) (by rw [IsL, hz, hy, hg])).congr fun k _ => ?_
      rw [Function.update_apply]
      split
      · subst k; rw [if_pos ⟨by omega, by omega, by simpa [hj] using hb.1 ‹_›⟩]
      · simp only [show k < a.val + (i.val + 1) ↔ k < a.val + i.val by omega]
    · refine (WP.spec_ok _).2 ⟨s, rfl, hs.congr fun k _ => ?_⟩
      by_cases c : k = a.val + i.val
      · subst c; rw [if_neg (by omega), if_neg fun c => ‹¬ _› (hb.2 (by simpa using c.2.2))]
      · simp only [show k < a.val + (i.val + 1) ↔ k < a.val + i.val by omega]
  · intro it s e hs
    simp only [registered.powers.plain.add_at_bits_loop.body, e, bind_tc_ok]
    exact ⟨s, rfl, hs⟩
theorem packed_step {w d : ℕ} {c : ℕ → ℕ} (h : ∀ u < d + 1, c u < 2 ^ w) (y z : L) (k : ℕ) :
    ((y + if (packed w c d).testBit k then z else 0) + if w * d ≤ k ∧ k < w * d + w ∧ (c d).testBit (k - w * d) then z else 0) =
      y + if (packed w c (d + 1)).testBit k then z else 0 := by
  obtain ⟨h1, h2⟩ := Flat203.Reg.packed_succ h k
  rw [h1]
  by_cases c1 : (packed w c d).testBit k
  · rw [if_neg (c := w * d ≤ k ∧ _) fun c => absurd (h2 c1) c.1.not_gt]; simp [c1]
  · simp [c1]
theorem add_ring_spec (sums : Slice e.E) {f y} (x : e.E) (h : Pt IsL sums.val 256 p) (hf : IsF f y) :
    registered.powers.plain.add_ring sums f x ⦃ r => Pt IsL r.val 256 fun k =>
      p k + if (packed 23 (A.coord y) 9).testBit k then toL x else 0 ⦄ := by
  have c := power_ring_bits
  unfold registered.powers.plain.add_ring registered.powers.plain.add_ring_loop
  refine range_loop _ 9 (fun j s => s.2 = f ∧ Pt IsL s.1.val 256 fun k =>
    p k + if (packed 23 (A.coord y) j).testBit k then toL x else 0) _ _ _ fq_DEGREE (by simp) ⟨rfl, by simpa [packed] using h⟩ ?_ ?_
  · rintro t it it' ⟨s, _⟩ ht e ⟨rfl, hs⟩
    simp only [registered.powers.plain.add_ring_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step with F_index _ t ht as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step with add_at_bits_spec s a v registered.RING_BITS x hs (by omega) (by rw [ha, c]; omega) as ⟨s', hs'⟩
    have hc : v.val = A.coord y t.val := by rw [hf.coord ht, hv, ← hu]; simp
    refine ⟨_, rfl, rfl, hs'.congr fun k _ => ?_⟩
    rw [ha, c, hc]
    exact packed_step (fun u _ => (A_ok.2.1 y u).trans (by norm_num)) ..
  · rintro it ⟨s, _⟩ e ⟨-, hs⟩
    simp only [registered.powers.plain.add_ring_loop.body, e, bind_tc_ok]
    exact ⟨s, rfl, hs⟩
theorem add_digest_spec (sums : Slice e.E) {f y} (x : e.E) (h : Pt IsL sums.val 256 p) (hf : IsG f y) :
    registered.powers.plain.add_digest sums f x ⦃ r => Pt IsL r.val 256 fun k =>
      p k + if (packed 41 (B.coord y) 5).testBit k then toL x else 0 ⦄ := by
  unfold registered.powers.plain.add_digest registered.powers.plain.add_digest_loop
  refine range_loop _ 5 (fun j s => s.2 = f ∧ Pt IsL s.1.val 256 fun k =>
    p k + if (packed 41 (B.coord y) j).testBit k then toL x else 0) _ _ _ fp_DEGREE (by simp) ⟨rfl, by simpa [packed] using h⟩ ?_ ?_
  · rintro t it it' ⟨s, _⟩ ht e ⟨rfl, hs⟩
    simp only [registered.powers.plain.add_digest_loop.body, e, bind_tc_ok, power_digest_bits]
    step as ⟨a, ha⟩
    step with Fp_index _ t ht as ⟨v, hv⟩
    have ha' : a.val = 41 * t.val := by simpa using ha
    step with add_at_bits_spec s a v 41#usize x hs (by simp) (by simp; omega) as ⟨s', hs'⟩
    have hc : v.val = B.coord y t.val := by rw [hf.coord ht, hv]
    refine ⟨_, rfl, rfl, hs'.congr fun k _ => ?_⟩
    rw [ha', hc]
    exact packed_step (fun u _ => (B_ok.2.1 y u).trans (by decide)) ..
  · rintro it ⟨s, _⟩ e ⟨-, hs⟩
    simp only [registered.powers.plain.add_digest_loop.body, e, bind_tc_ok]
    exact ⟨s, rfl, hs⟩

variable {u : ℕ → Fq} {v : ℕ → Fp}
/-- The bits of block β for the values x and y. -/
def blockOf (x : Fq) (y : Fp) (β : ℕ) : ℕ :=
  if β = 0 then packed 23 (A.coord x) 9 else packed 41 (B.coord (2 ^ (14 * (β - 1)) * y)) 5
theorem block_sums_spec (b : Usize) (hb : b.val < 4) (ws : Slice e.E) (ring : Slice fq.F) (digest : Slice fp.Fp)
    (hw : Pt IsL ws.val n p) (hr : Pt IsF ring.val n u) (hd : Pt IsG digest.val n v) :
    registered.powers.plain.block_sums b ws ring digest ⦃ r => Pt IsL r.val 256 fun k =>
      ∑ x ∈ range n, if (blockOf (u x) (v x) b.val).testBit k then p x else 0 ⦄ := by
  have c := power_digit_bits
  have l1 := hw.1
  have l2 := hr.1
  have l3 := hd.1
  unfold registered.powers.plain.block_sums registered.powers.plain.block_sums_loop
  step with power_block_bits as ⟨i, hi⟩
  step with one_shl i (by omega) as ⟨m, hm⟩
  step with alloc.vec.from_elem_spec e.E.Insts.CoreCloneClone e.E.ZERO m (clone_eq _) as ⟨s0, hs0, hl0⟩
  refine range_loop _ n (fun j s => Pt IsL s.val 256 fun k =>
    ∑ x ∈ range j, if (blockOf (u x) (v x) b.val).testBit k then p x else 0) _ _ _ (by simpa) (by simp) ?_ ?_ ?_
  · rw [hs0, hm, hi]
    exact power_zeros 256
  · intro x it it' s hx e hs
    simp only [registered.powers.plain.block_sums_loop.body, e, bind_tc_ok, alloc.vec.Vec.deref_mut, lift]
    split
    · have h0 : b.val = 0 := by scalar_tac
      step as ⟨f, hf⟩
      step with slice_get hw x hx as ⟨y, hy⟩
      step with add_ring_spec s.slice y hs (hf ▸ hr.get _) as ⟨s', hs'⟩
      exact ⟨_, rfl, hs'.congr fun k _ => by rw [sum_range_succ, hy, h0]; rfl⟩
    · have h0 : b.val ≠ 0 := by scalar_tac
      step as ⟨f, hf⟩
      step as ⟨j, hj⟩
      step as ⟨j1, hj1⟩
      step as ⟨z, hz⟩
      have h28 : 2 ^ j1.val ≤ 2 ^ 28 := Nat.pow_le_pow_right two_pos (by rw [hj1, hj, c]; omega)
      rw [Nat.one_shiftLeft, size64, Nat.mod_eq_of_lt (by omega)] at hz
      step with fp_scale_spec (hf ▸ hd.get _) z (by rw [hz, p_val]; omega) as ⟨f1, hf1⟩
      step with slice_get hw x hx as ⟨y, hy⟩
      step with add_digest_spec s.slice y hs hf1 as ⟨s', hs'⟩
      refine ⟨_, rfl, hs'.congr fun k _ => ?_⟩
      rw [sum_range_succ, hy, hz, hj1, hj, c, blockOf, if_neg h0, mul_comm (v x.val)]
      simp
  · intro it s e hs
    simp only [registered.powers.plain.block_sums_loop.body, e, bind_tc_ok]
    exact ⟨s, rfl, hs⟩
/-- The list holds 256 sums. -/
abbrev AreSums (s : alloc.vec.Vec e.E) (f : ℕ → L) : Prop := Pt IsL s.val 256 f
theorem part_sums_spec {R : Type} (rn : run.Runner R) (r0 : R) (place : Slice e.E) (ring : Slice fq.F) (digest : Slice fp.Fp)
    (w : fq.F × fp.Fp) {a b} (hp : Pt IsL place.val n p) (hr : Pt IsF ring.val n u) (hd : Pt IsG digest.val n v) (ha : IsF w.1 a)
    (hb : IsG w.2 b) (hn : n ≤ 31) : registered.powers.plain.part_sums rn r0 place ring digest w ⦃ r => Pt AreSums r.val 4 fun β k =>
      ∑ x ∈ range (2 ^ n), if (blockOf (a * eqR n u x) (b * eqR n v x) β).testBit k then eqv n p x else 0 ⦄ := by
  obtain ⟨w₁, w₂⟩ := w
  unfold registered.powers.plain.part_sums registered.powers.plain.part_sums_loop
  step with eq_table_spec place hp hn as ⟨ws, hws⟩
  step with fq_eq_table_scaled_spec ring hr ha hn as ⟨rs, hrs⟩
  step with fp_eq_table_scaled_spec digest hd hb hn as ⟨ds, hds⟩
  refine range_loop _ 4 (fun j s => Pt AreSums s.val j fun β k => ∑ x ∈ range (2 ^ n),
    if (blockOf (a * eqR n u x) (b * eqR n v x) β).testBit k then eqv n p x else 0) _ _ _ power_blocks (by simp) Pt.nil ?_ ?_
  · intro β it it' out hβ e ho
    simp only [registered.powers.plain.part_sums_loop.body, e, bind_tc_ok]
    have := ho.1
    step with block_sums_spec β hβ _ _ _ (pt_deref hws) (pt_deref hrs) (pt_deref hds) as ⟨s, hs⟩
    step as ⟨out', ho'⟩
    refine ⟨out', rfl, ?_⟩
    rw [ho']
    exact (ho.push hs).congr fun j _ => by rw [Function.update_eq_self]
  · intro it out e ho
    simp only [registered.powers.plain.part_sums_loop.body, e, bind_tc_ok]
    exact ⟨out, rfl, ho⟩

theorem block_weights_spec (bs : Slice e.E) (h : Pt IsL bs.val 32 p) :
    registered.powers.block_weights bs ⦃ r => Pt IsL r.val 4 (blockWeight p 24) ⦄ := by
  unfold registered.powers.block_weights registered.powers.block_weights_loop
  step with power_bases as ⟨b, hb⟩
  refine range_loop _ 24 (fun j s => Pt IsL s.val 4 (blockWeight p j)) _ _ _ hb (by simp) (power_zeros 4) ?_ ?_
  · intro g it it' s hg e hs
    simp only [registered.powers.block_weights_loop.body, e, bind_tc_ok]
    step with power_base_spec g hg as ⟨x, h1, _, _⟩
    have hx : x.block.val = (base g.val).1 := by rw [← h1]
    have := Flat203.Reg.base_lt g.val
    step as ⟨y, back, hy, hback⟩
    step with slice_get h g (by omega) as ⟨z, hz⟩
    step as ⟨t, ht⟩
    refine ⟨_, rfl, ?_⟩
    have hg' := hs.get (i := x.block.val) (by simp; omega)
    rw [hback, Array.set_val_eq]
    refine (hs.set (k := x.block.val) (y := blockWeight p g.val x.block.val + p g.val) (by rw [IsL, ht, hy, hg', hz])).congr
      fun k _ => ?_
    simp only [Function.update_apply, blockWeight, sum_range_succ, ← hx]
    split
    · subst k; simp
    · rw [if_neg (Ne.symm ‹_›), add_zero]
  · intro it s e hs
    simp only [registered.powers.block_weights_loop.body, e, bind_tc_ok]
    exact ⟨s, rfl, hs⟩
theorem blocks_weighed_spec (bl : Array e.E 4#usize) (ws : Slice e.E) (sums : Slice (alloc.vec.Vec e.E)) {f : ℕ → ℕ → L}
    (hb : Pt IsL bl.val 4 (blockWeight p 24)) (hw : Pt IsL ws.val 256 q) (hs : Pt AreSums sums.val 4 f) :
    registered.powers.weighed bl ws sums ⦃ r => toL r = Flat203.Reg.weighed p q f ⦄ := by
  unfold registered.powers.weighed registered.powers.weighed_loop
  refine range_loop _ 4 (fun j x => toL x = ∑ β ∈ range j, (∑ k ∈ range 256, q k * f β k) * blockWeight p 24 β) _ _ _
    power_blocks (by simp) (by simp [toL_ZERO]) ?_ ?_
  · intro β it it' x hβ e hx
    simp only [registered.powers.weighed_loop.body, e, bind_tc_ok]
    have := hs.1
    step as ⟨s, hs'⟩
    step with dot_spec ws _ hw (pt_deref (show AreSums s (f β.val) from hs' ▸ hs.get _)) as ⟨y, hy⟩
    step as ⟨z, hz⟩
    step as ⟨t, ht⟩
    step as ⟨r, hr⟩
    have := hb.get (i := β.val) (by simp; omega)
    exact ⟨r, rfl, by rw [hr, ht, hy, hz, this, hx, sum_range_succ, min_self]⟩
  · intro it x e hx
    simp only [registered.powers.weighed_loop.body, e, bind_tc_ok]
    exact ⟨x, rfl, hx⟩

theorem bit_sum_spec {R : Type} (rn : run.Runner R) (r0 : R) {t P} (ht : TreeIs t P) (c : link.tree.Bits) (ring : Slice fq.F)
    (digest : Slice fp.Fp) {ws} {o : Aggregate.Registered.Out Fq Fp} {b : Inner.Trees.BotOut L}
    (hc : Pt IsL c.row.val (P.e + 1) b.row ∧ Pt IsL c.word.val 7 b.word ∧ Pt IsL c.bit.val 6 b.bit)
    (hr : Pt IsF ring.val (P.n + 6) o.xz) (hd : Pt IsG digest.val (P.n + 6) o.yz) (hs : WeightsIs ws o) :
    registered.powers.bit_sum rn r0 t c ring digest ws ⦃ r =>
      b.BitHolds ((P.rows A B o).hx + 5) 7 (P.rows A B o).digit ↔ b.value = toL r ⦄ := by
  have := sizes_of ht.2.2.2.2
  have big := usize_big
  have c2 : registered.powers.LOG_BLOCK_WORDS.val = 2 := by simp [registered.powers.LOG_BLOCK_WORDS]
  have c4 : registered.link.LOG_NODE_ENTRIES.val = 4 := by simp [registered.link.LOG_NODE_ENTRIES]
  obtain ⟨h1, h2, h3⟩ := hc
  unfold registered.powers.bit_sum
  step with log_places_spec ht as ⟨e1, he1⟩
  step with log_nodes_spec ht as ⟨hx, hhx⟩
  refine WP.spec_bind (h2.vec_from _ (by omega)) fun s hs0 => ?_
  rw [c2] at hs0
  step with eq_table_spec s hs0 (by omega) as ⟨bs, hbs⟩
  step with block_weights_spec _ (pt_deref hbs) as ⟨bl, hbl⟩
  refine WP.spec_bind (h2.vec_upto _ (by omega)) fun s3 hs3 => ?_
  rw [c2] at hs3
  have l1 := (pt_deref h3).1
  have l2 := hs3.1
  step with joined_spec e.E.Insts.CoreMarkerCopy clone_eq (alloc.vec.Vec.deref c.bit) s3 (by simp only [Slice.length]; omega) as ⟨v1, hv1⟩
  step with eq_table_spec _ (pt_deref (hv1 ▸ (pt_deref h3).append hs3)) (by omega) as ⟨bt, hbt⟩
  refine WP.spec_bind (h1.vec_upto e1 (by omega)) fun s5 hs5 => ?_
  refine WP.spec_bind (hr.upto e1 (by omega)) fun s6 hs6 => ?_
  refine WP.spec_bind (hd.upto e1 (by omega)) fun s7 hs7 => ?_
  step with part_sums_spec rn r0 s5 s6 s7 _ hs5 hs6 hs7 hs.1 hs.2.1 (by omega) as ⟨en, hen⟩
  refine WP.spec_bind (h1.vec_upto hx (by omega)) fun s8 hs8 => ?_
  refine WP.spec_bind (hr.between _ e1 (by omega) (by omega)) fun s9 hs9 => ?_
  refine WP.spec_bind (hd.between _ e1 (by omega) (by omega)) fun s10 hs10 => ?_
  rw [c4, show e1.val - 4 = hx.val by omega] at hs9 hs10
  step with part_sums_spec rn r0 s8 s9 s10 _ hs8 hs9 hs10 hs.2.2.1 hs.2.2.2 (by omega) as ⟨re, hre⟩
  step with h1.vec_at e1 (by omega) as ⟨e2, g2⟩
  refine WP.spec_bind (Pt.between (s := c.row.slice) h1 hx e1 (by omega) (by omega)) fun s11 hs11 => ?_
  rw [show e1.val - hx.val = 4 by omega] at hs11
  step with eq_at_spec s11 0#usize hs11 (by omega) as ⟨e3, g3⟩
  step as ⟨rw', grw⟩
  step with h1.vec_at e1 (by omega) as ⟨e4, g4⟩
  step as ⟨e5, g5⟩
  step with blocks_weighed_spec bl _ _ hbl (pt_deref hbt) (pt_deref hen) as ⟨e6, g6⟩
  step as ⟨e7, g7⟩
  step with blocks_weighed_spec bl _ _ hbl (pt_deref hbt) (pt_deref hre) as ⟨e8, g8⟩
  step as ⟨e9, g9⟩
  step as ⟨r, hr'⟩
  have he : P.e - 4 + 4 = P.e := by omega
  have a1 : atBits (P.rows A B o) b.row P.e 0 = fun β k => ∑ x ∈ range (2 ^ P.e),
      if (blockOf (o.be₀ * eqR P.e o.xz x) (o.be₀' * eqR P.e o.yz x) β).testBit k then eqv P.e b.row x else 0 := by
    funext β k
    refine sum_congr rfl fun x hx' => ?_
    simp only [blockAt, blockOf, Pub.rows, zero_add, if_pos (mem_range.1 hx')]
    by_cases c0 : β = 0 <;> simp only [c0, if_true, if_false]
  have a2 : atBits (P.rows A B o) b.row (P.e - 4) (2 ^ P.e) = fun β k => ∑ x ∈ range (2 ^ (P.e - 4)),
      if (blockOf (o.be₁ * eqR (P.e - 4) (fun i => o.xz (4 + i)) x) (o.be₁' * eqR (P.e - 4) (fun i => o.yz (4 + i)) x) β).testBit k
      then eqv (P.e - 4) b.row x else 0 := by
    funext β k
    refine sum_congr rfl fun x _ => ?_
    simp only [blockAt, blockOf, Pub.rows, if_neg (Nat.le_add_right _ x).not_gt, Nat.add_sub_cancel_left]
    by_cases c0 : β = 0 <;> simp only [c0, if_true, if_false]
  rw [Flat203.Reg.bits_eq, hr', g9, g8, g7, g6, g5, g4, grw, g3, g2, he1, hhx, show (P.rows A B o).hx = P.e - 4 from rfl]
  simp only [he, a1, a2]
  rfl

end Refine.FlatRegistered.Code
