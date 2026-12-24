import Refine.Ogive.Proof.Circuit.WiresBase
/-! # The tables and kits that wires give -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Poly SignedPoly AllRed)
open Rime.Tie (vz In)
open Desk (vec_index slice_index vec_part part_get nats_get get_set)
open Chain (uadd umul window)
variable [X : ogive.Ext] {φ : Fns} {ρ : Row} {x : wires.Wires} {W : Wires} {s : ℕ}
namespace Wire
omit X in
theorem eight (h : IsWires ρ x W s) : 8#usize * x.w ⦃ r => r.val = W.J ⦄ := by
  have := h.count
  exact spec_mono (umul _ _ (by simp; omega)) fun r hr => by rw [hr, ← this.1]; rfl
omit X in
theorem lanes : nunatak.params.LANES.val = 16 := by unfold nunatak.params.LANES; rfl
theorem kit_at_spec (h : IsWires ρ x W s) (m : Usize) (hm : m.val < W.J) :
    wires.Wires.kit_at x m ⦃ r => r.val = 16 * (m.val % (W.J / 16)) + m.val / (W.J / 16) ∧ r.val < W.J ⦄ := by
  obtain ⟨-, ⟨k, hk⟩, c1, c2⟩ := h.count
  have l := lanes
  have e : W.J / 16 = k := by omega
  have k0 : 0 < k := by omega
  have a := Nat.mod_lt m.val k0
  have b : m.val / k < 16 := Nat.div_lt_of_lt_mul (by omega)
  unfold wires.Wires.kit_at
  refine spec_bind (eight h) fun i hi => ?_
  step as ⟨r, hr⟩
  replace hr : r.val = k := by rw [hr, hi, l, e]
  step as ⟨i1, h1⟩
  refine spec_bind (umul _ _ (by rw [l, h1, hr]; omega)) fun i2 h2 => ?_
  step as ⟨i3, h3⟩
  rw [l, h1, hr] at h2
  rw [hr] at h3
  exact spec_mono (uadd _ _ (by omega)) fun z hz => by rw [e]; omega
omit X in
theorem product_read (l : Slice (Array Usize 2#usize)) {P : List (ℕ × ℕ)} (h : l.val.map factorsOf = P) (a : Usize) (ha : a.val < P.length) :
    l.index_usize a ⦃ y => factorsOf y = P[a.val]! ⦄ := by
  subst h
  rw [List.length_map] at ha
  step as ⟨y, hy⟩
  simp [hy, ha]
/-- A bit as a byte. -/
def byteOf (b : Bool) : Fin 256 := if b then 1 else 0
omit X in
theorem byte_of {u : U8} {b : Bool} (h : u.val = b.toNat) : byte u = byteOf b := Fin.ext (by cases b <;> exact h)
omit X in
theorem mem_get {P : List (ℕ × ℕ)} {a : ℕ} (h : a < P.length) : P[a]! ∈ P := by rw [getElem!_pos P a h]; exact List.getElem_mem h

theorem factors_gate (h : IsWires ρ x W s) (hs : W.program.layers ≤ s) (side turn n : Usize) (h2 : side.val < 2) (ht : turn.val < 2)
    (hn : n.val < W.J) {t : ℕ} (hg : t < W.program.gates.length) (l : Slice (Array Usize 2#usize))
    (hl : l.val.map factorsOf = W.program.products t) (out : alloc.vec.Vec U8) (ho : out.val.length + 2 * (W.program.products t).length ≤ 2 ^ 30) :
    wires.Wires.factors_loop0_loop0_loop0 ⟨0#usize, l.len⟩ x.program.ops x.program.layer x.program.fresh x.program.layers x.program.gates
      x.program.masks x.program.verdicts x.program.none x.groups x.w x.values x.fresh x.blinds side turn out n l ⦃ r =>
      bytes r.val = bytes out.val ++ ((W.program.products t).flatMap fun y => if turn.val = 0 then
        [W.bit side.val y.1 n.val, W.bit side.val y.2 n.val] else [W.bit side.val y.2 n.val, W.bit side.val y.1 n.val]).map byteOf ⦄ := by
  have hc := h.sound
  have ll : l.val.length = (W.program.products t).length := by rw [← hl]; simp
  have top := hc.top _ (gate_at hc hg).1
  have := usize_big
  rw [List.map_flatMap, ← flat_range, ← ll]
  unfold wires.Wires.factors_loop0_loop0_loop0
  refine grow_loop (fun v : alloc.vec.Vec U8 => bytes v.val) _ _ l.len out ?_ ?_
  · intro a it it' v ha e room
    replace ha : a.val < (W.program.products t).length := by rw [← ll]; simpa using ha
    rw [flat_const _ _ 2 (fun _ _ => by split <;> rfl), show ∀ p q : List Bool, p.length = 2 → q.length = 2 →
      (List.map byteOf (if turn.val = 0 then p else q)).length = 2 from fun p q a b => by split <;> simpa, List.length_range] at room
    rotate_left; · rfl
    · rfl
    simp only [bytes_length, Slice.len_val, Slice.length, ll] at room
    obtain ⟨f1, f2, f3, f4⟩ := (factors_low hc hg).2 _ (mem_get ha)
    simp only [wires.Wires.factors_loop0_loop0_loop0.body, e, bind_tc_ok]
    have rd (j : Usize) (hj : j.val < 2) (y : Array Usize 2#usize) (hy : factorsOf y = (W.program.products t)[a.val]!) :
        (do let i ← y.index_usize j; wires.Wires.bit x i side n) ⦃ r => byte r = byteOf
          (W.bit side.val (if j.val = 0 then (W.program.products t)[a.val]!.1 else (W.program.products t)[a.val]!.2) n.val) ⦄ := by
      refine spec_bind (pair_read y j hj) fun i hi => ?_
      have ei : i.val = if j.val = 0 then (W.program.products t)[a.val]!.1 else (W.program.products t)[a.val]!.2 := by
        rw [hi, ← hy]
        split
        · rename_i c; rw [c]; rfl
        · rw [show j.val = 1 by omega]; rfl
      rw [← ei]
      refine spec_mono (bit_spec h i side n (by rw [ei]; split <;> omega) h2 hn (.inr (by rw [ei]; split <;> omega))) fun r => byte_of
    refine spec_bind (product_read l hl a ha) fun y hy => ?_
    rw [← bind_assoc_eq]
    refine spec_bind (rd turn ht y hy) fun u hu => ?_
    step as ⟨v1, h1⟩
    step as ⟨j, hj⟩
    refine spec_bind (product_read l hl a ha) fun y' hy' => ?_
    rw [← bind_assoc_eq]
    refine spec_bind (rd j (by omega) y' hy') fun u' hu' => ?_
    step as ⟨v2, h3⟩
    · rw [h1]; simp; omega
    refine ⟨_, rfl, ?_⟩
    rw [h3, h1, bytes_append, bytes_append, List.append_assoc]
    by_cases c : turn.val = 0
    · simp [hu, hu', c, show j.val = 1 by omega]
    · simp [hu, hu', c, show j.val = 0 by omega]
  · intro it it' v e
    simp [wires.Wires.factors_loop0_loop0_loop0.body, e]
omit X in
theorem blinds (h : IsWires ρ x W s) {side : ℕ} (h2 : side < 2) : (x.blinds.val[side]!).val.length = W.program.gates.length * x.w.val ∧
    W.program.gates.length * x.w.val ≤ 2 ^ 20 ∧ ∀ t n, cell (x.blinds.val[side]!).val x.w.val t n = W.eta side t n := by
  obtain ⟨a, -, -, g, -⟩ := sizes h
  obtain ⟨e1, e2⟩ := h.blind _ h2
  refine ⟨by rw [← e2, ← e1, bytes_length], (Nat.mul_le_mul g a).trans (by norm_num), fun t n => ?_⟩
  rw [Wires.eta, ← e1, ← h.count.1, cell_bitAt]
omit X in
theorem xor_bit {a b : U8} {p q : Bool} (h : a.val = p.toNat) (k : b.val = q.toNat) : (a ^^^ b).val = (p ^^ q).toNat := by
  rw [UScalar.val_xor, h, k]; cases p <;> cases q <;> rfl
omit X in
theorem and_bit {a b : U8} {p q : Bool} (h : a.val = p.toNat) (k : b.val = q.toNat) : (a &&& b).val = (p && q).toNat := by
  rw [UScalar.val_and, h, k]; cases p <;> cases q <;> rfl
theorem rest_spec (h : IsWires ρ x W s) (hs : W.program.layers ≤ s) (side t n : Usize) (h2 : side.val < 2)
    (ht : t.val < W.program.gates.length) (hn : n.val < W.J) : wires.Wires.rest x side t n ⦃ r => r.val = (if side.val = 0 then W.eta 0 t.val n.val else
      (W.program.products t.val).foldl (fun s y => s ^^ (W.bit 1 y.1 n.val && W.bit 1 y.2 n.val)) (W.eta 1 t.val n.val ^^ W.got 1 t.val n.val)).toNat ⦄ := by
  have hc := h.sound
  have := h.count.1
  obtain ⟨g1, g2, -⟩ := gate_at hc ht
  have top := hc.top _ g1
  obtain ⟨b1, b2, b3⟩ := blinds h h2
  have := block_le x.w.val ht
  unfold wires.Wires.rest
  refine spec_bind (pair_read _ side h2) fun w hw => spec_bind (umul _ _ (by omega)) fun i hi => spec_bind (Chain.udiv8 n) fun q hq => ?_
  refine spec_bind (uadd _ _ (by omega)) fun j hj => spec_bind (vec_index _ j (by rw [hw]; omega)) fun u hu => ?_
  simp only [lift, bind_tc_ok]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have hz : (b &&& 1#u8).val = (W.eta side.val t.val n.val).toNat := by
    rw [Rust.Scalar.and_low (k := 1) rfl, hb, ha, ← b3, cell, ← hq, ← hi, ← hj, ← hw, ← hu, Nat.testBit, Nat.one_and_eq_mod_two]
    rcases Nat.mod_two_eq_zero_or_one (u.val >>> (n.val % 8)) with e | e <;> simp [e]
  split
  swap
  · rename_i c
    have c : side.val = 0 := by scalar_tac
    rw [spec_ok, if_pos c, hz, c]
  rename_i c
  subst c
  refine spec_bind (products_spec h.program hc t ht) fun l hl => spec_bind (gate_read h t ht) fun g hg => ?_
  refine spec_bind (bit_spec h g 1#usize n (hg ▸ g1) h2 hn (.inl (hg ▸ g2))) fun y hy => ?_
  rw [hg, bit_gate hc _ _ ht] at hy
  have ll : l.val.length = (W.program.products t.val).length := by rw [← hl]; simp
  rw [if_neg (by simp)]
  unfold wires.Wires.rest_loop
  refine index_loop _ (fun k (r : U8) => r.val = (((W.program.products t.val).take k).foldl
    (fun s y => s ^^ (W.bit 1 y.1 n.val && W.bit 1 y.2 n.val)) (W.eta 1 t.val n.val ^^ W.got 1 t.val n.val)).toNat) _ _ _ _ (by simp)
    (xor_bit hz hy) ?_ ?_
  · intro a it it' v ha e hv
    replace ha : a.val < (W.program.products t.val).length := by rw [← ll]; simpa using ha
    obtain ⟨f1, f2, f3, f4⟩ := (factors_low hc ht).2 _ (mem_get ha)
    simp only [wires.Wires.rest_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (product_read l hl a ha) fun p hp => spec_bind (pair_read p 0#usize (by simp)) fun i0 h0 => ?_
    have e0 : i0.val = (W.program.products t.val)[a.val]!.1 := by rw [h0, ← hp]; rfl
    refine spec_bind (bit_spec h i0 1#usize n (e0 ▸ f1) h2 hn (.inr (by rw [e0]; omega))) fun u0 k0 => ?_
    refine spec_bind (product_read l hl a ha) fun p' hp' => spec_bind (pair_read p' 1#usize (by simp)) fun i1 h1 => ?_
    have e1 : i1.val = (W.program.products t.val)[a.val]!.2 := by rw [h1, ← hp']; rfl
    refine spec_bind (bit_spec h i1 1#usize n (e1 ▸ f2) h2 hn (.inr (by rw [e1]; omega))) fun u1 k1 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem ha, List.foldl_append, ← getElem!_pos (W.program.products t.val) a.val ha]
    rw [e0] at k0; rw [e1] at k1
    exact xor_bit hv (and_bit k0 k1)
  · intro it it' v e hv
    simp only [wires.Wires.rest_loop.body, e, bind_tc_ok]
    rw [show (Slice.len l).val = (W.program.products t.val).length by simp [ll], List.take_length] at hv
    exact (spec_ok _).2 ⟨_, rfl, hv⟩
theorem gather_spec (h : IsWires ρ x W s) (hs : W.program.layers < s) (l : Slice Usize) (hl : l.val.length ≤ 128)
    (hm : ∀ y ∈ nats l.val, y < W.program.ops.length) (side n : Usize) (h2 : side.val < 2) (hn : n.val < W.J) :
    wires.Wires.gather x l side n ⦃ r => r.val = W.gather (nats l.val) side.val n.val ∧ r.val < 2 ^ l.val.length ⦄ := by
  unfold wires.Wires.gather wires.Wires.gather_loop
  refine index_loop _ (fun k (r : U128) => r.val = ∑ v ∈ Finset.range k, if W.bit side.val (nats l.val)[v]! n.val then 2 ^ v else 0) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro v it it' y hv e hy
    replace hv : v.val < l.val.length := by simpa using hv
    simp only [wires.Wires.gather_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (slice_index l v hv) fun i hi => ?_
    have ei : i.val = (nats l.val)[v.val]! := by rw [hi, word_get _ hv]
    have lt : i.val < W.program.ops.length := hm _ (by rw [ei, getElem!_pos (nats l.val) v.val (by simpa)]; exact List.getElem_mem _)
    refine spec_bind (bit_spec h i side n lt h2 hn (.inr ((h.sound.top _ lt).trans_lt hs))) fun u hu => ?_
    refine spec_bind (UScalar.ShiftLeft_spec _ v _ (by simp; omega) rfl) fun z ⟨hz, _⟩ => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have p : 2 ^ v.val < 2 ^ 128 := Nat.pow_lt_pow_right (by decide) (by omega)
    have ez : z.val = (W.bit side.val i.val n.val).toNat * 2 ^ v.val := by
      rw [hz, Rust.Scalar.size_eq, show (core.convert.num.FromU128U8.from u).val = u.val by simp, hu, Nat.shiftLeft_eq]
      refine Nat.mod_eq_of_lt ?_
      cases W.bit side.val i.val n.val
      · simp
      · simpa using p
    rw [Rust.Scalar.or_high (hy ▸ (bits_sum _ _).1) ez, Finset.sum_range_succ, hy, ← ei]
    cases W.bit side.val i.val n.val <;> simp
  · intro it it' y e hy
    simp only [wires.Wires.gather_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, by simpa [Wires.gather] using hy, ?_⟩
    rw [hy]; exact (bits_sum _ _).1
end Wire
open Wire
theorem wires_count_spec (h : IsWires ρ x W s) : wires.Wires.count x ⦃ r => r.val = W.J ⦄ := eight h
theorem wires_len_spec (h : IsWires ρ x W s) (layer : Usize) : wires.Wires.len x layer ⦃ r => r.val = W.len layer.val ⦄ := by
  obtain ⟨a, -, -, g, -⟩ := sizes h
  have := W.program.width_le layer.val
  unfold wires.Wires.len
  refine spec_bind (program_width_spec h.program h.sound layer) fun i hi => spec_mono (umul _ _ ?_) fun r hr => ?_
  · exact lt_of_le_of_lt (Nat.mul_le_mul (show i.val ≤ 2048 by omega) a) (by norm_num)
  · rw [hr, hi, Wires.len, ← h.count.1, Nat.mul_div_cancel_left _ (by decide)]
theorem shape_spec (h : IsWires ρ x W s) : wires.Wires.shape x ⦃ r => nats r.products.val = W.shape ⦄ := by
  have hc := h.sound
  obtain ⟨-, -, -, g, g', -⟩ := sizes h
  have len := (wires_lengths W h.count.2.1 0 0 0).2.2.2.2.2.2
  have big : W.J / 16 * W.program.gates.length ≤ 256 * 2048 := Nat.mul_le_mul (by have := h.count; omega) g
  have := usize_big
  have l := lanes
  unfold wires.Wires.shape
  refine spec_bind (eight h) fun i hi => ?_
  step as ⟨r, hr⟩
  rw [hi, l] at hr
  refine spec_bind (Pₘ := fun v => nats v.val = W.shape) ?_ fun v hv => (spec_ok _).2 hv
  unfold wires.Wires.shape_loop0
  rw [Wires.shape, ← hr] at len ⊢
  rw [← hr] at big
  refine grow_loop (fun v : alloc.vec.Vec U32 => nats v.val) _ _ r _ ?_ ?_
  · intro m it it' v hm e room
    rw [len] at room
    simp only [wires.Wires.shape_loop0.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := fun z => nats z.val = nats v.val ++ _) ?_ fun z hz => (spec_ok _).2 ⟨_, rfl, hz⟩
    unfold wires.Wires.shape_loop0_loop0
    refine spec_mono (grow_loop (fun v : alloc.vec.Vec U32 => nats v.val) _ (fun t => [2 * (W.program.products t).length]) _ v ?_ ?_) ?_
    · intro t it it' u ht e room'
      replace ht : t.val < W.program.gates.length := by simpa [g'] using ht
      rw [flat_const _ _ 1 (by simp)] at room'
      simp only [wires.Wires.shape_loop0_loop0.body, e, bind_tc_ok, lift]
      refine spec_bind (products_spec h.program hc t ht) fun p hp => ?_
      have lp : p.val.length = (W.program.products t.val).length := by rw [← hp]; simp
      have := (factors_low hc ht).1
      have c : (UScalar.cast .U32 (Slice.len p)).val = p.val.length := by rw [UScalar.cast_val_eq]; simp; omega
      step as ⟨k, hk⟩
      step as ⟨w, hw⟩
      · simp [g'] at room room'; omega
      exact ⟨_, rfl, by rw [hw, nats_append, ← lp, ← c, ← hk]; rfl⟩
    · intro it it' u e
      simp [wires.Wires.shape_loop0_loop0.body, e]
    · intro z hz
      rw [hz, alloc.vec.Vec.len_val, alloc.vec.Vec.length, g', upTo, List.map_eq_flatMap]
  · intro it it' v e
    simp [wires.Wires.shape_loop0.body, e]
theorem factors_spec (h : IsWires ρ x W s) (hs : W.program.layers ≤ s) (side turn : Usize) (h2 : side.val < 2) (ht : turn.val < 2) :
    wires.Wires.factors x side turn ⦃ r => Same r (W.factors side.val turn.val) ⦄ := by
  have hc := h.sound
  obtain ⟨-, -, -, g, g', -⟩ := sizes h
  obtain ⟨-, -, len, -, -, l2, -⟩ := wires_lengths W h.count.2.1 0 side.val turn.val
  have sl := hc.sizes.2.2.2.2.1
  have : W.J / 16 * W.program.slots ≤ 256 * 2 ^ 16 := Nat.mul_le_mul (by have := h.count; omega) sl
  unfold wires.Wires.factors
  refine spec_bind (eight h) fun i hi => spec_bind (slots_spec h.program hc) fun k hk => spec_bind (umul _ _ ?_) fun _ _ => ?_
  · exact lt_of_le_of_lt (Nat.mul_le_mul (show i.val ≤ 4096 by have := h.count; omega) (hk ▸ sl)) (by norm_num)
  simp only [wiped_new, bind_tc_ok]
  refine spec_bind (eight h) fun J hJ => ?_
  unfold wires.Wires.factors_loop0
  simp only [Same]
  rw [Wires.factors, Wires.byLane, List.map_flatMap, ← hJ]
  rw [Wires.factors, Wires.byLane, List.map_flatMap, ← hJ] at len
  refine grow_loop (fun v : alloc.vec.Vec U8 => bytes v.val) _ _ J _ ?_ ?_
  · intro m it it' v hm e room
    rw [len, l2] at room
    simp only [wires.Wires.factors_loop0.body, e, bind_tc_ok]
    refine spec_bind (kit_at_spec h m (hJ ▸ hm)) fun n ⟨hn, hn'⟩ => ?_
    refine spec_bind (Pₘ := fun z => bytes z.val = bytes v.val ++ _) ?_ fun z hz => (spec_ok _).2 ⟨_, rfl, hz⟩
    rw [hJ, ← hn, List.map_flatMap] at room ⊢
    rw [show W.program.gates.length = (alloc.vec.Vec.len x.program.gates).val by simp [g']] at room ⊢
    unfold wires.Wires.factors_loop0_loop0
    refine grow_loop (fun v : alloc.vec.Vec U8 => bytes v.val) _ _ _ v ?_ ?_
    · intro t it it' u ht' e room'
      replace ht' : t.val < W.program.gates.length := by simpa [g'] using ht'
      simp only [wires.Wires.factors_loop0_loop0.body, e, bind_tc_ok]
      have := (factors_low hc ht').1
      refine spec_bind (products_spec h.program hc t ht') fun p hp => ?_
      refine spec_bind (factors_gate h hs side turn n h2 ht hn' ht' p hp u ?_) fun z hz => (spec_ok _).2 ⟨_, rfl, hz⟩
      simp only [bytes_length, with_capacity_val, List.length_nil] at room room'
      omega
    · intro it it' u e
      simp [wires.Wires.factors_loop0_loop0.body, e]
  · intro it it' v e
    simp [wires.Wires.factors_loop0.body, e]
theorem rests_spec (h : IsWires ρ x W s) (hs : W.program.layers ≤ s) (side : Usize) (h2 : side.val < 2) :
    wires.Wires.rests x side ⦃ r => Same r (W.rests side.val) ⦄ := by
  obtain ⟨-, -, -, g, g', -⟩ := sizes h
  obtain ⟨-, -, -, len, -, -, l2⟩ := wires_lengths W h.count.2.1 0 side.val 0
  have big : W.J / 16 * W.program.gates.length ≤ 256 * 2048 := Nat.mul_le_mul (by have := h.count; omega) g
  have := usize_big
  unfold wires.Wires.rests
  refine spec_bind (eight h) fun i hi => spec_bind (umul _ _ ?_) fun _ _ => ?_
  · exact lt_of_le_of_lt (Nat.mul_le_mul (show i.val ≤ 4096 by have := h.count; omega) (show _ ≤ 2048 by simpa [g'])) (by norm_num)
  simp only [wiped_new, bind_tc_ok]
  refine spec_bind (eight h) fun J hJ => ?_
  unfold wires.Wires.rests_loop0
  simp only [Same]
  rw [Wires.rests, Wires.byLane, List.map_flatMap, ← hJ]
  rw [Wires.rests, Wires.byLane, List.map_flatMap, ← hJ] at len
  refine grow_loop (fun v : alloc.vec.Vec U8 => bytes v.val) _ _ J _ ?_ ?_
  · intro m it it' v hm e room
    rw [len, l2] at room
    simp only [wires.Wires.rests_loop0.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := fun z => bytes z.val = bytes v.val ++ _) ?_ fun z hz => (spec_ok _).2 ⟨_, rfl, hz⟩
    rw [hJ, List.map_flatMap] at room ⊢
    rw [show W.program.gates.length = (alloc.vec.Vec.len x.program.gates).val by simp [g']] at room big ⊢
    unfold wires.Wires.rests_loop0_loop0
    refine grow_loop (fun v : alloc.vec.Vec U8 => bytes v.val) _ _ _ v ?_ ?_
    · intro t it it' u ht' e room'
      replace ht' : t.val < W.program.gates.length := by simpa [g'] using ht'
      simp only [wires.Wires.rests_loop0_loop0.body, e, bind_tc_ok]
      refine spec_bind (kit_at_spec h m (hJ ▸ hm)) fun n ⟨hn, hn'⟩ => spec_bind (rest_spec h hs side t n h2 ht' hn') fun y hy => ?_
      step as ⟨z, hz⟩
      · simp only [bytes_length, with_capacity_val, List.length_nil, List.length_map, List.length_singleton] at room room'
        omega
      exact ⟨_, rfl, by rw [hz, bytes_append, ← hn, bytes_cons, byte_of hy]; rfl⟩
    · intro it it' u e
      simp [wires.Wires.rests_loop0_loop0.body, e]
  · intro it it' v e
    simp [wires.Wires.rests_loop0.body, e]
theorem kits_spec (h : IsWires ρ x W s) (hs : W.program.layers < s) :
    wires.Wires.kits x ⦃ r => List.Forall₂ IsKit r.val W.kits ⦄ := by
  have hc := h.sound
  have em : nats x.program.masks.deref.val = W.program.masks := by rw [← h.program.1, deref_val]; rfl
  have ev : nats x.program.verdicts.deref.val = W.program.verdicts := by rw [← h.program.1, deref_val]; rfl
  have lm : x.program.masks.deref.val.length ≤ 7 := by rw [← nats_length, em]; exact hc.sizes.2.2.2.2.2.1
  have lv : x.program.verdicts.deref.val.length ≤ 128 := by rw [← nats_length, ev]; exact hc.sizes.2.2.2.2.2.2.1
  have m (side n : Usize) := gather_spec h hs x.program.masks.deref (by omega) (fun y hy => hc.ends y (List.mem_append_left _ (em ▸ hy))) side n
  have v (side n : Usize) := gather_spec h hs x.program.verdicts.deref lv (fun y hy => hc.ends y (List.mem_append_right _ (ev ▸ hy))) side n
  rw [em] at m; rw [ev] at v
  have low (y : U128) (hy : y.val < 2 ^ x.program.masks.deref.val.length) : (UScalar.cast .U8 y).val = y.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (hy.trans_le (Nat.pow_le_pow_right (by decide) (by simp only [UScalarTy.numBits]; omega)))
  have := usize_big; have := h.count
  unfold wires.Wires.kits
  refine spec_bind (eight h) fun _ _ => ?_
  simp only [wiped_new, bind_tc_ok]
  refine spec_bind (eight h) fun J hJ => ?_
  unfold wires.Wires.kits_loop
  rw [Wires.kits, ← hJ]
  refine index_loop _ (fun k (r : alloc.vec.Vec pool.Kit) => List.Forall₂ IsKit r.val (upTo k fun n =>
    ⟨(W.gather W.program.masks 0 n, W.gather W.program.masks 1 n), (W.gather W.program.verdicts 0 n, W.gather W.program.verdicts 1 n)⟩))
    _ _ _ _ (by simp) (by simp [upTo]) ?_ ?_
  · intro n it it' out hn e ho
    have := ho.length_eq
    rw [upTo_length] at this
    simp only [wires.Wires.kits_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (m 0#usize n (by simp) (by omega)) fun a ⟨a1, a2⟩ => spec_bind (m 1#usize n (by simp) (by omega)) fun b ⟨b1, b2⟩ => ?_
    refine spec_bind (v 0#usize n (by simp) (by omega)) fun c ⟨c1, _⟩ => spec_bind (v 1#usize n (by simp) (by omega)) fun d ⟨d1, _⟩ => ?_
    step as ⟨z, hz⟩
    refine ⟨_, rfl, ?_⟩
    rw [hz, upTo_succ]
    exact List.rel_append ho (.cons ⟨by simp [nats, low a a2, low b b2, a1, b1], by simp [nats, c1, d1]⟩ .nil)
  · intro it it' out e ho
    simp only [wires.Wires.kits_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ho⟩
end Refine.Ogive
