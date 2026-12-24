import Refine.Ogive.Proof.Circuit.WiresRead
/-! # The bits that a party sends for its gates -/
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
theorem testBit_xor (a b : U8) (k : ℕ) : (a ^^^ b).val.testBit k = (a.val.testBit k ^^ b.val.testBit k) := by rw [UScalar.val_xor, Nat.testBit_xor]
omit X in
theorem testBit_and (a b : U8) (k : ℕ) : (a &&& b).val.testBit k = (a.val.testBit k && b.val.testBit k) := by rw [UScalar.val_and, Nat.testBit_and]
omit X in
theorem slice_set (out : Slice U8) (b : Usize) (u : U8) (h : b.val < out.val.length) : out.update b u ⦃ r => r.val = out.val.set b.val u ⦄ :=
  spec_mono (Slice.update_spec out b u h) fun r hr => by rw [hr]; simp
/-- The bytes u hold the bits f. -/
def Spells (u : List U8) (w : ℕ) (f : ℕ → Bool) : Prop := u.length = w ∧ ∀ n < 8 * w, (u[n / 8]!).val.testBit (n % 8) = f n
theorem product_spec (v : alloc.vec.Vec U8) (w a ah b bh : Usize) (out : Slice U8) {f : ℕ → Bool} (ho : Spells out.val w.val f)
    {i j : ℕ} (h1 : a.val = 2 * i * w.val) (h2 : ah.val = (2 * i + 1) * w.val) (h3 : b.val = 2 * j * w.val) (h4 : bh.val = (2 * j + 1) * w.val)
    (r1 : ah.val + w.val ≤ v.val.length) (r2 : bh.val + w.val ≤ v.val.length) (big : v.val.length ≤ 2 ^ 21) :
    wires.Wires.term_loop1_loop0 ⟨0#usize, w⟩ out v a ah b bh ⦃ r => Spells r.val w.val fun n => f n ^^
      ((cell v.val w.val (2 * i) n && (cell v.val w.val (2 * j) n ^^ cell v.val w.val (2 * j + 1) n)) ^^
        (cell v.val w.val (2 * i + 1) n && cell v.val w.val (2 * j) n)) ⦄ := by
  have : a.val ≤ ah.val := by rw [h1, h2, Nat.add_mul]; omega
  have : b.val ≤ bh.val := by rw [h3, h4, Nat.add_mul]; omega
  unfold wires.Wires.term_loop1_loop0
  refine spec_mono (Rime.Tie.fill_list (fun s : Slice U8 => s.val) _ (fun k u => u = out.val[k]! ^^^ ((v.val[a.val + k]! &&&
    (v.val[b.val + k]! ^^^ v.val[bh.val + k]!)) ^^^ (v.val[ah.val + k]! &&& v.val[b.val + k]!))) _ _ out (by simp) ho.1.ge ?_ ?_) ?_
  · intro k it it' y _ hk e l _ rest
    have := ho.1
    simp only [wires.Wires.term_loop1_loop0.body, e, bind_tc_ok, lift]
    refine spec_bind (uadd _ _ (by omega)) fun p1 e1 => spec_bind (vec_index _ p1 (by omega)) fun u1 g1 => ?_
    refine spec_bind (uadd _ _ (by omega)) fun p2 e2 => spec_bind (vec_index _ p2 (by omega)) fun u2 g2 => ?_
    refine spec_bind (uadd _ _ (by omega)) fun p3 e3 => spec_bind (vec_index _ p3 (by omega)) fun u3 g3 => ?_
    refine spec_bind (uadd _ _ (by omega)) fun p4 e4 => spec_bind (vec_index _ p4 (by omega)) fun u4 g4 => ?_
    refine spec_bind (uadd _ _ (by omega)) fun p5 e5 => spec_bind (vec_index _ p5 (by omega)) fun u5 g5 => ?_
    refine spec_bind (slice_index y k (by omega)) fun u6 g6 => spec_bind (slice_set y k _ (by omega)) fun z hz => (spec_ok _).2 ⟨z, _, ?_, hz, rfl⟩
    rw [g1, g2, g3, g4, g5, g6, e1, e2, e3, e4, e5, rest k.val (.inr le_rfl)]
  · intro it it' y e
    simp [wires.Wires.term_loop1_loop0.body, e]
  · rintro r ⟨l, p, -⟩
    refine ⟨l.trans ho.1, fun n hn => ?_⟩
    rw [p (n / 8) (by simp) (by omega)]
    simp only [testBit_xor, testBit_and, ho.2 n hn, cell, h1, h2, h3, h4]
theorem term_spec (h : IsWires ρ x W s) (t : Usize) (ht : t.val < W.program.gates.length)
    (hs : W.program.layer[W.program.gates[t.val]!]! ≤ s) (out : Slice U8) (ho : out.val.length = x.w.val) :
    wires.Wires.term x t out ⦃ r => Spells r.val x.w.val (W.term t.val) ⦄ := by
  have hc := h.sound
  obtain ⟨a1, -, a3, -⟩ := sizes h
  obtain ⟨b1, b2, b3⟩ := blinds h (show 0 < 2 by decide)
  obtain ⟨c1, -, c3⟩ := blinds h (show 1 < 2 by decide)
  have := block_le x.w.val ht
  unfold wires.Wires.term
  refine spec_bind (products_spec h.program hc t ht) fun l hl => ?_
  have ll : l.val.length = (W.program.products t.val).length := by rw [← hl]; simp
  refine spec_bind (Pₘ := fun r => Spells r.val x.w.val fun n => W.eta 0 t.val n ^^ W.eta 1 t.val n) ?_ fun o1 h1 => ?_
  · unfold wires.Wires.term_loop0
    refine spec_mono (Rime.Tie.fill_list (fun s : Slice U8 => s.val) _ (fun k u => u = (x.blinds.val[0]!).val[t.val * x.w.val + k]! ^^^
      (x.blinds.val[1]!).val[t.val * x.w.val + k]!) _ _ out (by simp) ho.ge ?_ ?_) ?_
    · intro k it it' y _ hk e l _ _
      simp only [wires.Wires.term_loop0.body, e, bind_tc_ok, lift]
      refine spec_bind (pair_read _ 0#usize (by simp)) fun w0 g0 => spec_bind (umul _ _ (by omega)) fun i hi => ?_
      replace g0 : w0 = x.blinds.val[0]! := g0
      refine spec_bind (uadd _ _ (by omega)) fun j hj => spec_bind (vec_index _ j (by rw [g0]; omega)) fun u hu => ?_
      refine spec_bind (pair_read _ 1#usize (by simp)) fun w1 g1 => spec_bind (umul _ _ (by omega)) fun i' hi' => ?_
      replace g1 : w1 = x.blinds.val[1]! := g1
      refine spec_bind (uadd _ _ (by omega)) fun j' hj' => spec_bind (vec_index _ j' (by rw [g1]; omega)) fun u' hu' => ?_
      refine spec_bind (slice_set y k _ (by omega)) fun z hz => (spec_ok _).2 ⟨z, _, ?_, hz, rfl⟩
      rw [hu, hu', hj, hj', hi, hi', g0, g1]
    · intro it it' y e
      simp [wires.Wires.term_loop0.body, e]
    · rintro r ⟨l, p, -⟩
      refine ⟨l.trans ho, fun n hn => ?_⟩
      rw [p (n / 8) (by simp) (by omega), testBit_xor]
      exact congrArg₂ (· ^^ ·) (b3 t.val n) (c3 t.val n)
  unfold wires.Wires.term_loop1
  refine index_loop _ (fun k (r : Slice U8) => Spells r.val x.w.val fun n => ((W.program.products t.val).take k).foldl
    (fun s y => s ^^ (W.bit 0 y.1 n && W.bit 0 y.2 n) ^^ (W.bit 0 y.1 n && W.bit 1 y.2 n) ^^ (W.bit 1 y.1 n && W.bit 0 y.2 n))
      (W.eta 0 t.val n ^^ W.eta 1 t.val n)) _ _ _ _ (by simp) h1 ?_ ?_
  · intro a it it' v ha e hv
    replace ha : a.val < (W.program.products t.val).length := by rw [← ll]; simpa using ha
    obtain ⟨f1, f2, f3, f4⟩ := (factors_low hc ht).2 _ (mem_get ha)
    have rd (j sd : Usize) (hj : j.val < 2) (hd : sd.val < 2) {i : ℕ} (hi : i = if j.val = 0 then (W.program.products t.val)[a.val]!.1 else
        (W.program.products t.val)[a.val]!.2) {β : Type} (k : Usize → Result β) (Q : β → Prop)
        (hk : ∀ r : Usize, r.val = (2 * i + sd.val) * x.w.val → k r ⦃ Q ⦄) : (do
          let y ← l.index_usize a
          let z ← y.index_usize j
          let r ← wires.Wires.at x z sd
          k r) ⦃ Q ⦄ := by
      refine spec_bind (product_read l hl a ha) fun y hy => spec_bind (pair_read y j hj) fun z hz => ?_
      have ez : z.val = i := by
        rw [hi, hz, ← hy]
        split
        · rename_i c; rw [c]; rfl
        · rw [show j.val = 1 by omega]; rfl
      exact spec_bind (at_spec x z sd (by rw [ez, hi]; split <;> omega) hd a1) fun r hr => hk r (ez ▸ hr)
    simp only [wires.Wires.term_loop1.body, e, bind_tc_ok]
    refine rd 0#usize 0#usize (by simp) (by simp) rfl _ _ fun p0 e0 => rd 0#usize 1#usize (by simp) (by simp) rfl _ _ fun p1 e1 => ?_
    refine rd 1#usize 0#usize (by simp) (by simp) rfl _ _ fun p2 e2 => rd 1#usize 1#usize (by simp) (by simp) rfl _ _ fun p3 e3 => ?_
    have r1 := room h f1 (show 1 < 2 by decide); have r2 := room h f2 (show 1 < 2 by decide)
    refine spec_bind (product_spec x.values x.w p0 p1 p2 p3 v hv (i := (W.program.products t.val)[a.val]!.1)
      (j := (W.program.products t.val)[a.val]!.2) e0 e1 e2 e3 (e1 ▸ r1.1) (e3 ▸ r2.1) r1.2) fun z hz => (spec_ok _).2 ⟨_, rfl, hz.1, fun n hn => ?_⟩
    have hJ : n < W.J := h.count.1 ▸ hn
    have k (i sd : ℕ) (hi : i < W.program.ops.length) (hd : sd < 2) (lo : W.program.layer[i]! < s) :
        cell x.values.val x.w.val (2 * i + sd) n = W.bit sd i n := by rw [known h hi hd hJ]; simp only [lo, decide_true, Bool.or_true, Bool.true_and]
    have k0 := k _ 0 f1 (by decide) (by omega); have k2 := k _ 0 f2 (by decide) (by omega)
    rw [Nat.add_zero] at k0 k2
    rw [hz.2 n hn]
    beta_reduce
    rw [List.take_add_one, List.getElem?_eq_getElem ha, List.foldl_append, ← getElem!_pos (W.program.products t.val) a.val ha,
      k0, k2, k _ 1 f1 (by decide) (by omega), k _ 1 f2 (by decide) (by omega)]
    simp only [Option.toList, List.foldl_cons, List.foldl_nil]
    generalize List.foldl _ _ _ = q
    generalize W.bit 0 _ n = q0, W.bit 0 (Prod.snd _) n = q1, W.bit 1 (Prod.fst _) n = q2, W.bit 1 (Prod.snd _) n = q3
    revert q q0 q1 q2 q3; decide
  · intro it it' v e hv
    simp only [wires.Wires.term_loop1.body, e, bind_tc_ok]
    rw [show (Slice.len l).val = (W.program.products t.val).length by simp [ll], List.take_length] at hv
    exact (spec_ok _).2 ⟨_, rfl, hv⟩
omit X in
/-- The gates of a layer among the first k. -/
def early (c : Program) (layer k : ℕ) : List ℕ := (List.range k).filter fun t => c.layer[c.gates[t]!]! = layer
omit X in
theorem early_in (c : Program) {layer k : ℕ} (h : c.layer[c.gates[k]!]! = layer) : early c layer (k + 1) = early c layer k ++ [k] := by
  simp only [early, List.range_succ, List.filter_append, List.filter_cons, h, decide_true, if_true, List.filter_nil]
omit X in
theorem early_out (c : Program) {layer k : ℕ} (h : c.layer[c.gates[k]!]! ≠ layer) : early c layer (k + 1) = early c layer k := by
  simp only [early, List.range_succ, List.filter_append, List.filter_cons, h, decide_false, List.filter_nil]; simp
omit X in
theorem early_place (c : Program) {layer k : ℕ} (hk : k < c.gates.length) (h : c.layer[c.gates[k]!]! = layer) :
    (early c layer k).length < c.width layer ∧ (c.inLayer layer).idxOf k = (early c layer k).length := by
  obtain ⟨r, e⟩ : early c layer (k + 1) <+: c.inLayer layer := List.IsPrefix.filter _ (by
    obtain ⟨m, hm⟩ : ∃ m, c.gates.length = k + 1 + m := ⟨c.gates.length - (k + 1), by omega⟩
    rw [hm, List.range_add (n := k + 1)]; exact List.prefix_append _ _)
  have out : k ∉ early c layer k := fun m => by simpa using (List.mem_filter.1 m).1
  rw [Program.width, ← e, early_in c h, List.append_assoc, List.idxOf_append_of_notMem out]
  simp
end Wire
open Wire
theorem terms_spec (h : IsWires ρ x W s) (layer : Usize) (hs : layer.val ≤ s) :
    wires.Wires.terms x layer ⦃ r => Same r (W.terms layer.val) ⦄ := by
  have hc := h.sound
  obtain ⟨a1, -, -, g, g', -⟩ := sizes h
  have wl := W.program.width_le layer.val
  have big : W.program.width layer.val * x.w.val ≤ 2048 * 512 := Nat.mul_le_mul (by omega) a1
  unfold wires.Wires.terms
  refine spec_bind (wires_len_spec h layer) fun n hn => spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun z ⟨_, lz⟩ => ?_
  rw [Wires.len, ← h.count.1, Nat.mul_div_cancel_left _ (by decide)] at hn
  simp only [wiped_new, bind_tc_ok]
  unfold wires.Wires.terms_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U8 × Usize) => r.2.val = (early W.program layer.val k).length * x.w.val ∧
    r.1.val.length = W.program.width layer.val * x.w.val ∧ ∀ j (hj : j < (early W.program layer.val k).length), ∀ n < 8 * x.w.val,
      cell r.1.val x.w.val j n = W.term (early W.program layer.val k)[j] n) _ _ _ _ (by simp) ⟨by simp [early], hn ▸ lz, by simp [early]⟩ ?_ ?_
  · rintro t it it' ⟨out, a⟩ ht e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    replace ht : t.val < W.program.gates.length := by simpa [g'] using ht
    simp only [wires.Wires.terms_loop.body, e, bind_tc_ok]
    refine spec_bind (gate_read h t ht) fun w hw => spec_bind (layer_read h w (hw ▸ (gate_at hc ht).1)) fun y hy => ?_
    rw [hw] at hy
    split
    swap
    · rename_i c
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [early_out _ fun k => c (UScalar.eq_of_val_eq (hy.trans k))]
      exact ⟨h1, h2, h3⟩
    rename_i c
    replace c : W.program.layer[W.program.gates[t.val]!]! = layer.val := by rw [← hy, c]
    have := block_le x.w.val (early_place _ ht c).1
    refine spec_bind (uadd _ _ (by omega)) fun b hb => spec_bind (window out a b (by omega) (by omega)) ?_
    rintro ⟨u, back⟩ ⟨u1, u2⟩
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (term_spec h t ht (c ▸ hs) u (by rw [u1]; simp; omega)) fun r hr => spec_bind (uadd _ _ (by omega)) fun a' ha' => ?_
    have put := put_of hr.1 (v := out.val) (k := (early W.program layer.val t.val).length) (by omega) hr.2
    rw [← h1, ← hb, ← u2 r (by rw [hr.1]; omega)] at put
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [early_in _ c, List.length_append, List.length_singleton]
    refine ⟨by rw [ha', h1]; ring, put.1.trans h2, fun j hj n hn => ?_⟩
    rw [put.2 j n hn]
    split
    · rename_i k; subst k; simp
    · rw [List.getElem_append_left (by omega), h3 j (by omega) n hn]
  · rintro it it' ⟨out, a⟩ e ⟨-, h2, h3⟩
    simp only [wires.Wires.terms_loop.body, e, bind_tc_ok]
    rw [show (alloc.vec.Vec.len x.program.gates).val = W.program.gates.length by simp [g']] at h3
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Same, Wires.terms, ← h.count.1]
    exact string_of _ _ _ _ h2 h3
theorem wires_sent_spec (h : IsWires ρ x W s) (side : Usize) (h2 : side.val < 2) :
    wires.Wires.sent x side ⦃ r => Same r (W.sent side.val) ⦄ := by
  have hc := h.sound
  obtain ⟨a1, -, a3, g, g', -⟩ := sizes h
  have big := (blinds h h2).2.1
  unfold wires.Wires.sent
  refine spec_bind (umul _ _ (by simp [g']; omega)) fun n hn => spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun z ⟨_, lz⟩ => ?_
  rw [show (alloc.vec.Vec.len x.program.gates).val = W.program.gates.length by simp [g']] at hn
  simp only [wiped_new, bind_tc_ok]
  unfold wires.Wires.sent_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U8 × alloc.vec.Vec U8) => r.1 = x.values ∧ r.2.val.length = W.program.gates.length * x.w.val ∧
    ∀ j < k, ∀ n < 8 * x.w.val, cell r.2.val x.w.val j n = W.got side.val j n) _ _ _ _ (by simp) ⟨rfl, hn ▸ lz, by simp⟩ ?_ ?_
  · rintro t it it' ⟨_, out⟩ ht e ⟨rfl, h1, h3⟩
    dsimp only at h1 h3
    replace ht : t.val < W.program.gates.length := by simpa [g'] using ht
    obtain ⟨k1, k2, -⟩ := gate_at hc ht
    have := block_le x.w.val ht
    have r := room h k1 h2
    simp only [wires.Wires.sent_loop.body, e, bind_tc_ok]
    refine spec_bind (gate_read h t ht) fun w hw => spec_bind (at_spec x w side (by omega) h2 a1) fun p hp => ?_
    refine spec_bind (umul _ _ (by omega)) fun i hi => spec_bind (umul _ _ (by omega)) fun i' hi' => spec_bind (uadd _ _ (by omega)) fun j hj => ?_
    refine spec_bind (window out i j (by omega) (by omega)) ?_
    rintro ⟨u, back⟩ ⟨u1, u2⟩
    simp only [Std.uncurry_apply_pair]
    rw [hw] at hp
    refine spec_bind (uadd _ _ (by omega)) fun q hq => spec_bind (vec_part x.values p q x.w.val hq (by omega)) fun y hy => ?_
    have ly : y.val.length = x.w.val := by rw [hy]; exact part_length _ (by omega)
    refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ y (by rw [Slice.length, Slice.length, u1, ly]; simp; omega)) fun y' e' => ?_
    subst y'
    have put := put_of ly (v := out.val) (k := t.val) (f := W.got side.val t.val) (by omega) fun n hn => by
      rw [hy, part_get _ _ _ _ (by omega), hp, ← cell, known h k1 h2 (h.count.1 ▸ hn), k2, bit_gate hc _ _ ht]; rfl
    rw [← hi, show i.val + x.w.val = j.val by omega, ← u2 y (by omega)] at put
    refine (spec_ok _).2 ⟨_, rfl, rfl, put.1.trans h1, fun k hk n hn => ?_⟩
    rw [put.2 k n hn]
    split
    · rename_i c; rw [c]
    · exact h3 k (by omega) n hn
  · rintro it it' ⟨v, out⟩ e ⟨-, h1, h3⟩
    simp only [wires.Wires.sent_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Same, Wires.sent, ← h.count.1]
    exact string_of _ _ _ _ (by simpa using h1) fun k hk n hn => by
      rw [List.getElem_range]; exact h3 k (by simpa [g'] using hk) n hn
end Refine.Ogive
