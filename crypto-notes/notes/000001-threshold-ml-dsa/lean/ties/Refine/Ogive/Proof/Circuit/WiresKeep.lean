import Refine.Ogive.Proof.Circuit.WiresSend
/-! # New wires, and the pieces of gates that arrive -/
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
attribute [local irreducible] Row.program
open Wire
theorem wires_new_spec (hX : Computes φ) {y : circuit.Program} (hρ : ρ ∈ rows) (h3 : ρ.n ≠ 0) (hy : IsProgram y ρ.program)
    (p J : Usize) (hp : p.val < 3) (hJ : 16 ∣ J.val ∧ 16 ≤ J.val ∧ J.val ≤ 4096) (links : Slice link.Link) {L : List Link}
    (hl : List.Forall₂ IsLink links.val L) (h2 : L.length = 2) :
    wires.Wires.new y p J links ⦃ r => IsWires ρ r (Wires.new φ ρ p.val J.val L) 0 ⦄ := by
  have hc := program_sound hρ h3
  obtain ⟨-, z1, z2, z3, -⟩ := hc.sizes
  have ef : y.fresh.val = ρ.program.rands := by rw [← hy.1]; rfl
  have eg : y.gates.val.length = ρ.program.gates.length := by rw [← hy.1]; simp [programOf]
  have eo : y.ops.val.length = ρ.program.ops.length := by rw [← hy.1]; simp [programOf]
  have ll := hl.length_eq
  have rd (k : Usize) (hk : k.val < 2) : links.index_usize k ⦃ l => IsLink l L[k.val]! ⦄ := by
    step as ⟨l, e⟩
    rw [e, getElem!_pos L k.val (by omega)]
    exact hl.get _ _
  unfold wires.Wires.new
  refine spec_bind (Chain.udiv8 J) fun w hw => ?_
  have w5 : w.val ≤ 512 := by omega
  have m (a : ℕ) (h : a ≤ 2048) : a * w.val < 2 ^ 32 := lt_of_le_of_lt (Nat.mul_le_mul h w5) (by norm_num)
  refine spec_bind (umul _ _ (m _ (by omega))) fun a ha => spec_bind (umul _ _ (m _ (by simp; omega))) fun b hb => ?_
  refine spec_bind (uadd _ _ (by simp; omega)) fun c hc' => ?_
  step as ⟨d, hd⟩
  refine spec_bind (umul _ _ (by simp; omega)) fun e he => spec_bind (umul _ _ ?_) fun f hf => ?_
  · exact lt_of_le_of_lt (Nat.mul_le_mul (show e.val ≤ 1024 by simp at he; omega) (show _ ≤ 2048 by simp; omega)) (by norm_num)
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v ⟨hv, lv⟩ => ?_
  simp only [wiped_new, bind_tc_ok, lift]
  refine spec_bind (rd 0#usize (by simp)) fun l0 k0 => spec_bind (stream_lit hX k0 "pool/bit") fun _ f0 => spec_bind (stream_spec hX f0 a) fun s0 g0 => ?_
  refine spec_bind (rd 1#usize (by simp)) fun l1 k1 => spec_bind (stream_lit hX k1 "pool/bit") fun _ f1 => spec_bind (stream_spec hX f1 a) fun s1 g1 => ?_
  refine spec_bind (rd 0#usize (by simp)) fun l2 k2 => spec_bind (stream_lit hX k2 "pool/blind") fun _ f2 => spec_bind (stream_spec hX f2 b) fun s2 g2 => ?_
  refine spec_bind (rd 1#usize (by simp)) fun l3 k3 => spec_bind (stream_lit hX k3 "pool/blind") fun _ f3 => spec_bind (stream_spec hX f3 b) fun s3 g3 => ?_
  rw [ef, hw] at ha
  rw [alloc.vec.Vec.len_val, alloc.vec.Vec.length, eg, hw] at hb
  rw [ha] at g0 g1; rw [hb] at g2 g3
  refine (spec_ok _).2 ⟨⟨hρ, h3, rfl⟩, hy, ⟨hp, ?_⟩, ⟨by show 8 * w.val = J.val; omega, hJ⟩, fun side hs => ?_, fun side hs => ?_, ?_, ?_⟩
  · simp [nats, hd, hc', Wires.new]
  · obtain rfl | rfl : side = 0 ∨ side = 1 := by omega
    · exact ⟨g0, by simp [Wires.new, hw]⟩
    · exact ⟨g1, by simp [Wires.new, hw]⟩
  · obtain rfl | rfl : side = 0 ∨ side = 1 := by omega
    · exact ⟨g2, by simp [Wires.new, hw]⟩
    · exact ⟨g3, by simp [Wires.new, hw]⟩
  · show v.val.length = 2 * w.val * ρ.program.ops.length
    rw [show v.val.length = f.val from lv, hf, he, ← eo]; simp
  · intro i hi side hs n hn
    show bitAt (bytes v.val) (J.val * _ + n) = _
    rw [show J.val = 8 * w.val by omega, cell_bitAt, hv, cell_zero, bit_eq (W := Wires.new φ ρ p.val (8 * w.val) L) hc side n hi]
    show false = ((ρ.program.ops[i]!.isDot || _) && match ρ.program.ops[i]! with
      | .rand f => _ | .one => _ | .only y h => _ | .sum l => _ | .dot _ => false)
    cases ρ.program.ops[i]! <;> simp [Op.isDot]
omit X in
/-- The wires below a layer do not read its gates. -/
theorem Wire.keep_low (hc : W.program.Sound) (layer side : ℕ) (b : Bytes) (sd n : ℕ) : ∀ i < W.program.ops.length,
    W.program.layer[i]! < layer → (W.keep layer side b).bit sd i n = W.bit sd i n := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi lo
    have r := hc.reads i hi
    rw [bit_eq (W := W.keep layer side b) hc sd n hi, bit_eq hc sd n hi]
    show (match W.program.ops[i]! with | .rand f => _ | .one => _ | .only y h => _ | .sum l => _ | .dot _ => _) = _
    generalize W.program.ops[i]! = op at r
    cases op with
    | rand f => rfl
    | one => rfl
    | «only» y h => simp only [ih y r.1 (r.1.trans hi) (r.2.trans_lt lo)]; rfl
    | sum l => exact fold_congr _ _ _ (fun y hy => ih y (r y hy).1 (by have := (r y hy).1; omega) ((r y hy).2.trans_lt lo)) _
    | dot l =>
      refine if_neg fun k => ?_
      have e : decide (W.program.layer[W.program.gates[W.program.gates.idxOf i]!]! = layer) = true := (List.mem_filter.1 k.2).2
      have lt := List.idxOf_lt_length_iff.2 r.2.1
      rw [getElem!_pos W.program.gates _ lt, List.getElem_idxOf lt, decide_eq_true_eq] at e
      omega
theorem wires_keep_spec (h : IsWires ρ x W s) (layer side : Usize) (hs : s ≤ layer.val) (h2 : side.val < 2) (b : Slice U8)
    (hb : W.len layer.val ≤ b.length) :
    wires.Wires.keep x layer side b ⦃ r => IsWires ρ r (W.keep layer.val side.val (bytes b.val)) s ⦄ := by
  have hc := h.sound
  obtain ⟨a1, -, a3, g, g', -⟩ := sizes h
  have wl := W.program.width_le layer.val
  have big : W.program.width layer.val * x.w.val ≤ 2048 * 512 := Nat.mul_le_mul (by omega) a1
  rw [Wires.len, ← h.count.1, Nat.mul_div_cancel_left _ (by decide), Slice.length] at hb
  unfold wires.Wires.keep
  refine spec_bind (Pₘ := fun v => v.val.length = x.values.val.length ∧ ∀ i < W.program.ops.length, ∀ sd < 2, ∀ n < 8 * x.w.val,
    cell v.val x.w.val (2 * i + sd) n = if sd = side.val ∧ i ∈ W.program.gates ∧ W.program.gates.idxOf i ∈ W.program.inLayer layer.val then
      bitAt (bytes b.val) (W.J * (W.program.inLayer layer.val).idxOf (W.program.gates.idxOf i) + n)
      else cell x.values.val x.w.val (2 * i + sd) n) ?_ fun v ⟨v1, v2⟩ => (spec_ok _).2 ?_
  · unfold wires.Wires.keep_loop
    refine index_loop _ (fun k (r : alloc.vec.Vec U8 × Usize) => r.2.val = (early W.program layer.val k).length * x.w.val ∧
      r.1.val.length = x.values.val.length ∧ ∀ i < W.program.ops.length, ∀ sd < 2, ∀ n < 8 * x.w.val, cell r.1.val x.w.val (2 * i + sd) n =
        if sd = side.val ∧ i ∈ W.program.gates ∧ W.program.gates.idxOf i ∈ early W.program layer.val k then
          bitAt (bytes b.val) (W.J * (W.program.inLayer layer.val).idxOf (W.program.gates.idxOf i) + n)
        else cell x.values.val x.w.val (2 * i + sd) n) _ _ _ _ (by simp) ⟨by simp [early], rfl, by simp [early]⟩ ?_ ?_
    · rintro t it it' ⟨out, a⟩ ht e ⟨h1, h4, h3⟩
      dsimp only at h1 h4 h3
      replace ht : t.val < W.program.gates.length := by simpa [g'] using ht
      obtain ⟨k1, -, k3⟩ := gate_at hc ht
      simp only [wires.Wires.keep_loop.body, e, bind_tc_ok]
      refine spec_bind (gate_read h t ht) fun w hw => spec_bind (layer_read h w (hw ▸ k1)) fun y hy => ?_
      rw [hw] at hy
      split
      swap
      · rename_i c
        refine (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [early_out _ fun k => c (UScalar.eq_of_val_eq (hy.trans k))]
        exact ⟨h1, h4, h3⟩
      rename_i c
      replace c : W.program.layer[W.program.gates[t.val]!]! = layer.val := by rw [← hy, c]
      obtain ⟨p1, p2⟩ := early_place _ ht c
      have := block_le x.w.val p1
      have r := room h k1 h2
      refine spec_bind (at_spec ⟨x.program, x.groups, x.w, out, x.fresh, x.blinds⟩ w side (by omega) h2 a1) fun p hp => ?_
      rw [hw] at hp
      dsimp only at hp
      refine spec_bind (uadd _ _ (by omega)) fun q hq => spec_bind (window out p q (by omega) (by omega)) ?_
      rintro ⟨u, back⟩ ⟨u1, u2⟩
      simp only [Std.uncurry_apply_pair]
      refine spec_bind (uadd _ _ (by omega)) fun a' ha' => spec_bind (Desk.slice_part b a a' x.w.val ha' (by omega)) fun z hz => ?_
      have lz : z.val.length = x.w.val := by rw [hz]; exact part_length _ (by omega)
      refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ z (by rw [Slice.length, Slice.length, u1, lz]; simp; omega)) fun z' e' => ?_
      subst z'
      refine spec_bind (uadd _ _ (by omega)) fun a2 ha2 => ?_
      have put := put_of lz (v := out.val) (k := 2 * W.program.gates[t.val]! + side.val)
        (f := fun n => bitAt (bytes b.val) (W.J * (early W.program layer.val t.val).length + n)) (by omega) fun n hn => by
          rw [hz, part_get _ _ _ _ (by omega), h1, ← cell, ← h.count.1, cell_bitAt]
      rw [← hp, ← hq, ← u2 z (by omega)] at put
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      simp only [early_in _ c, List.length_append, List.length_singleton, List.mem_append, List.mem_singleton]
      refine ⟨by rw [ha2, h1]; ring, put.1.trans h4, fun i hi sd hd n hn => ?_⟩
      rw [put.2 _ n hn]
      split
      · rename_i k
        obtain rfl : i = W.program.gates[t.val]! := by omega
        rw [if_pos ⟨by omega, by rw [getElem!_pos W.program.gates _ ht]; exact List.getElem_mem ht, .inr k3⟩, k3, p2]
      · rename_i k
        rw [h3 i hi sd hd n hn]
        refine if_congr (and_congr_right fun k1 => and_congr_right fun k2 => ⟨.inl, fun k4 => k4.resolve_right fun k5 => k ?_⟩) rfl rfl
        have lt := List.idxOf_lt_length_iff.2 k2
        rw [← k5, getElem!_pos W.program.gates _ lt, List.getElem_idxOf lt, k1]
    · rintro it it' ⟨out, a⟩ e ⟨-, h1⟩
      simp only [wires.Wires.keep_loop.body, e, bind_tc_ok]
      rw [show (alloc.vec.Vec.len x.program.gates).val = W.program.gates.length by simp [g']] at h1
      exact (spec_ok _).2 ⟨_, rfl, h1⟩
  refine ⟨h.row, h.program, h.groups, h.count, h.rand, h.blind, v1.trans h.size, fun i hi sd hd n hn => ?_⟩
  show bitAt (bytes v.val) (W.J * _ + n) = ((W.program.ops[i]!.isDot || decide (W.program.layer[i]! < s)) && _)
  replace hi : i < W.program.ops.length := hi
  replace hn : n < W.J := hn
  rw [← h.count.1, cell_bitAt, v2 i hi sd hd n (h.count.1 ▸ hn), known h hi hd hn]
  have r := hc.reads i hi
  by_cases d : W.program.ops[i]!.isDot
  · rw [bit_eq (W := W.keep layer.val side.val (bytes b.val)) hc sd n hi, bit_eq hc sd n hi]
    show _ = (_ && match W.program.ops[i]! with | .rand f => _ | .one => _ | .only y h => _ | .sum l => _ | .dot _ => _)
    generalize W.program.ops[i]! = op at r d
    cases op <;> cases d
    simp only [Op.isDot, Bool.true_or, Bool.true_and, Wires.keep, r.2.1, true_and]
  · rw [if_neg fun k => d (hc.gates.2 i k.2.1).2]
    by_cases lo : W.program.layer[i]! < s
    · rw [keep_low hc _ _ _ _ _ i hi (by omega)]
    · simp only [d, lo, decide_false, Bool.or_false, Bool.false_and]
end Refine.Ogive
