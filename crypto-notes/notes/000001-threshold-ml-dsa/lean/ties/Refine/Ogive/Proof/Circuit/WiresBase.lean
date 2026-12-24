import Refine.Ogive.Proof.Bytes
import Refine.Ogive.Proof.Chain.Tools
import Refine.Ogive.Proof.Circuit.Program
import Refine.Ogive.Proof.Circuit.Make
import Refine.Ogive.Proof.Desk.Tools
/-! # Pieces of wires as bits of a list of bytes -/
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
section
omit X
/-- Bit n of piece number k, in a list of pieces of w bytes. -/
def cell (v : List U8) (w k n : ℕ) : Bool := (v[k * w + n / 8]!).val.testBit (n % 8)
theorem cell_bitAt (v : List U8) (w k n : ℕ) : bitAt (bytes v) (8 * w * k + n) = cell v w k n := by
  rw [bitAt_bytes, cell, show 8 * w * k = 8 * (k * w) by ring]
  rw [show (8 * (k * w) + n) / 8 = k * w + n / 8 by omega, show (8 * (k * w) + n) % 8 = n % 8 by omega]
theorem block_le {k m : ℕ} (w : ℕ) (h : k < m) : k * w + w ≤ m * w := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w h
/-- v' is v with the bits f in piece number k. -/
def Put (v v' : List U8) (w k : ℕ) (f : ℕ → Bool) : Prop :=
  v'.length = v.length ∧ ∀ j n, n < 8 * w → cell v' w j n = if j = k then f n else cell v w j n
theorem put_of {v u : List U8} {w k : ℕ} {f : ℕ → Bool} (hu : u.length = w) (h : k * w + w ≤ v.length)
    (hf : ∀ n < 8 * w, (u[n / 8]!).val.testBit (n % 8) = f n) : Put v (v.take (k * w) ++ u ++ v.drop (k * w + w)) w k f := by
  refine ⟨by simp; omega, fun j n hn => ?_⟩
  have l : (v.take (k * w)).length = k * w := by simp; omega
  simp only [cell, List.getElem!_eq_getElem?_getD]
  rcases Nat.lt_trichotomy j k with c | rfl | c
  · have := block_le w c
    rw [if_neg c.ne, List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take_of_lt (by omega)]
  · rw [if_pos rfl, ← hf n hn, List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega), l,
      Nat.add_sub_cancel_left, List.getElem!_eq_getElem?_getD]
  · have := block_le w c
    rw [if_neg c.ne', List.getElem?_append_right (by simp; omega), List.getElem?_drop, List.length_append, l, hu]
    congr 4; omega
theorem cell_zero (m w k n : ℕ) : cell (List.replicate m 0#u8) w k n = false := by
  rw [cell, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]; split <;> simp
theorem word_get (l : List Usize) {p : ℕ} (h : p < l.length) : (nats l)[p]! = (l[p]!).val := by
  rw [getElem!_pos (nats l) p (by simpa), getElem!_pos l p h]; simp [nats]
theorem flat_range {α β : Type} [Inhabited α] (l : List α) (f : α → List β) : (List.range l.length).flatMap (fun a => f l[a]!) = l.flatMap f := by
  conv_rhs => rw [show l = (List.range l.length).map (l[·]!) from List.ext_getElem (by simp) fun i h _ => by simp [h]]
  rw [List.flatMap_map]
theorem flat_le {β : Type} (g : ℕ → List β) {i n : ℕ} (h : i < n) :
    ((List.range i).flatMap g).length + (g i).length ≤ ((List.range n).flatMap g).length := by
  obtain ⟨k, rfl⟩ : ∃ k, n = i + 1 + k := ⟨n - (i + 1), by omega⟩
  rw [List.range_add, List.range_succ]; simp
theorem flat_const {α β : Type} (l : List α) (g : α → List β) (c : ℕ) (h : ∀ a ∈ l, (g a).length = c) : (l.flatMap g).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.length_append, h a (by simp), ih fun b hb => h b (by simp [hb]), List.length_cons]; ring
/-- Bit n of string number k among strings of J bits. -/
theorem flat_get {α : Type} (l : List α) (f : α → ℕ → Bool) (J k n : ℕ) (hk : k < l.length) (hn : n < J) :
    (l.flatMap fun t => upTo J (f t)).getD (J * k + n) false = f l[k] n := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a l ih =>
    rw [List.flatMap_cons]
    cases k with
    | zero => rw [List.getD_append _ _ _ _ (by simpa using hn)]; simp [upTo, hn]
    | succ k =>
      rw [List.getD_append_right _ _ _ _ (by simp; nlinarith), upTo_length, show J * (k + 1) + n - J = J * k + n by rw [Nat.mul_succ]; omega]
      exact ih k (by simpa using hk)
/-- A list of pieces is the string of the bits f. -/
theorem string_of {α : Type} (v : List U8) (l : List α) (f : α → ℕ → Bool) (w : ℕ) (hv : v.length = l.length * w)
    (h : ∀ k (hk : k < l.length), ∀ n < 8 * w, cell v w k n = f l[k] n) : bytes v = bitString (l.flatMap fun t => upTo (8 * w) (f t)) := by
  have len := flat_const l (fun t => upTo (8 * w) (f t)) (8 * w) (by simp)
  have e8 : l.length * (8 * w) = 8 * (l.length * w) := by ring
  refine bits_ext (by simp only [bytes_length, bitString_length, len]; omega) fun e => ?_
  rw [bitAt_bitString]
  by_cases c : e < 8 * (l.length * w)
  · have hw : 0 < 8 * w := by rcases Nat.eq_zero_or_pos w with rfl | k; simp at c; omega
    have hk : e / (8 * w) < l.length := Nat.div_lt_of_lt_mul (by nlinarith)
    rw [← Nat.div_add_mod e (8 * w), cell_bitAt, flat_get _ _ _ _ _ hk (Nat.mod_lt _ hw), h _ hk _ (Nat.mod_lt _ hw)]
  · rw [bitAt_high _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
/-- A loop that adds g i to the view of its state at turn i. -/
theorem grow_loop {σ β : Type} (view : σ → List β) (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (g : ℕ → List β) (n : Usize) (s : σ)
    (hs : ∀ (i : Usize) it it' y, i.val < n.val → nextOf it = ok (some i, it') →
      (view y).length + (g i.val).length ≤ (view s).length + ((List.range n.val).flatMap g).length →
      body (it, y) ⦃ r => ∃ z, r = cont (it', z) ∧ view z = view y ++ g i.val ⦄)
    (hd : ∀ it it' y, nextOf it = ok (none, it') → body (it, y) ⦃ r => r = done y ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => view r = view s ++ (List.range n.val).flatMap g ⦄ := by
  refine index_loop body (fun k y => view y = view s ++ (List.range k).flatMap g) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' y hi e h
    refine spec_mono (hs i it it' y hi e (by have := flat_le g hi; rw [h, List.length_append]; omega)) ?_
    rintro _ ⟨z, rfl, k⟩
    exact ⟨z, rfl, by rw [k, h, List.range_succ, List.flatMap_append, List.append_assoc]; simp⟩
  · intro it it' y e h
    exact spec_mono (hd it it' y e) fun r k => ⟨y, k, h⟩

/-! ## The pieces of a wire -/
/-- One step of Program.bits. -/
def value (c : Program) (g : ℕ) (rand gate : ℕ → Bool) (v : List Bool) : Op → Bool
  | .rand f => rand f
  | .one => g = 0
  | .only x h => h = g && v[x]!
  | .sum x => x.foldl (fun s y => s ^^ v[y]!) false
  | .dot _ => gate (c.gates.idxOf v.length)
theorem fold_snoc {α β : Type} [Inhabited α] [Inhabited β] (e : List β → α → β) (l : List α) :
    (l.foldl (fun v a => v ++ [e v a]) []).length = l.length ∧ ∀ i < l.length,
      (l.foldl (fun v a => v ++ [e v a]) [])[i]! = e ((l.foldl (fun v a => v ++ [e v a]) []).take i) l[i]! := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize l.foldl (fun v a => v ++ [e v a]) [] = v at *
    refine ⟨by simp [h1], fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 (by simpa using hi : i < l.length + 1) with c | rfl
    · rw [Program.snoc_left _ _ (h1 ▸ c), Program.snoc_left _ _ c, List.take_append_of_le_length (by omega), h2 i c]
    · rw [Program.snoc_last, ← h1, Program.snoc_last, List.take_left]
theorem take_get {β : Type} [Inhabited β] (v : List β) {i y : ℕ} (h : y < i) : (v.take i)[y]! = v[y]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt h]
theorem fold_congr {α : Type} (l : List α) (f g : α → Bool) (h : ∀ y ∈ l, f y = g y) (b : Bool) :
    l.foldl (fun s y => s ^^ f y) b = l.foldl (fun s y => s ^^ g y) b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, List.foldl_cons, h a (by simp), ih fun y hy => h y (by simp [hy])]
/-- The piece of wire i, from the pieces of earlier wires. -/
theorem bit_eq (hc : W.program.Sound) (side n : ℕ) {i : ℕ} (hi : i < W.program.ops.length) : W.bit side i n = match W.program.ops[i]! with
    | .rand f => bitAt (W.rand side) (W.J * f + n)
    | .one => decide ((W.p + 2 * side) % 3 = 0)
    | .only y h => h = (W.p + 2 * side) % 3 && W.bit side y n
    | .sum l => l.foldl (fun s y => s ^^ W.bit side y n) false
    | .dot _ => W.got side (W.program.gates.idxOf i) n := by
  obtain ⟨h1, h2⟩ := fold_snoc (value W.program ((W.p + 2 * side) % 3) (fun f => bitAt (W.rand side) (W.J * f + n)) fun t => W.got side t n)
    W.program.ops
  have r := hc.reads i hi
  have e (y : ℕ) : W.bit side y n = (W.program.ops.foldl (fun v a => v ++ [value W.program ((W.p + 2 * side) % 3)
    (fun f => bitAt (W.rand side) (W.J * f + n)) (fun t => W.got side t n) v a]) [])[y]! := rfl
  simp only [e]
  rw [h2 i hi]
  generalize W.program.ops[i]! = op at r ⊢
  cases op with
  | rand f => rfl
  | one => rfl
  | «only» y h => simp only [value, take_get _ r.1]
  | sum l => exact fold_congr _ _ _ (fun y hy => take_get _ (r y hy).1) _
  | dot l => rw [value, List.length_take, h1, Nat.min_eq_left hi.le]
theorem gate_at (hc : W.program.Sound) {t : ℕ} (ht : t < W.program.gates.length) : W.program.gates[t]! < W.program.ops.length ∧
    W.program.ops[W.program.gates[t]!]!.isDot ∧ W.program.gates.idxOf W.program.gates[t]! = t := by
  rw [getElem!_pos W.program.gates t ht]
  exact ⟨(hc.gates.2 _ (List.getElem_mem ht)).1, (hc.gates.2 _ (List.getElem_mem ht)).2, hc.gates.1.idxOf_getElem t ht⟩
theorem bit_gate (hc : W.program.Sound) (side n : ℕ) {t : ℕ} (ht : t < W.program.gates.length) :
    W.bit side W.program.gates[t]! n = W.got side t n := by
  obtain ⟨a, b, c⟩ := gate_at hc ht
  rw [bit_eq hc side n a]
  generalize W.program.ops[W.program.gates[t]!]! = op at b
  cases op <;> first | (simp only [c]; done) | cases b
/-- The factors of a gate are earlier wires of lower layers. -/
theorem factors_low (hc : W.program.Sound) {t : ℕ} (ht : t < W.program.gates.length) : (W.program.products t).length ≤ 9 ∧
    ∀ y ∈ W.program.products t, y.1 < W.program.ops.length ∧ y.2 < W.program.ops.length ∧
      W.program.layer[y.1]! < W.program.layer[W.program.gates[t]!]! ∧ W.program.layer[y.2]! < W.program.layer[W.program.gates[t]!]! := by
  obtain ⟨a, b, -⟩ := gate_at hc ht
  have r := hc.reads _ a
  unfold Program.products
  generalize W.program.ops[W.program.gates[t]!]! = op at b r
  cases op <;> cases b
  exact ⟨r.1, fun y hy => have := r.2.2 y hy; ⟨by omega, by omega, this.2.2⟩⟩
end
end Wire
omit X in
theorem IsWires.sound (h : IsWires ρ x W s) : W.program.Sound := h.row.2.2 ▸ program_sound h.row.1 h.row.2.1
omit X in
/-- The lengths of the strings and tables. -/
theorem wires_lengths (W : Wires) (hJ : 16 ∣ W.J) (layer side turn : ℕ) : (W.terms layer).length = W.len layer ∧
    (W.sent side).length = W.program.gates.length * (W.J / 8) ∧ (W.factors side turn).length = 16 * W.shape.sum ∧
    (W.rests side).length = 16 * W.shape.length ∧ W.kits.length = W.J ∧ W.shape.sum = W.J / 16 * W.program.slots ∧
    W.shape.length = W.J / 16 * W.program.gates.length := by
  obtain ⟨r, hr⟩ := hJ
  have a : W.J / 8 = 2 * r := by omega
  have b : W.J / 16 = r := by omega
  have str (k : ℕ) : (k * W.J + 7) / 8 = k * (W.J / 8) := by rw [a, hr, show k * (16 * r) = 8 * (k * (2 * r)) by ring]; omega
  have s1 : W.shape.sum = W.J / 16 * W.program.slots := by
    unfold Wires.shape Program.slots
    generalize W.J / 16 = m
    induction m with
    | zero => simp
    | succ m ih => rw [List.range_succ, List.flatMap_append, List.sum_append, ih]; simp; ring
  have s2 : W.shape.length = W.J / 16 * W.program.gates.length := by
    rw [Wires.shape, Wire.flat_const _ _ W.program.gates.length (by simp), List.length_range]
  refine ⟨?_, ?_, ?_, ?_, by simp [Wires.kits], s1, s2⟩
  · rw [Wires.terms, bitString_length, Wire.flat_const _ _ W.J (by simp), str]; rfl
  · rw [Wires.sent, bitString_length, Wire.flat_const _ _ W.J (by simp), str, List.length_range]
  · rw [s1, Wires.factors, Wires.byLane, List.length_map, Wire.flat_const _ _ W.program.slots, List.length_range, b, hr, Nat.mul_assoc]
    intro m _
    rw [List.length_flatMap, Program.slots, upTo]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    rw [Wire.flat_const _ _ 2 fun y _ => by split <;> rfl, Nat.mul_comm]
  · rw [s2, Wires.rests, Wires.byLane, List.length_map, Wire.flat_const _ _ W.program.gates.length, List.length_range, b, hr, Nat.mul_assoc]
    intro m _
    rw [Wire.flat_const _ _ 1 (by simp), List.length_range, Nat.mul_one]
namespace Wire
/-! ## Reads -/
theorem at_spec (x : wires.Wires) (wire side : Usize) (h : wire.val < 2048) (h2 : side.val < 2) (hw : x.w.val ≤ 512) :
    wires.Wires.at x wire side ⦃ r => r.val = (2 * wire.val + side.val) * x.w.val ⦄ := by
  unfold wires.Wires.at
  refine spec_bind (umul _ _ (by simp; omega)) fun a ha => spec_bind (uadd _ _ (by simp at ha; omega)) fun b hb => ?_
  replace hb : b.val = 2 * wire.val + side.val := by simpa [ha] using hb
  refine spec_mono (umul _ _ ?_) fun r hr => by rw [hr, hb]
  exact lt_of_le_of_lt (Nat.mul_le_mul (show b.val ≤ 4096 by omega) hw) (by norm_num)
omit X in
/-- Bit n mod 8 of a byte, as the code reads it. -/
theorem low_bit (u : U8) (n : Usize) : (do
    let i4 ← n % 8#usize
    let i5 ← u >>> i4
    ok (i5 &&& 1#u8) : Result U8) ⦃ r => r.val = (u.val.testBit (n.val % 8)).toNat ⦄ := by
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  rw [Rust.Scalar.and_low (k := 1) rfl, hb, ha, Nat.testBit, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (u.val >>> (n.val % 8)) with e | e <;> simp [e]
omit X in
theorem sizes (h : IsWires ρ x W s) : x.w.val ≤ 512 ∧ 2 ≤ x.w.val ∧ W.program.ops.length ≤ 2048 ∧ W.program.gates.length ≤ 2048 ∧
    x.program.gates.val.length = W.program.gates.length ∧ x.program.ops.val.length = W.program.ops.length ∧
    x.program.layer.val.length = W.program.ops.length := by
  have := h.count; have z := h.sound.sizes
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · rw [← h.program.1]; simp [programOf]
  · rw [← h.program.1]; simp [programOf]
  · rw [← z.1, ← h.program.1]; simp [programOf]
omit X in
theorem room (h : IsWires ρ x W s) {i side : ℕ} (hi : i < W.program.ops.length) (h2 : side < 2) :
    (2 * i + side) * x.w.val + x.w.val ≤ x.values.val.length ∧ x.values.val.length ≤ 2 ^ 21 := by
  obtain ⟨a, -, b, -⟩ := sizes h
  have := block_le x.w.val (show 2 * i + side < 2 * W.program.ops.length by omega)
  rw [h.size]
  exact ⟨by nlinarith, by nlinarith⟩
omit X in
theorem known (h : IsWires ρ x W s) {i side n : ℕ} (hi : i < W.program.ops.length) (h2 : side < 2) (hn : n < W.J) :
    cell x.values.val x.w.val (2 * i + side) n = ((W.program.ops[i]!.isDot || decide (W.program.layer[i]! < s)) && W.bit side i n) := by
  rw [← h.values i hi side h2 n hn, ← cell_bitAt, h.count.1]
theorem bit_spec (h : IsWires ρ x W s) (i side n : Usize) (hi : i.val < W.program.ops.length) (h2 : side.val < 2) (hn : n.val < W.J)
    (hk : W.program.ops[i.val]!.isDot ∨ W.program.layer[i.val]! < s) :
    wires.Wires.bit x i side n ⦃ r => r.val = (W.bit side.val i.val n.val).toNat ⦄ := by
  obtain ⟨a, -, b, -⟩ := sizes h
  have r := room h hi h2
  have := h.count.1
  unfold wires.Wires.bit
  refine spec_bind (at_spec x i side (by omega) h2 a) fun p hp => spec_bind (Chain.udiv8 n) fun q hq => ?_
  refine spec_bind (uadd _ _ (by omega)) fun e he => spec_bind (vec_index _ e (by omega)) fun u hu => spec_mono (low_bit u n) fun z hz => ?_
  have k := known h hi h2 hn
  rw [show (W.program.ops[i.val]!.isDot || decide (W.program.layer[i.val]! < s)) = true by simpa using hk, Bool.true_and] at k
  rw [hz, hu, he, hp, hq, ← k]; rfl
omit X in
theorem gate_read (h : IsWires ρ x W s) (t : Usize) (ht : t.val < W.program.gates.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) x.program.gates t ⦃ r => r.val = W.program.gates[t.val]! ⦄ := by
  have := (sizes h).2.2.2.2.1
  refine spec_mono (vec_index _ t (by omega)) fun r hr => ?_
  rw [hr, ← h.program.1]; exact (word_get _ (by omega)).symm
omit X in
theorem layer_read (h : IsWires ρ x W s) (t : Usize) (ht : t.val < W.program.ops.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) x.program.layer t ⦃ r => r.val = W.program.layer[t.val]! ⦄ := by
  have := (sizes h).2.2.2.2.2.2
  refine spec_mono (vec_index _ t (by omega)) fun r hr => ?_
  rw [hr, ← h.program.1]; exact (word_get _ (by omega)).symm
omit X in
theorem pair_read {T : Type} [Inhabited T] (a : Array T 2#usize) (i : Usize) (h : i.val < 2) : a.index_usize i ⦃ y => y = a.val[i.val]! ⦄ := by
  step as ⟨y, hy⟩
  rw [hy, getElem!_pos]
end Wire
end Refine.Ogive
