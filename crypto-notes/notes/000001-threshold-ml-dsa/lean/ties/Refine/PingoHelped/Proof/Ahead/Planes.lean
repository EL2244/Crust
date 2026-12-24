import Refine.PingoHelped.Proof.Ahead.Lanes
/-! # Helpers ahead: points in the second field -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open glaze_helped.ahead
open ControlFlow Rust.Scalar
open pingo.engine (ext.Ext)
open Refine.Pingo.Eng (extVal poly plane planes bitE wd getA updA getS addU subU mulU lit15 lit8 up_loop wireAt)
open Refine.Pingo.Eng.Dr (vget vmut sget set_bang rep_bang lanes4 low_bit ratioOf phiOf digits_bit)
variable {Γ : Family}

namespace Bn
section
variable (τ : Tower)
theorem ratio_loop (t me : Usize) (ht : t.val ≤ 17) (hm : me.val < 17) (v : alloc.vec.Vec U8) (hv : v.val.length = t.val) :
    binary.weights_loop0 ⟨0#usize, t⟩ me v ⦃ r => r.val.length = t.val ∧ ∀ k < t.val, τ.byte (r.val[k]!).val = ratioOf τ me.val k ⦄ := by
  unfold binary.weights_loop0
  refine index_loop _ (fun n (r : alloc.vec.Vec U8) => r.val.length = t.val ∧ ∀ k < n, τ.byte (r.val[k]!).val = ratioOf τ me.val k) _ _ _ _ (by simp)
    ⟨hv, by simp⟩ ?_ ?_
  · rintro u it it' r hu e ⟨h1, h2⟩
    have c : (UScalar.cast .U8 u).val = u.val := by simp; omega
    have c' : (UScalar.cast .U8 me).val = me.val := by simp; omega
    simp only [binary.weights_loop0.body, e, bind_tc_ok, lift, alloc.vec.Vec.index_mut_slice_index]
    step as ⟨m, hm'⟩
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step with inverse_spec τ b as ⟨x, hx⟩
    step with mul_spec τ (m ^^^ a) x as ⟨y, hy⟩
    step with vmut r u (by omega) as ⟨_, back, _, hk⟩
    refine ⟨_, rfl, by simp [hk, h1], fun k hk' => ?_⟩
    rw [hk, set_bang _ _ _ _ (by omega)]
    split_ifs with q
    · rw [hy, hx, UScalar.val_xor, hm', ha, hb, c, c', q, ratioOf]
    · exact h2 k (by omega)
  · rintro it it' r e h
    simp only [binary.weights_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩
theorem phi_loop (t : Usize) (ht : t.val ≤ 17) (j : ℕ) (v : alloc.vec.Vec U32) (r : alloc.vec.Vec U8) (hr : r.val.length = t.val)
    (h : ∀ k < t.val, τ.byte (r.val[k]!).val = ratioOf τ j k) (i : Usize) (hi : i.val < v.val.length) :
    binary.weights_loop1_loop0 ⟨0#usize, t⟩ v r i 1#u8 ⦃ x => τ.byte x.val = phiOf τ t.val j (v.val[i.val]!).val ⦄ := by
  have e : @binary.weights_loop1_loop0 = @engine.draw.Order.new_loop1_loop0 := by
    unfold binary.weights_loop1_loop0 binary.weights_loop1_loop0.body engine.draw.Order.new_loop1_loop0 engine.draw.Order.new_loop1_loop0.body
    rw [mul_eq]; rfl
  exact e ▸ Eng.Dr.phi_loop τ t ht j v r hr h i hi
/-- One step of the sum over eight planes, from the highest on. -/
theorem horner (V : ℕ → τ.E) (k : ℕ) (hk : k < 8) : τ.z * ∑ c ∈ Finset.range k, τ.z ^ c * V (8 - k + c) + V (7 - k) =
    ∑ c ∈ Finset.range (k + 1), τ.z ^ c * V (8 - (k + 1) + c) := by
  rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, one_mul, add_zero, show 8 - (k + 1) = 7 - k by omega]
  exact congrArg (· + _) (Finset.sum_congr rfl fun c _ => by rw [pow_succ', mul_assoc, show 8 - k + c = 7 - k + (c + 1) by omega])
/-- The element whose bit i is the bit at the place pos i of plane c, where fine i holds. -/
def picked (p : List U64) (W : ℕ) (fine : ℕ → Prop) (pos : ℕ → ℕ) (c : ℕ) : τ.E := ∑ i ∈ Finset.range 256,
  (if fine i then bitE τ (wd p (c * W + pos i / 64)) (pos i % 64) else 0) * (τ.z ^ (i / 32) * τ.Z ^ (i % 32))
theorem collect {T f : ℕ} (π : Places T τ.E) (j : Fin T) (p : List U64) (W : ℕ) (fine : ℕ → Prop) (pos : ℕ → ℕ) (g : ℕ → Sets T f → τ.E)
    (h : ∀ i < 256, fine i → wireAt τ p W (pos i) = π.point (g (pos i)) j) : ∑ c ∈ Finset.range 8, τ.z ^ c * picked τ p W fine pos (8 - 8 + c) =
    π.point (fun U => ∑ i ∈ Finset.range 256, (if fine i then g (pos i) U else 0) * (τ.z ^ (i / 32) * τ.Z ^ (i % 32))) j := by
  have a : ∑ c ∈ Finset.range 8, τ.z ^ c * picked τ p W fine pos (8 - 8 + c) =
      ∑ i ∈ Finset.range 256, (if fine i then π.point (g (pos i)) j else 0) * (τ.z ^ (i / 32) * τ.Z ^ (i % 32)) := by
    simp only [picked, Finset.mul_sum, Nat.sub_self, zero_add]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    split_ifs with c
    · rw [← h i (Finset.mem_range.1 hi) c, Eng.wireAt_eq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ => by ring
    · simp
  rw [a]
  simp only [Places.point, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun U _ => by ring
  · simp
theorem dv {α : Type} (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
abbrev Bigs := zeroize.Zeroizing (alloc.vec.Vec binary.Big)
theorem zeros (n : Usize) : alloc.vec.from_elem binary.Big.Insts.CoreCloneClone binary.Big.ZERO n ⦃ v => v.val = .replicate n.val binary.Big.ZERO ⦄ :=
  spec_mono (alloc.vec.from_elem_spec _ _ n rfl) fun _ h => h.1
theorem holdsL_of {l : List binary.Big} {n : ℕ} {g : ℕ → τ.E} (hl : l.length = n) (h : ∀ e < n, bigVal τ l[e]! = g e) : HoldsL τ l ((range n).map g) :=
  List.ext_getElem (by simp [hl]) fun i h1 h2 => by
    have hi : i < n := by simpa using h2
    rw [List.getElem_map, List.getElem_map, List.getElem_range, ← h i hi, getElem!_pos l i (by omega)]
variable (hw : Words64)
include hw
theorem stacked_spec (p : Slice U64) (n : Usize) (hn : n.val < 2 ^ 16) (hp : p.val.length = 8 * (4 * n.val)) : binary.stacked p n ⦃ r =>
    r.val.val.length = n.val ∧ ∀ e < n.val, bigVal τ r.val.val[e]! =
      ∑ c ∈ Finset.range 8, τ.z ^ c * picked τ p.val (4 * n.val) (fun _ => True) (256 * e + ·) (8 - 8 + c) ⦄ := by
  have big := hw.max
  let V (e : ℕ) := picked τ p.val (4 * n.val) (fun _ => True) (256 * e + ·)
  have inner (e : Usize) (he : e.val < n.val) (o : Bigs) (ho : o.val.val.length = n.val) (h0 : bigVal τ o.val.val[e.val]! = 0) :
      binary.stacked_loop0_loop0 ⟨0#usize, 8#usize⟩ p n o e ⦃ r => r.val.val.length = n.val ∧ (∀ d, d ≠ e.val → r.val.val[d]! = o.val.val[d]!) ∧
        bigVal τ r.val.val[e.val]! = ∑ c ∈ Finset.range 8, τ.z ^ c * V e.val (8 - 8 + c) ⦄ := by
    unfold binary.stacked_loop0_loop0
    refine index_loop _ (fun k (r : Bigs) => r.val.val.length = n.val ∧ (∀ d, d ≠ e.val → r.val.val[d]! = o.val.val[d]!) ∧
      bigVal τ r.val.val[e.val]! = ∑ c ∈ Finset.range k, τ.z ^ c * V e.val (8 - k + c)) _ _ _ _ (by simp) ⟨ho, fun _ _ => rfl, by simpa using h0⟩ ?_ ?_
    · rintro i it it' r hi e0 ⟨h1, h2, h3⟩
      replace hi : i.val < 8 := hi
      simp only [binary.stacked_loop0_loop0.body, e0, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
        alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
      step with vget r.val e (by omega) as ⟨b, hb⟩
      step with double_spec τ b as ⟨b1, g1⟩
      step as ⟨i1, k1⟩
      step as ⟨i2, k2⟩
      have bound : i2.val * n.val ≤ 28 * n.val := Nat.mul_le_mul_right _ (by omega)
      step as ⟨i3, k3⟩
      step as ⟨i4, k4⟩
      step as ⟨i5, k5⟩
      step as ⟨s, s1, s2⟩
      have ls : 4 ≤ s.length := by rw [s2]; show _ ≤ p.val.length - _; omega
      step with words_spec τ s ls as ⟨b2, g2⟩
      step with plus_spec τ b1 b2 as ⟨b3, g3⟩
      step with vmut r.val e (by omega) as ⟨_, back, _, hk⟩
      refine ⟨_, rfl, by simp [hk, h1], fun d hd => by dsimp only; rw [hk, set_bang _ _ _ _ (by omega), if_neg hd, h2 d hd], ?_⟩
      dsimp only
      rw [hk, set_bang _ _ _ _ (by omega), if_pos rfl, g3, g1, hb, h3, ← horner τ _ _ hi, g2, valueOf]
      refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
      have hj := Finset.mem_range.1 hj
      have at5 : i5.val = (7 - i.val) * (4 * n.val) + 4 * e.val := by rw [k5, k3, k2, k4, show i1.val = 7 - i.val by omega]; ring
      rw [if_pos trivial, mul_assoc, bitE, digits_bit _ (by rw [List.length_take]; exact min_eq_left ls) j hj,
        show (256 * e.val + j) / 64 = 4 * e.val + j / 64 by omega, show (256 * e.val + j) % 64 = j % 64 by omega, s1, at5, wd]
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take, if_pos (show j / 64 < 4 by omega), List.getElem?_drop, add_assoc]
    · rintro it it' r e0 h
      simp only [binary.stacked_loop0_loop0.body, e0, bind_tc_ok]
      exact ⟨_, rfl, h⟩
  unfold binary.stacked binary.stacked_loop0
  step with zeros n as ⟨v, hv⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  refine index_loop _ (fun k (r : Bigs) => r.val.val.length = n.val ∧ ∀ e < n.val, bigVal τ r.val.val[e]! =
    if e < k then ∑ c ∈ Finset.range 8, τ.z ^ c * V e (8 - 8 + c) else 0) _ _ _ _ (by simp)
    ⟨by simp [hv], fun e he => by dsimp only; rw [hv, rep_bang _ _ _ he, big_zero, if_neg (by simp)]⟩ ?_ ?_
  · rintro e it it' r he e0 ⟨h1, h2⟩
    simp only [binary.stacked_loop0.body, e0, bind_tc_ok]
    step with inner e he r h1 (by rw [h2 _ he, if_neg (lt_irrefl _)]) as ⟨r', g1, g2, g3⟩
    refine ⟨_, rfl, g1, fun d hd => ?_⟩
    by_cases c : d = e.val
    · rw [c, g3, if_pos (by omega)]
    · rw [g2 d c, h2 d hd]; simp only [show d < e.val + 1 ↔ d < e.val by omega]
  · rintro it it' r e0 ⟨h1, h2⟩
    simp only [binary.stacked_loop0.body, e0, bind_tc_ok]
    exact ⟨_, rfl, h1, fun e he => by rw [h2 e he, if_pos he]⟩
/-- The place of bit i of the element for attempt k. -/
def spot (S k i : ℕ) : ℕ := 16 * (k * S + i / 13) + i % 13
theorem slotted_spec (p : Slice U64) (W S n : Usize) (hn : n.val ≤ 2 ^ 16) (hS : S.val ≤ 17) (hW : S.val * n.val ≤ 4 * W.val) (hl : W.val < 2 ^ 32)
    (hp : p.val.length = 8 * W.val) : binary.slotted p W S n ⦃ r => r.val.val.length = n.val ∧ ∀ k < n.val, bigVal τ r.val.val[k]! =
      ∑ c ∈ Finset.range 8, τ.z ^ c * picked τ p.val W.val (· / 13 < S.val) (spot S.val k) (8 - 8 + c) ⦄ := by
  have big := hw.max
  let V (k : ℕ) := picked τ p.val W.val (· / 13 < S.val) (spot S.val k)
  have fill (k i : Usize) (hk : k.val < n.val) (hi : i.val < 8) (u : zeroize.Zeroizing (alloc.vec.Vec U16)) (hu : u.val.val.length = S.val) :
      binary.slotted_loop0_loop0_loop0 ⟨0#usize, S⟩ p W S u k i ⦃ r => r.val.val.length = S.val ∧ ∀ a < S.val, ∀ l < 16, (r.val.val[a]!).val.testBit l =
        (wd p.val ((7 - i.val) * W.val + (k.val * S.val + a) / 4)).testBit (16 * ((k.val * S.val + a) % 4) + l) ⦄ := by
    have room : (k.val + 1) * S.val ≤ n.val * S.val := Nat.mul_le_mul_right _ hk
    rw [add_mul, one_mul, mul_comm n.val] at room
    have most : S.val * n.val ≤ 17 * 2 ^ 16 := Nat.mul_le_mul hS hn
    unfold binary.slotted_loop0_loop0_loop0
    refine index_loop _ (fun m (r : zeroize.Zeroizing (alloc.vec.Vec U16)) => r.val.val.length = S.val ∧ ∀ a < m, ∀ l < 16, (r.val.val[a]!).val.testBit l =
      (wd p.val ((7 - i.val) * W.val + (k.val * S.val + a) / 4)).testBit (16 * ((k.val * S.val + a) % 4) + l)) _ _ _ _ (by simp) ⟨hu, by simp⟩ ?_ ?_
    · rintro a it it' r ha e0 ⟨h1, h2⟩
      simp only [binary.slotted_loop0_loop0_loop0.body, e0, bind_tc_ok, uncurry_apply_pair, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
        alloc.vec.Vec.index_mut_slice_index]
      step as ⟨i1, k1⟩
      step as ⟨x, kx⟩
      step as ⟨i2, k2⟩
      have bound : i2.val * W.val ≤ 7 * W.val := Nat.mul_le_mul_right _ (by omega)
      step as ⟨i3, k3⟩
      step as ⟨i4, k4⟩
      step as ⟨i5, k5⟩
      step with sget p i5 (by omega) as ⟨y, hy⟩
      step as ⟨i7, k7⟩
      step as ⟨i8, k8⟩
      step as ⟨i9, k9, _⟩
      step with vmut r.val a (by omega) as ⟨_, back, _, hb⟩
      refine ⟨_, rfl, by simp [hb, h1], fun d hd l hl' => ?_⟩
      dsimp only
      rw [hb, set_bang _ _ _ _ (by omega)]
      split_ifs with c
      · rw [UScalar.cast_val_eq, Nat.testBit_mod_two_pow, decide_eq_true (show l < UScalarTy.U16.numBits from hl'), Bool.true_and, k9, Nat.testBit_shiftRight,
          hy, k8, k7, k5, k4, k3, kx, k1, c, show i2.val = 7 - i.val by omega, wd]
      · exact h2 d (by omega) l hl'
    · rintro it it' r e0 h
      simp only [binary.slotted_loop0_loop0_loop0.body, e0, bind_tc_ok]
      exact ⟨_, rfl, h⟩
  have inner (k : Usize) (hk : k.val < n.val) (o : Bigs) (ho : o.val.val.length = n.val) (h0 : bigVal τ o.val.val[k.val]! = 0) (u) (hu : u.val.val.length = S.val) :
      binary.slotted_loop0_loop0 ⟨0#usize, 8#usize⟩ p W S o u k ⦃ r u' => u'.val.val.length = S.val ∧ r.val.val.length = n.val ∧
        (∀ d, d ≠ k.val → r.val.val[d]! = o.val.val[d]!) ∧ bigVal τ r.val.val[k.val]! = ∑ c ∈ Finset.range 8, τ.z ^ c * V k.val (8 - 8 + c) ⦄ := by
    unfold binary.slotted_loop0_loop0
    refine index_loop _ (fun m (y : Bigs × zeroize.Zeroizing (alloc.vec.Vec U16)) => y.2.val.val.length = S.val ∧ y.1.val.val.length = n.val ∧
      (∀ d, d ≠ k.val → y.1.val.val[d]! = o.val.val[d]!) ∧ bigVal τ y.1.val.val[k.val]! = ∑ c ∈ Finset.range m, τ.z ^ c * V k.val (8 - m + c))
      _ _ _ _ (by simp) ⟨hu, ho, fun _ _ => rfl, by simpa using h0⟩ ?_ ?_
    · rintro i it it' ⟨r, u⟩ hi e0 ⟨h0, h1, h2, h3⟩
      replace hi : i.val < 8 := hi
      dsimp only at h0 h1 h2 h3
      simp only [binary.slotted_loop0_loop0.body, e0, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
        alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
      step with fill k i hk hi u h0 as ⟨u', f1, f2⟩
      step with vget r.val k (by omega) as ⟨b, hb⟩
      step with double_spec τ b as ⟨b1, g1⟩
      step with of_bits_spec τ u'.val.deref (by rw [Slice.length, dv]; omega) as ⟨b2, g2⟩
      step with plus_spec τ b1 b2 as ⟨b3, g3⟩
      step with vmut r.val k (by omega) as ⟨_, back, _, hk'⟩
      refine ⟨_, rfl, f1, by simp [hk', h1], fun d hd => by dsimp only; rw [hk', set_bang _ _ _ _ (by omega), if_neg hd, h2 d hd], ?_⟩
      dsimp only
      rw [hk', set_bang _ _ _ _ (by omega), if_pos rfl, g3, g1, hb, h3, ← horner τ _ _ hi, g2, bitsIn, valueOf]
      refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
      have len : (nats u'.val.deref.val).length = S.val := by rw [← f1, dv]; simp [nats]
      rw [bits_bit, len, mul_assoc]
      split_ifs with c
      · have m13 : j % 13 < 13 := Nat.mod_lt _ (by norm_num)
        rw [decide_eq_true c, Bool.true_and, dv, Sd.nats_bang _ _ (by omega), ← getElem!_pos u'.val.val _ (by omega),
          f2 _ c _ (by omega), bitE, spot, show (16 * (k.val * S.val + j / 13) + j % 13) / 64 = (k.val * S.val + j / 13) / 4 by omega,
          show (16 * (k.val * S.val + j / 13) + j % 13) % 64 = 16 * ((k.val * S.val + j / 13) % 4) + j % 13 by omega]
      · simp [c]
    · rintro it it' ⟨r, u⟩ e0 h
      simp only [binary.slotted_loop0_loop0.body, e0, bind_tc_ok]
      exact ⟨_, rfl, h⟩
  unfold binary.slotted binary.slotted_loop0
  step with zeros n as ⟨v, hv⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  step as ⟨u, hu, _⟩
  refine index_loop _ (fun m (y : Bigs × zeroize.Zeroizing (alloc.vec.Vec U16)) => y.2.val.val.length = S.val ∧ y.1.val.val.length = n.val ∧
    ∀ e < n.val, bigVal τ y.1.val.val[e]! = if e < m then ∑ c ∈ Finset.range 8, τ.z ^ c * V e (8 - 8 + c) else 0) _ _ _ _ (by simp)
    ⟨by simp [hu], by simp [hv], fun e he => by dsimp only; rw [hv, rep_bang _ _ _ he, big_zero, if_neg (by simp)]⟩ ?_ ?_
  · rintro e it it' ⟨r, u⟩ he e0 ⟨h0, h1, h2⟩
    simp only [binary.slotted_loop0.body, e0, bind_tc_ok]
    step with inner e he r h1 (by rw [h2 _ he, if_neg (lt_irrefl _)]) u h0 as ⟨r', u', g0, g1, g2, g3⟩
    refine ⟨_, rfl, g0, g1, fun d hd => ?_⟩
    dsimp only at h2 ⊢
    by_cases c : d = e.val
    · rw [c, g3, if_pos (by omega)]
    · rw [g2 d c, h2 d hd]; simp only [show d < e.val + 1 ↔ d < e.val by omega]
  · rintro it it' ⟨r, u⟩ e0 ⟨_, h1, h2⟩
    simp only [binary.slotted_loop0.body, e0, bind_tc_ok]
    exact ⟨_, rfl, h1, fun e he => by rw [h2 e he, if_pos he]⟩
end
end Bn
open Bn

variable {R : Rig Γ} {p : engine.Parts} {Z : Form} {z : Sizes} (c : Rigged R p Z z)
include c
theorem Rigged.small : Γ.row.f + 1 ≤ Γ.row.active ∧ Γ.row.active ≤ Γ.row.T ∧ 5 ≤ Γ.row.T ∧ Γ.row.T ≤ 17 ∧ Γ.row.N ≤ 25 := by
  obtain ⟨_, ⟨d, hd, -⟩, -⟩ := c.parts
  exact row_facts hd
theorem small_spec : binary.weights p.seeds ⦃ w => SmallIs R p.seeds w.val ⦄ := by
  obtain ⟨_, hp⟩ := c.parts
  obtain ⟨ht, -, hm, -, hT, -⟩ := hp.seeds
  have hj := R.K.j.2
  have most := hp.seeds.listed.1.count
  have big := c.words.max
  have phi (U : Finset (Fin Γ.row.T)) : phiOf R.τ Γ.row.T R.K.j (word U) = R.π.phi U (R.π.x R.K.j) := by
    rw [phiOf, Finset.prod_range, Places.phi, ← Finset.prod_filter]
    refine Finset.prod_congr (Finset.ext fun k => by simp [Sd.testBit_word]) fun k _ => ?_
    rw [ratioOf, Eng.byte_xor, R.counts, R.counts, div_eq_mul_inv, CharTwo.sub_eq_add, add_comm]
  unfold binary.weights binary.weights_loop1
  step as ⟨v, hv, _⟩
  step with ratio_loop R.τ p.seeds.t p.seeds.me (by omega) (by omega) v (by simp [hv]) as ⟨r, r1, r2⟩
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => o.val.length = k ∧ ∀ i < k, R.τ.byte (o.val[i]!).val =
    phiOf R.τ Γ.row.T R.K.j (p.seeds.sets.val[i]!).val) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' o hi e ⟨h1, h2⟩
    replace hi : i.val < p.seeds.sets.val.length := by simpa using hi
    have most : p.seeds.sets.val.length ≤ 2 ^ 16 := most
    simp only [binary.weights_loop1.body, e, bind_tc_ok]
    step with phi_loop R.τ p.seeds.t (by omega) _ p.seeds.sets r r1 r2 i hi as ⟨x, hx⟩
    step as ⟨o', ho⟩
    refine ⟨_, rfl, by simp [ho, h1], fun k hk => ?_⟩
    rw [ho]
    by_cases d : k = i.val
    · rw [d, ← h1, List.getElem!_eq_getElem?_getD, List.getElem?_concat_length, Option.getD_some, hx, ht, hm, h1]
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD, h2 k (by omega)]
  · rintro it it' o e ⟨h1, h2⟩
    simp only [binary.weights_loop1.body, e, bind_tc_ok]
    exact ⟨_, rfl, by simpa using h1, fun i hi U hU => by rw [h2 i (h1 ▸ hi), hU, phi]⟩
/-- The planes hold the points of the bits that the sets give. -/
theorem planes_spec {t l} (h : Named t l) (w : Slice U8) (hw : SmallIs R p.seeds w.val) (x : Slice U8) (hx : x.length ≤ 95) (W S : Usize)
    (hW : W.val < 2 ^ 32) (hS : S.val ≤ 17) : binary.planes p.seeds w t x W S ⦃ r => r.val.val.length = 8 * W.val ∧ ∀ i < 64 * W.val,
      wireAt R.τ r.val.val W.val i = R.π.point (fun U => given R.τ S.val (word U.1) (R.K.ofSet l (bytes x.val) U) i) R.K.j ⦄ := by
  obtain ⟨_, hp⟩ := c.parts
  obtain ⟨wf, ls, L⟩ := hp.seeds.listed
  have big := c.words.max
  have most : p.seeds.sets.val.length ≤ 2 ^ 16 := wf.count
  let term (i n : ℕ) : R.τ.E := if n < p.seeds.sets.val.length then
    R.τ.byte (w.val[n]!).val * given R.τ S.val (p.seeds.sets.val[n]!).val (Sd.flowOf p.seeds l (bytes x.val) n) i else 0
  unfold binary.planes binary.planes_loop0
  step with label_on h as ⟨a, ha⟩
  step with ha x hx as ⟨on, hon⟩
  simp only [stream.Four.idle, bind_tc_ok, zeroize.Zeroizing.new]
  step as ⟨n, hn⟩
  step as ⟨q, hq, _⟩
  step with core.num.Usize.div_ceil_spec p.seeds.sets.len stream.LANES (by rw [lanes4]; omega) as ⟨N, hN⟩
  rw [lanes4] at hN
  replace hN : N.val = (p.seeds.sets.val.length + 3) / 4 := by simpa using hN
  refine index_loop _ (fun k (y : stream.Four × Bn.Kept) => y.2.val.val.length = 8 * W.val ∧ ∀ i < 64 * W.val,
    wireAt R.τ y.2.val.val W.val i = ∑ n ∈ Finset.range (4 * k), term i n) _ _ _ _ (by simp) ⟨by simp [hq, hn], fun i _ => ?_⟩ ?_ ?_
  · dsimp only
    rw [hq, Eng.wireAt_eq]; simp [Eng.wd_replicate, Eng.bitE_zero]
  · rintro k it it' ⟨f0, r⟩ hk e ⟨h1, h2⟩
    dsimp only at h1 h2
    have four := lanes4
    simp only [binary.planes_loop0.body, e, bind_tc_ok]
    step as ⟨s, hs⟩
    rw [four] at hs
    step with lanes_spec p.seeds s (by omega) as ⟨b, hb⟩
    have inside (m : ℕ) (hm : m < 4) : (b.val[m]!).val < p.seeds.sets.val.length := by rw [hb m hm, laneOf]; split_ifs <;> omega
    step with turn_spec p.seeds wf b inside hon f0 as ⟨f1, hf⟩
    step with core.num.Usize.div_ceil_spec W stream.WORDS (by rw [Eng.Dr.words17]; omega) as ⟨P, hP⟩
    rw [Eng.Dr.words17] at hP
    step with add_streams R.τ c.words W hW p.seeds.sets S hS b inside w hw.1 k (by omega) r h1 P (by omega) hf as ⟨f2, r', g⟩
    refine ⟨_, rfl, g.1, fun i hi => ?_⟩
    dsimp only
    rw [g.2 i hi, h2 i hi, mul_add, mul_one, Finset.sum_range_add]
    refine congrArg _ (Finset.sum_congr rfl fun m hm => ?_)
    simp only [added, term]
    split_ifs with d
    · rw [hb m (Finset.mem_range.1 hm), laneOf, hs, if_pos d]
    · rfl
  · rintro it it' ⟨f0, r⟩ e ⟨h1, h2⟩
    simp only [binary.planes_loop0.body, e, bind_tc_ok]
    refine ⟨_, rfl, h1, fun i hi => ?_⟩
    rw [h2 i hi, ← Finset.sum_subset (Finset.range_mono (show p.seeds.sets.val.length ≤ 4 * N.val by omega)) fun n _ hn => if_neg (by simpa using hn),
      Places.point]
    have len : p.seeds.sets.val.length = ls.length := L.len
    refine L.sum _ _ _ fun n hn => ?_
    rw [if_pos (len ▸ hn), hw.2 n (hw.1.trans L.len ▸ hn) _ (L.set n hn), L.flow n hn, show (p.seeds.sets.val[n]!).val = _ from L.set n hn]
    rfl
theorem commonL_spec {t l} (h : Named t l) (w : Slice U8) (hw : SmallIs R p.seeds w.val) (x : Slice U8) (hx : x.length ≤ 95) (n : Usize) (hn : n.val ≤ 17) :
    binary.common p.seeds w t x n ⦃ r => HoldsL R.τ r.val.val (commonL R l (bytes x.val) n.val) ⦄ := by
  have big := c.words.max
  unfold binary.common
  step as ⟨W, hW⟩
  step with planes_spec c h w hw x hx W 0#usize (by omega) (by simp) as ⟨q, q1, q2⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  rw [hW, ← dv] at q1 q2
  refine spec_mono (stacked_spec R.τ c.words q.val.deref n (by omega) q1) fun r hr => holdsL_of R.τ hr.1 fun e he => ?_
  rw [hr.2 e he, collect R.τ R.π R.K.j _ _ _ _ (fun i U => given R.τ 0 (word U.1) (R.K.ofSet l (bytes x.val) U) i) fun i hi _ => q2 _ (by omega)]
  refine congrArg (R.π.point · _) (funext fun U => ?_)
  rw [Tower.get, valueOf]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Sd.num_bytes, Sd.num_testBit, decide_eq_true (show i < 8 * 32 from Finset.mem_range.1 hi), Bool.true_and,
    show 8 * (32 * e) = 256 * e by ring, if_pos trivial, given, keep, mul_assoc]
  simp
theorem bitsL_spec {t l} (h : Named t l) (w : Slice U8) (hw : SmallIs R p.seeds w.val) (x : Slice U8) (hx : x.length ≤ 95) (n : Usize) (hn : n.val ≤ 2 ^ 16) :
    binary.bits p.seeds w t x z.signers n ⦃ r => HoldsL R.τ r.val.val ((range n.val).map (bitsL R l (bytes x.val))) ⦄ := by
  have big := c.words.max
  obtain ⟨f1, f2, -, f4, -⟩ := c.small
  have hS : z.signers.val = Γ.row.active := c.sizes.2.2.2.2.2.1
  have most : z.signers.val * n.val ≤ 17 * 2 ^ 16 := Nat.mul_le_mul (by omega) hn
  unfold binary.bits
  step as ⟨m, hm⟩
  step with core.num.Usize.div_ceil_spec m 4#usize (by simp) as ⟨W, hW⟩
  replace hW : W.val = (m.val + 3) / 4 := by simpa using hW
  step with planes_spec c h w hw x hx W z.signers (by omega) (by omega) as ⟨q, q1, q2⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  rw [← dv] at q1 q2
  refine spec_mono (slotted_spec R.τ c.words q.val.deref W z.signers n hn (by omega) (by omega) (by omega) q1) fun r hr => holdsL_of R.τ hr.1 fun k hk => ?_
  have room : (k + 1) * z.signers.val ≤ n.val * z.signers.val := Nat.mul_le_mul_right _ hk
  rw [add_mul, one_mul, mul_comm n.val] at room
  rw [hr.2 k hk, collect R.τ R.π R.K.j _ _ _ _ (fun i U => given R.τ z.signers.val (word U.1) (R.K.ofSet l (bytes x.val) U) i) fun i hi d =>
    q2 _ (by unfold spot; omega), hS]
  refine congrArg (R.π.point · _) (funext fun U => ?_)
  rw [bitsIn, valueOf]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bits_bit, List.length_map, show (signing Γ).length = Γ.row.active by simp [signing, f2], mul_assoc]
  split_ifs with d
  · have m13 : i % 13 < 13 := Nat.mod_lt _ (by norm_num)
    have a : ((signing Γ).map fun a => if a ∈ U.1 then 0 else number (read (R.K.ofSet l (bytes x.val) U) (2 * (k * Γ.row.active + a)) 2))[i / 13]! =
        if (⟨i / 13, by omega⟩ : Place Γ) ∈ U.1 then 0 else number (read (R.K.ofSet l (bytes x.val) U) (2 * (k * Γ.row.active + i / 13)) 2) := by
      rw [getElem!_pos _ _ (by simp [signing]; omega)]; simp [signing]
    have s : spot Γ.row.active k i / 16 % Γ.row.active = i / 13 := by
      rw [show spot Γ.row.active k i / 16 = k * Γ.row.active + i / 13 by unfold spot; omega, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt d]
    have u := Sd.testBit_word U.1 ⟨i / 13, by omega⟩
    rw [decide_eq_true d, Bool.true_and, a, given, keep, s, decide_eq_false (show ¬ Γ.row.active = 0 by omega), Bool.false_or]
    split_ifs with y
    · rw [u.2 y]; simp
    · rw [Bool.eq_false_iff.2 (mt u.1 y), ← Sd.num_bytes, Sd.num_testBit, decide_eq_true (show i % 13 < 8 * 2 by omega), spot,
        show 8 * (2 * (k * Γ.row.active + i / 13)) = 16 * (k * Γ.row.active + i / 13) by ring]
      simp
  · simp [d]

end Refine.PingoHelped.Ahead
