import Refine.LargeEngine.Proof.Texts.Bits
import Refine.LargeEngine.Proof.Numbers.Ring
import Refine.LargeEngine.Proof.Planes
/-! # Texts that grow -/
noncomputable section
namespace Refine.LargeEngine.Proof.Texts
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Refine.LargeEngine.Proof.Numbers (usize_max ring_eq mask_spec)
open large_engine.base (Ring Planes)
open large_engine.text (Text)

theorem width_le {ρ : Ring} {bits : ℕ} (h : Width ρ bits) : 1 ≤ bits ∧ bits ≤ 104 ∧ (64 < bits → ρ = .Huge) ∧ (ρ = .Bit → bits = 1) := by
  cases ρ <;> simp only [Width, bitsOf] at h <;> simp <;> omega
theorem bit_at {l : List U64} {k j : ℕ} (hk : k < l.length) (hj : j < 64) : (l[k]).val.testBit j = bit l (64 * k + j) := Copy.bit_at l k j hk hj
theorem wrote_bit {t : Text} {l : Bits} (h : Wrote t l) (i : ℕ) : bit t.words.val i = l.getD i false := by
  rw [SeedEngine.bit, h.value, testBit_ofBits]
theorem wrote_of_bits {t : Text} {l : Bits} (h1 : t.len.val = l.length) (h2 : l.length ≤ 64 * t.words.val.length)
    (h3 : ∀ i, SeedEngine.bit t.words.val i = l.getD i false) : Wrote t l :=
  ⟨h1, h2, Nat.eq_of_testBit_eq fun i => by rw [testBit_ofBits]; exact h3 i⟩
theorem high_bit (x : U64) {j : ℕ} (h : 64 ≤ j) : x.val.testBit j = false :=
  Nat.testBit_lt_two_pow (x.hBounds.trans_le (Nat.pow_le_pow_right (by norm_num) h))

theorem add_spec (W : Words64) {t : Text} {l : Bits} (h : Wrote t l) (v : U64) (bits : Usize) (hb : bits.val ≤ 64) (hv : v.val < 2 ^ bits.val)
    (hl : l.length < 2 ^ 63) (hr : l.length / 64 + 2 ≤ t.words.val.length) :
    Text.add t v bits ⦃ r => Wrote r (l ++ toBits bits.val v.val) ∧ r.words.val.length = t.words.val.length ⦄ := by
  unfold Text.add
  have := usize_max W
  have := h.len
  step as ⟨w, hw⟩
  step as ⟨s, hs⟩
  step as ⟨a, ha⟩
  step as ⟨x, back, hx, hback⟩
  step as ⟨x', hx'⟩
  step as ⟨b, hb1⟩
  step as ⟨s', hs'⟩
  step as ⟨b', hb2⟩
  step as ⟨w', hw'⟩
  have e0 : (back x').val = t.words.val.set w.val x' := by rw [hback, alloc.vec.Vec.set_val_eq]
  have e0' : (back x').val.length = t.words.val.length := by rw [e0, List.length_set]
  step as ⟨y, back', hy, hback'⟩
  step as ⟨y', hy'⟩
  step as ⟨n, hn⟩
  have e1 : (back' y').val = (t.words.val.set w.val x').set w'.val y' := by rw [hback', alloc.vec.Vec.set_val_eq, e0]
  have big : ∀ j, bits.val ≤ j → v.val.testBit j = false := fun j hj => Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right (by norm_num) hj))
  refine ⟨wrote_of_bits (by simp; omega) (by simp [e1]; omega) fun i => ?_, by simp [e1]⟩
  have old := wrote_bit h i
  have new : (l ++ toBits bits.val v.val).getD i false = (l.getD i false || (decide (l.length ≤ i) && v.val.testBit (i - l.length))) := by
    by_cases c : i < l.length
    · rw [List.getD_append _ _ _ _ c, decide_eq_false (by omega)]; simp
    · rw [List.getD_append_right _ _ _ _ (by omega), getD_toBits, List.getD_eq_default _ _ (by omega), decide_eq_true (by omega : l.length ≤ i)]
      by_cases d : i - l.length < bits.val
      · simp [d]
      · simp [d, big _ (by omega : bits.val ≤ i - l.length)]
  show SeedEngine.bit (back' y').val i = _
  rw [new, e1, Copy.bit_set _ _ _ (by simp; omega), Copy.bit_set _ _ _ (by omega), ← old]
  split
  · rename_i c
    have ey : y = t.words.val[w'.val]'(by omega) := by rw [hy]; simp only [e0]; rw [List.getElem_set_ne (by omega)]
    rw [hy', UScalar.val_or, Nat.testBit_or, ey, bit_at _ (by omega), show 64 * w'.val + i % 64 = i by omega, hb2, hb1,
      Nat.testBit_shiftRight, Nat.testBit_shiftRight, decide_eq_true (by omega), Bool.true_and]
    congr 2; omega
  · split
    · rename_i c
      rw [hx', UScalar.val_or, Nat.testBit_or, hx, bit_at _ (by omega), show 64 * w.val + i % 64 = i by omega, Copy.shl_bit ha _ (by omega)]
      by_cases d : l.length ≤ i
      · rw [decide_eq_true d, decide_eq_true (by omega)]; congr 3; omega
      · rw [decide_eq_false d, decide_eq_false (by omega)]; simp
    · by_cases d : l.length ≤ i
      · rw [high_bit v (by omega)]; simp
      · rw [decide_eq_false d]; simp

theorem and_mask {x m r : U64} {k : ℕ} (hm : m.val = 2 ^ k - 1) (h : r.val = (x &&& m).val) : r.val = x.val % 2 ^ k := h.trans (Scalar.and_low hm)
theorem lane_bits {ty : UScalarTy} (x : List (UScalar ty)) (k n : ℕ) (h : n ≤ 64) :
    (List.range (64 * k + n)).flatMap (fun i => toBits 1 (lane .Bit x i)) =
      (List.range (64 * k)).flatMap (fun i => toBits 1 (lane .Bit x i)) ++ toBits n ((nats x).getD k 0) := by
  rw [List.range_add, List.flatMap_append, List.flatMap_map, toBits, List.map_eq_flatMap]
  refine congrArg _ (List.flatMap_congr fun j hj => ?_)
  have := List.mem_range.1 hj
  simp only [lane, show (64 * k + j) / 64 = k by omega, show (64 * k + j) % 64 = j by omega]
  cases ((nats x).getD k 0).testBit j <;> rfl
theorem lanes_length {ty : UScalarTy} (ρ : Ring) (x : List (UScalar ty)) (w n : ℕ) :
    ((List.range n).flatMap fun i => toBits w (lane ρ x i)).length = n * w := by simp [List.length_flatMap]

variable {Self : Type} {ty : UScalarTy} (B : base.Base Self (UScalar ty)) (ρ : Ring) [L : Laws B ρ]
include L
theorem put_spec {t : Text} {l : Bits} (h : Wrote t l) (x : Slice (UScalar ty)) (count bits : Usize) (hw : Width ρ bits.val)
    (hl : l.length + count.val * bits.val < 2 ^ 63) (hx : count.val ≤ per ρ * x.val.length) :
    Text.put B t x count bits ⦃ r => Wrote r (l ++ (List.range count.val).flatMap fun i => toBits bits.val (lane ρ x.val i)) ⦄ := by
  unfold Text.put
  have W := L.words64
  have := usize_max W
  have := h.len
  obtain ⟨w1, w2, w3, w4⟩ := width_le hw
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨n, hn⟩
  step with alloc.vec.Vec.resize_spec core.clone.CloneU64 t.words n 0#u64 (by simp) as ⟨v, hv⟩
  have en : v.val.length = (l.length + count.val * bits.val) / 64 + 2 := by simp [hv, List.resize]; omega
  have h0 : Wrote { t with words := v } l := wrote_of_bits h.len (by show _ ≤ 64 * v.val.length; omega) fun i => by
    show SeedEngine.bit v.val i = _
    by_cases d : i / 64 < n.val
    · rw [← wrote_bit h, bit_eq, bit_eq, hv]
      by_cases d' : i / 64 < t.words.val.length <;> simp [List.resize, List.getElem!_eq_getElem?_getD, List.getElem?_append, d, d']
      rw [List.getElem?_replicate, if_pos (by omega)]
      exact Nat.zero_testBit _
    · rw [bit_eq, getElem!_neg _ _ (by omega), List.getD_eq_default _ _ (by omega)]; exact Nat.zero_testBit _
  rw [L.ring, bind_tc_ok, ring_eq, bind_tc_ok]
  split
  · rename_i c
    obtain rfl : ρ = .Bit := of_decide_eq_true c
    have e1 := w4 rfl
    simp only [per, e1, mul_one] at hx hl en ⊢
    step as ⟨m, hm⟩
    unfold Text.put_loop0
    refine index_loop _ (fun k (s : Text) => Wrote s (l ++ (List.range (min (64 * k) count.val)).flatMap fun i => toBits 1 (lane .Bit x.val i)) ∧
      s.words.val.length = v.val.length) _ _ _ _ (by simp) ⟨by simpa using h0, rfl⟩ ?_ ?_
    · rintro i it it' s hi e ⟨g1, g2⟩
      simp only [Text.put_loop0.body, e, bind_tc_ok]
      step as ⟨j, hj⟩
      step as ⟨left, hleft⟩
      step as ⟨here, hhere⟩
      have eh : here.val = min 64 (count.val - 64 * i.val) := by rw [hhere]; scalar_tac
      step with L.word rfl x i (by omega) as ⟨y, hy⟩
      step with mask_spec here (by omega) (by omega) as ⟨k, hk⟩
      step as ⟨z, hz⟩
      have ez := and_mask hk hz
      rw [show min (64 * i.val) count.val = 64 * i.val by omega] at g1
      step with add_spec W g1 z here (by omega) (ez ▸ Nat.mod_lt _ (by positivity)) (by rw [List.length_append, lanes_length]; omega)
        (by rw [List.length_append, lanes_length]; omega) as ⟨s', k1, k2⟩
      refine ⟨_, rfl, ?_, k2.trans g2⟩
      rwa [show min (64 * (i.val + 1)) count.val = 64 * i.val + here.val by omega, lane_bits _ _ _ (by omega), ← List.append_assoc, ← hy,
        ← toBits_mod le_rfl y.val, ← ez]
    · rintro it it' s e ⟨g1, -⟩
      simp only [Text.put_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨s, rfl, by rwa [show min (64 * m.val) count.val = count.val by omega] at g1⟩
  · rename_i c
    have hp : per ρ = 1 := by cases ρ <;> simp_all [per]
    unfold Text.put_loop1
    refine index_loop _ (fun k (s : Text) => Wrote s (l ++ (List.range k).flatMap fun i => toBits bits.val (lane ρ x.val i)) ∧
      s.words.val.length = v.val.length) _ _ _ _ (by simp) ⟨by simpa using h0, rfl⟩ ?_ ?_
    · rintro i it it' s hi e ⟨g1, g2⟩
      have hm : (i.val + 1) * bits.val ≤ count.val * bits.val := Nat.mul_le_mul_right _ hi
      rw [Nat.succ_mul] at hm
      simp only [Text.put_loop1.body, e, bind_tc_ok]
      step with L.get x i (by omega) as ⟨y, hy⟩
      step as ⟨m, hm1⟩
      have em : m.val = min bits.val 64 := by rw [hm1]; scalar_tac
      step with mask_spec m (by omega) (by omega) as ⟨k, hk⟩
      step as ⟨z, hz⟩
      have ez := and_mask hk hz
      step as ⟨m', hm2⟩
      obtain rfl : m' = m := hm2.trans hm1.symm
      step with add_spec W g1 z m' (by omega) (ez ▸ Nat.mod_lt _ (by positivity)) (by rw [List.length_append, lanes_length]; omega)
        (by rw [List.length_append, lanes_length]; omega) as ⟨s', k1, k2⟩
      rw [ez, toBits_mod le_rfl, hy, toBits_mod (by omega)] at k1
      split
      · rename_i d
        have d : 64 < bits.val := by scalar_tac
        step with L.high x i (by omega) as ⟨u, hu⟩
        step as ⟨p, hp1⟩
        step with mask_spec p (by omega) (by omega) as ⟨k', hk'⟩
        step as ⟨z', hz'⟩
        have ez' := and_mask hk' hz'
        step as ⟨p', hp2⟩
        step with add_spec W k1 z' p' (by omega) (by rw [ez', hp2, hp1]; exact Nat.mod_lt _ (by positivity))
          (by rw [List.length_append, List.length_append, lanes_length, toBits_length]; omega)
          (by rw [List.length_append, List.length_append, lanes_length, toBits_length]; omega) as ⟨s2, k3, k4⟩
        refine ⟨_, rfl, ?_, k4.trans (k2.trans g2)⟩
        rw [ez', toBits_mod (by omega), hu, show m'.val = 64 by omega, List.append_assoc, ← toBits_add,
          show 64 + p'.val = bits.val by omega] at k3
        simpa [List.range_succ] using k3
      · rename_i d
        have d : bits.val ≤ 64 := by scalar_tac
        refine (spec_ok _).2 ⟨_, rfl, ?_, k2.trans g2⟩
        rw [show m'.val = bits.val by omega] at k1
        simpa [List.range_succ] using k1
    · rintro it it' s e ⟨g1, -⟩
      simp only [Text.put_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨s, rfl, g1⟩

omit L in
theorem words_room (count : ℕ) : count ≤ per ρ * wordsFor ρ count := by cases ρ <;> simp only [per, wordsFor] <;> omega
omit L in
theorem size_pos : 0 < size ρ := by cases ρ <;> simp [size]
omit L in
theorem lane_of_see {x : List (UScalar ty)} (h : Reduced ρ x) {i : ℕ} {a : ℤ} (e : see ρ x i = a) : lane ρ x i = (a % size ρ).toNat := by
  have : NeZero (size ρ) := ⟨(size_pos ρ).ne'⟩
  have := congrArg ZMod.val e
  rw [see, ZMod.val_natCast, Nat.mod_eq_of_lt (h i)] at this
  rw [this, ← ZMod.val_intCast, Int.toNat_natCast]
theorem put_all_spec {t : Text} {l : Bits} (h : Wrote t l) {x : Planes Self (UScalar ty)} {g : Grid} (hx : Holds ρ x g) (bits : Usize)
    (hw : Width ρ bits.val) (hl : l.length + g.planes * (g.count * bits.val) < 2 ^ 63) :
    Text.put_all B t x bits ⦃ r => Wrote r (l ++ g.text ρ bits.val) ⦄ := by
  unfold Text.put_all Text.put_all_loop
  refine index_loop _ (fun k (s : Text) => Wrote s (l ++ (g.rows 0 k).text ρ bits.val)) _ _ _ _ (by simp) (by simpa [Grid.text, Grid.rows] using h) ?_ ?_
  · intro c it it' s hc e g1
    rw [hx.planes] at hc
    simp only [Text.put_all_loop.body, e, bind_tc_ok]
    refine spec_bind ((((onPlanes_holds B ρ).2.2 x g hx).2.1 c hc).1) fun p hp => ?_
    have hm : (c.val + 1) * (g.count * bits.val) ≤ g.planes * (g.count * bits.val) := Nat.mul_le_mul_right _ hc
    rw [Nat.succ_mul] at hm
    step with put_spec B ρ g1 p x.count bits hw (by rw [List.length_append, text_length, hx.count]; exact lt_of_le_of_lt (by simp [Grid.rows]; omega) hl)
      (by rw [hp.length, hx.count]; exact words_room ρ _) as ⟨s', k1⟩
    refine ⟨_, rfl, ?_⟩
    have : ((List.range x.count.val).flatMap fun i => toBits bits.val (lane ρ p.val i)) = (g.shown ρ bits.val c.val).flatMap (toBits bits.val) := by
      rw [Grid.shown, List.flatMap_map, hx.count]
      refine List.flatMap_congr fun i hi => ?_
      rw [low, toBits_mod le_rfl, lane_of_see ρ hp.reduced (hp.inside i (List.mem_range.1 hi))]
    rw [this] at k1
    simpa [Grid.text, Grid.rows, Grid.shown, List.range_succ] using k1
  · intro it it' s e g1
    simp only [Text.put_all_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, by simpa [Grid.text, Grid.rows, Grid.shown, hx.planes] using g1⟩

omit L in
theorem end_spec (W : Words64) {t : Text} {l : Bits} (h : Wrote t l) (out : alloc.vec.Vec U8) (hl : l.length < 2 ^ 63) (ho : out.val.length < 2 ^ 63) :
    Text.end t out ⦃ r => bytes r.val = bytes out.val ++ textBytes l ⦄ := by
  unfold Text.end
  have := usize_max W
  have := h.len
  have := h.room
  step
  step as ⟨n, hn⟩
  step as ⟨o, ho'⟩
  step as ⟨m, hm⟩
  subst ho'
  unfold Text.end_loop
  refine index_loop _ (fun k r => bytes r.val = bytes o.val ++ le k (wide t.words.val)) _ _ _ _ (by simp) (by simp [le]) ?_ ?_
  · intro i it it' s hi e hs
    have hl : s.val.length = o.val.length + i.val := by simpa using congrArg List.length hs
    simp only [Text.end_loop.body, e, bind_tc_ok]
    step as ⟨i1, h1⟩
    step as ⟨x, hx⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    step as ⟨o, ho⟩
    refine ⟨_, rfl, ?_⟩
    rw [ho, bytes_append, hs, Put.le_push i.val _ i6, List.append_assoc]; · rfl
    rw [h6, Put.low_byte, h5, Put.wide_byte, h4, h3, Nat.shiftRight_eq_div_pow, pow_mul, hx, ← h1, getElem!_pos t.words.val _ (by omega)]
    rfl
  · intro it it' s e hs
    simp only [Text.end_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, by rw [hs, textBytes, h.value, show m.val = (l.length + 7) / 8 by omega]⟩

end Refine.LargeEngine.Proof.Texts
