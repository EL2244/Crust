import Refine.SeedEngine.Proof.Terms.Base
/-! # Weighted sums and products of planes -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Finset
namespace Terms
variable {m : ℕ} {L : K}

theorem bit_slice {l : List U64} {a b i : ℕ} (hb : b ≤ l.length) (hi : i < 64 * (b - a)) : bit (l.slice a b) i = bit l (64 * a + i) := by
  rw [bit_eq, bit_eq, List.getElem!_slice _ _ _ _ (by omega), Nat.mul_add_div (by norm_num), Nat.mul_add_mod]
theorem bit_setSlice {l r : List U64} {a : ℕ} (h : a + r.length ≤ l.length) (i : ℕ) :
    bit (l.setSlice! a r) i = if 64 * a ≤ i ∧ i < 64 * (a + r.length) then bit r (i - 64 * a) else bit l i := by
  rw [bit_eq]
  split
  · rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), bit_eq, show (i - 64 * a) / 64 = i / 64 - a by omega,
      show (i - 64 * a) % 64 = i % 64 by omega]
  · by_cases c : i / 64 < a
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ c, bit_eq]
    · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega), bit_eq]
theorem plane_le {c m w : ℕ} (h : c < m) : c * w + w ≤ m * w := by
  have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt h); rwa [Nat.succ_mul] at this

/-- Bit k of h is pr(L z^k). -/
def Row (m : ℕ) (L : K) (h : U32) : Prop := ∀ k < 2 * m - 1, h.val.testBit k = pr m (L * zeta m ^ k)

theorem pr_plain (hm : Degree m) (hL : Lies m L) {h} (hr : Row m L h) (w x i) :
    ∑ c ∈ range m, bitK (h.val.testBit c) * bitK (bit x (64 * (c * w) + i)) = bitK (pr m (L * pt m m w x i)) := by
  have := hm.bounds
  rw [pt, mul_sum, pr_sum hm fun c _ => hL.mul hm ((Lies.bit hm _).mul hm ((Lies.zeta hm).pow hm c))]
  refine sum_congr rfl fun c hc => ?_
  rw [hr c (by have := mem_range.1 hc; omega), mul_left_comm L, pr_mul_bit hm, bitK_and, mul_comm]
/-- What add_product adds to lane i. -/
def cross (m w k : ℕ) (x y : List U64) (h : U32) (i : ℕ) : K :=
  ∑ a ∈ range k, bitK (bit x (64 * (a * w) + i)) * ∑ b ∈ range m, bitK (h.val.testBit (a + b)) * bitK (bit y (64 * (b * w) + i))
theorem pr_cross (hm : Degree m) (hL : Lies m L) {h} (hr : Row m L h) (w x y i) :
    cross m w m x y h i = bitK (pr m (L * (pt m m w x i * pt m m w y i))) := by
  have z := fun c => (Lies.zeta hm).pow hm c
  have e : L * (pt m m w x i * pt m m w y i) = ∑ a ∈ range m, ∑ b ∈ range m,
      bitK (bit x (64 * (a * w) + i)) * (bitK (bit y (64 * (b * w) + i)) * (L * zeta m ^ (a + b))) := by
    rw [pt, pt, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun b _ => by ring
  have l := fun a b => (Lies.bit hm (bit x (64 * (a * w) + i))).mul hm ((Lies.bit hm (bit y (64 * (b * w) + i))).mul hm (hL.mul hm (z (a + b))))
  rw [e, pr_sum hm fun a _ => .sum fun b _ => l a b]
  refine sum_congr rfl fun a ha => ?_
  rw [pr_sum hm fun b _ => l a b, mul_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [hr (a + b) (by have := mem_range.1 ha; have := mem_range.1 hb; omega), pr_mul_bit hm, pr_mul_bit hm, bitK_and, bitK_and]
  ring

theorem add_plain_spec (out x : Slice U64) (h : U32) (n : Usize) (hn : n.val ≤ 8) (hx : x.val.length = n.val * out.val.length) :
    terms.add_plain out x h n ⦃ r => r.val.length = out.val.length ∧ ∀ i < 64 * out.val.length, bitK (bit r.val i) = bitK (bit out.val i) +
      ∑ c ∈ range n.val, bitK (h.val.testBit c) * bitK (bit x.val (64 * (c * out.val.length) + i)) ⦄ := by
  unfold terms.add_plain terms.add_plain_loop
  have big : n.val * out.val.length ≤ Usize.max := hx ▸ x.property
  refine index_loop _ (fun k r => r.val.length = out.val.length ∧ ∀ i < 64 * out.val.length, bitK (bit r.val i) = bitK (bit out.val i) +
      ∑ c ∈ range k, bitK (h.val.testBit c) * bitK (bit x.val (64 * (c * out.val.length) + i))) _ _ _ out (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro c it it' s hc e ⟨l, p⟩
    have hw := plane_le (w := out.val.length) hc
    have lw : out.len.val = out.val.length := by simp
    simp only [terms.add_plain_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨b, hb⟩
    have hbit := Residue.low_bit (U := h) (u := ⟨BitVec.ofNat 32 c.val⟩) (i := u) (b := b)
      (by rw [hu, u32_mk_val _ (by omega)]) hb
    rw [u32_mk_val _ (by omega)] at hbit
    split
    · step as ⟨i2, h2⟩
      step as ⟨i3, h3⟩
      have : i3.val * out.len.val = c.val * out.val.length + out.val.length := by rw [h3, lw, Nat.add_mul, one_mul]
      step as ⟨i4, h4⟩
      rw [lw] at h2
      step as ⟨src, g4, g5⟩
      have ls : src.val.length = out.val.length := by have : src.val.length = _ := g5; omega
      refine spec_bind (xor_into_spec s src (by omega)) fun r ⟨g6, g7⟩ => ?_
      refine spec_ok _ |>.2 ⟨_, rfl, g6.trans l, fun i hi => ?_⟩
      rw [g7, bitK_xor, p i hi, sum_range_succ, hbit.1 ‹_›, g4, bit_slice (by omega) (by omega), h2]
      simp [add_assoc]
    · refine spec_ok _ |>.2 ⟨_, rfl, l, fun i hi => ?_⟩
      have : h.val.testBit c.val = false := by simpa using mt hbit.2 ‹_›
      rw [p i hi, sum_range_succ, this]; simp
  · rintro it it' s e h
    simp only [terms.add_plain_loop.body, e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, h⟩

theorem gather_spec (y : Slice U64) (h : U32) (n w a len t : Usize) (hn : n.val ≤ 8) (ha : a.val < n.val) (hy : y.val.length = n.val * w.val)
    (hl : len.val ≤ 32) (ht : t.val + len.val ≤ w.val) :
    terms.add_product_loop0_loop0_loop0 ⟨0#usize, n⟩ y h w t len a (Array.repeat 32#usize 0#u64) ⦃ r => ∀ i < 64 * len.val, bitK (bit r.val i) =
      ∑ b ∈ range n.val, bitK (h.val.testBit (a.val + b)) * bitK (bit y.val (64 * (b * w.val) + (64 * t.val + i))) ⦄ := by
  unfold terms.add_product_loop0_loop0_loop0
  have big : n.val * w.val ≤ Usize.max := hy ▸ y.property
  refine index_loop _ (fun k (r : Array U64 32#usize) => ∀ i < 64 * len.val, bitK (bit r.val i) =
      ∑ b ∈ range k, bitK (h.val.testBit (a.val + b)) * bitK (bit y.val (64 * (b * w.val) + (64 * t.val + i)))) _ _ _ _ (by simp)
      (fun i _ => by rw [Array.repeat_val, bit_zeros]; simp) ?_ ?_
  · rintro b it it' s hb e p
    have hw := plane_le (w := w.val) hb
    simp only [terms.add_product_loop0_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨k, hk⟩
    step as ⟨u, hu⟩
    step as ⟨z, hz⟩
    have hbit := Residue.low_bit (U := h) (u := ⟨BitVec.ofNat 32 k.val⟩) (i := u) (b := z)
      (by rw [hu, u32_mk_val _ (by omega)]) hz
    rw [u32_mk_val _ (by omega), hk] at hbit
    split
    · simp only [Array.to_slice_mut, lift, bind_tc_ok]
      step as ⟨i3, h3⟩
      step as ⟨i4, h4⟩
      step as ⟨i5, h5⟩
      step as ⟨i6, h6⟩
      step as ⟨i7, h7⟩
      step as ⟨src, g4, g5⟩
      have ls : src.val.length = len.val := by have : src.val.length = _ := g5; omega
      refine spec_bind (xor_into_spec s.to_slice src (by simp; omega)) fun r ⟨g6, g7⟩ => ?_
      refine spec_ok _ |>.2 ⟨_, rfl, fun i hi => ?_⟩
      rw [Array.from_slice_val _ _ (by simpa using g6), g7, bitK_xor, to_slice_val, p i hi, sum_range_succ, hbit.1 ‹_›, g4,
        bit_slice (by omega) (by omega), h4, h3, Nat.mul_add, Nat.add_assoc]
      simp
    · refine spec_ok _ |>.2 ⟨_, rfl, fun i hi => ?_⟩
      have : h.val.testBit (a.val + b.val) = false := by simpa using mt hbit.2 ‹_›
      rw [p i hi, sum_range_succ, this]; simp
  · rintro it it' s e h
    simp only [terms.add_product_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, h⟩

theorem meet_spec (sum : Array U64 32#usize) (plane into : Slice U64) (len : Usize) (hl : len.val ≤ 32) (hp : plane.val.length = len.val)
    (hi : into.val.length = len.val) : terms.add_product_loop0_loop0_loop1 ⟨0#usize, len⟩ sum plane into ⦃ r => r.val.length = len.val ∧
      ∀ i < 64 * len.val, bit r.val i = (bit into.val i ^^ (bit plane.val i && bit sum.val i)) ⦄ := by
  unfold terms.add_product_loop0_loop0_loop1
  refine spec_mono (write_loop (·.val) _ (fun j v => v.val = (into.val[j]!).val ^^^ ((plane.val[j]!).val &&& (sum.val[j]!).val)) _ into
    (by omega) ?_ ?_) ?_
  · rintro i it it' s hi' e l p
    simp only [terms.add_product_loop0_loop0_loop1.body, e, bind_tc_ok]
    have : sum.val.length = 32 := by simp
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨z, hz⟩
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨s', hs⟩
    refine ⟨_, v, rfl, by simp [hs], ?_⟩
    rw [← p, getElem!_pos s.val _ (by omega), getElem!_pos plane.val _ (by omega), getElem!_pos sum.val _ (by omega), ← ha, ← hb, ← hu, hv,
      UScalar.val_xor, hz, UScalar.val_and]
  · rintro it it' s e
    simp [terms.add_product_loop0_loop0_loop1.body, e]
  · rintro r ⟨l, p, -⟩
    refine ⟨l.trans hi, fun i h => ?_⟩
    rw [bit_eq, bit_eq, bit_eq, bit_eq, p _ (by omega), Nat.testBit_xor, Nat.testBit_and]

theorem run_spec (out x y : Slice U64) (h : U32) (n w t len : Usize) (hn : n.val ≤ 8) (ho : out.val.length = w.val)
    (hx : x.val.length = n.val * w.val) (hy : y.val.length = n.val * w.val) (hl : len.val ≤ 32) (ht : t.val + len.val ≤ w.val) :
    terms.add_product_loop0_loop0 ⟨0#usize, n⟩ out x y h n w t len ⦃ r => r.val.length = w.val ∧ ∀ i, bitK (bit r.val i) = bitK (bit out.val i) +
      if 64 * t.val ≤ i ∧ i < 64 * (t.val + len.val) then cross n.val w.val n.val x.val y.val h i else 0 ⦄ := by
  unfold terms.add_product_loop0_loop0
  have big : n.val * w.val ≤ Usize.max := hy ▸ y.property
  refine index_loop _ (fun k (r : Slice U64) => r.val.length = w.val ∧ ∀ i, bitK (bit r.val i) = bitK (bit out.val i) +
      if 64 * t.val ≤ i ∧ i < 64 * (t.val + len.val) then cross n.val w.val k x.val y.val h i else 0) _ _ _ out (by simp)
      ⟨ho, by simp [cross]⟩ ?_ ?_
  · rintro a it it' s ha e ⟨l, p⟩
    have hw := plane_le (w := w.val) ha
    simp only [terms.add_product_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (gather_spec y h n w a len t hn ha hy hl ht) fun sum hsum => ?_
    step as ⟨i0, h0⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨plane, g1, g2⟩
    step as ⟨i5, h5⟩
    step as ⟨into, back, g3, g4, g5⟩
    have lp : plane.val.length = len.val := by have : plane.val.length = _ := g2; omega
    have li : into.val.length = len.val := by have : into.val.length = _ := g4; omega
    refine spec_bind (meet_spec sum plane into len hl lp li) fun r ⟨g6, g7⟩ => ?_
    have hs : (back r).val = s.val.setSlice! t.val r.val := by rw [g5]; simp
    refine spec_ok _ |>.2 ⟨_, rfl, by rw [hs, List.length_setSlice!, l], fun i => ?_⟩
    rw [hs, bit_setSlice (by omega), g6]
    have := p i
    split
    · rename_i c
      rw [if_pos c] at this
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le c.1
      rw [Nat.add_sub_cancel_left, g7 j (by omega), bitK_xor, bitK_and, hsum j (by omega), g3, g1, bit_slice (by omega) (by omega),
        bit_slice (by omega) (by omega), this, h1, h0, cross, cross, sum_range_succ, Nat.mul_add, Nat.add_assoc, add_assoc]
    · rename_i c
      rwa [if_neg c] at this
  · rintro it it' s e h
    simp only [terms.add_product_loop0_loop0.body, e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, h⟩

theorem add_product_spec (out x y : Slice U64) (h : U32) (n : Usize) (hn : n.val ≤ 8) (hx : x.val.length = n.val * out.val.length)
    (hy : y.val.length = n.val * out.val.length) : terms.add_product out x y h n ⦃ r => r.val.length = out.val.length ∧
      ∀ i < 64 * out.val.length, bitK (bit r.val i) = bitK (bit out.val i) + cross n.val out.val.length n.val x.val y.val h i ⦄ := by
  unfold terms.add_product terms.add_product_loop0
  have lw : out.len.val = out.val.length := by simp
  refine loop.spec_decr_nat (fun s => out.val.length - s.2.val) (fun s => s.2.val ≤ out.val.length ∧ s.1.val.length = out.val.length ∧
    ∀ i, bitK (bit s.1.val i) = bitK (bit out.val i) + if i < 64 * s.2.val then cross n.val out.val.length n.val x.val y.val h i else 0)
    _ _ _ ?_ ⟨by simp, rfl, by simp⟩
  rintro ⟨s, t⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  simp only [terms.add_product_loop0.body]
  split
  · have ht : t.val < out.val.length := by scalar_tac
    step as ⟨i, hi⟩
    have hlen : (if i < terms.RUN then out.len - t else ok terms.RUN) ⦃ len => 0 < len.val ∧ len.val ≤ 32 ∧ t.val + len.val ≤ out.val.length ⦄ := by
      have : terms.RUN.val = 32 := by simp [terms.RUN]
      split
      · step as ⟨j, hj⟩
        scalar_tac
      · simp only [spec_ok]; scalar_tac
    refine spec_bind hlen fun len ⟨l0, l1, l2⟩ => ?_
    refine spec_bind (run_spec s x y h n out.len t len hn (by omega) (by rwa [lw]) (by rwa [lw]) l1 (by omega)) fun r ⟨g1, g2⟩ => ?_
    have := out.property
    step as ⟨t', ht'⟩
    refine ⟨by omega, by omega, fun i => ?_, by omega⟩
    rw [g2, h3, lw, ht', add_assoc]
    congr 1
    split_ifs <;> first | omega | simp
  · refine spec_ok _ |>.2 ⟨h2, fun i hi => ?_⟩
    have : ¬ t.val < out.val.length := by scalar_tac
    rw [h3, if_pos (by omega)]

end Terms
end Refine.SeedEngine.Batch.Proof
