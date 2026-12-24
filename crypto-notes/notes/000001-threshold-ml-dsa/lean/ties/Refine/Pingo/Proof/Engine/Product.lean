import Refine.Pingo.Proof.Engine.Wires
/-! # Products of wires, and strings of bits -/
noncomputable section
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
open Refine.Glaze.Rotation (Falling nextDown next_down)
variable (τ : Tower) {W n : ℕ}

/-- Bit j of the first m words, as a polynomial in z. -/
def upTo (p : List U64) (m j : ℕ) : τ.E := ∑ s ∈ range m, bitE τ (wd p s) j * τ.z ^ s
theorem upTo_set (p : List U64) (m j i : ℕ) (v : U64) (t : ℕ) (h : i < p.length) (hv : v.val = wd p i ^^^ t) :
    upTo τ (p.set i v) m j = upTo τ p m j + if i < m then bitE τ t j * τ.z ^ i else 0 := by
  induction m with
  | zero => simp [upTo]
  | succ m ih =>
    unfold upTo at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, wd_set _ _ _ _ h, hv]
    by_cases c : m = i
    · subst c; simp only [if_true, lt_irrefl, if_false, Nat.lt_succ_self, bitE_xor]; ring
    · rw [if_neg c]; split_ifs <;> first | omega | ring
theorem inner_loop (x y : small.Wire) (w i a : Usize) (hx : x.val.length = 8 * W) (hy : y.val.length = 8 * W) (hw : w.val = W) (hi : i.val < W)
    (ha : a.val < 8) (p : Std.Array U64 15#usize) :
    small.Wire.add_product_loop0_loop0_loop0 ⟨0#usize, 8#usize⟩ x y w i p a ⦃ x' y' q => x' = x ∧ y' = y ∧ ∀ j, upTo τ q.val 15 j = upTo τ p.val 15 j +
      bitE τ (wd x.val (a.val * W + i.val)) j * τ.z ^ a.val * ∑ b ∈ range 8, bitE τ (wd y.val (b * W + i.val)) j * τ.z ^ b ⦄ := by
  have big : 8 * W ≤ Usize.max := by rw [← hx]; exact x.property
  unfold small.Wire.add_product_loop0_loop0_loop0
  refine index_loop _ (fun k (t : small.Wire × small.Wire × Std.Array U64 15#usize) => x = t.1 ∧ y = t.2.1 ∧ ∀ j, upTo τ t.2.2.val 15 j = upTo τ p.val 15 j +
    bitE τ (wd x.val (a.val * W + i.val)) j * τ.z ^ a.val * ∑ b ∈ range k, bitE τ (wd y.val (b * W + i.val)) j * τ.z ^ b) _ _ _ _ (by simp)
    ⟨rfl, rfl, by simp⟩ ?_ ?_
  · rintro b it it' ⟨_, _, q⟩ hb e ⟨rfl, rfl, h⟩
    have hb : b.val < 8 := by simpa using hb
    have := place_lt ha hi
    have := place_lt hb hi
    have lq : q.val.length = 15 := q.property
    simp only [small.Wire.add_product_loop0_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨u, hu⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨v, hv⟩
    step as ⟨i5, e5⟩
    step as ⟨o, ho⟩
    step as ⟨r, hr⟩
    refine ⟨_, rfl, rfl, rfl, fun j => ?_⟩
    dsimp only at h ⊢
    rw [hr, Array.set_val_eq, upTo_set τ _ _ _ _ _ (u.val &&& v.val) (by omega) (by rw [UScalar.val_xor, UScalar.val_and, ho, wd_get]), h,
      if_pos (by omega), Finset.sum_range_succ, bitE_and, hu, hv, wd_get, wd_get, e5, e4, e3, e2, e1, hw]
    ring
  · rintro it it' ⟨_, _, q⟩ e ⟨rfl, rfl, h⟩
    simp only [small.Wire.add_product_loop0_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, h⟩
theorem lower_loop (p : Std.Array U64 15#usize) :
    small.Wire.add_product_loop0_loop1 ⟨⟨8#usize, 15#usize⟩⟩ p ⦃ q => ∀ j, upTo τ q.val 8 j = upTo τ p.val 15 j ⦄ := by
  unfold small.Wire.add_product_loop0_loop1
  refine loop.spec_decr_nat (fun x => x.1.iter.end.val) (fun x => x.1.iter.start.val = 8 ∧ 8 ≤ x.1.iter.end.val ∧ x.1.iter.end.val ≤ 15 ∧
    ∀ j, upTo τ x.2.val x.1.iter.end.val j = upTo τ p.val 15 j) _ _ _ ?_ ⟨rfl, by simp, by simp, fun _ => by simp⟩
  rintro ⟨it, q⟩ ⟨h1, h2, h3, h⟩
  dsimp only at h1 h2 h3 h
  obtain ⟨⟨o, it'⟩, e, c', c⟩ := spec_imp_exists (next_down it)
  have lq : q.val.length = 15 := q.property
  simp only [small.Wire.add_product_loop0_loop1.body, e, bind_tc_ok, uncurry_apply_pair, lift]
  split at c
  · obtain ⟨rfl, c⟩ := c
    generalize hk : it'.iter.end = k at *
    dsimp only
    step as ⟨t1, a1⟩
    step as ⟨i1, b1⟩
    step as ⟨u1, c1⟩
    step as ⟨q1, d1⟩
    step as ⟨t2, a2⟩
    step as ⟨i2, b2⟩
    step as ⟨u2, c2⟩
    step as ⟨q2, d2⟩
    step as ⟨t3, a3⟩
    step as ⟨i3, b3⟩
    step as ⟨u3, c3⟩
    step as ⟨q3, d3⟩
    step as ⟨t4, a4⟩
    step as ⟨i4, b4⟩
    step as ⟨u4, c4⟩
    step as ⟨q4, d4⟩
    have l1 : q1.val.length = 15 := q1.property
    have l2 : q2.val.length = 15 := q2.property
    have l3 : q3.val.length = 15 := q3.property
    have one {r r' : Std.Array U64 15#usize} {i : Usize} {u t : U64} (d : r' = r.set i (u ^^^ t)) (hi : i.val < k.val) (hu : u.val = wd r.val i.val)
        (ht : t.val = wd r.val k.val) : wd r'.val k.val = wd r.val k.val ∧
        ∀ j, upTo τ r'.val k.val j = upTo τ r.val k.val j + bitE τ (wd r.val k.val) j * τ.z ^ i.val := by
      have l : r.val.length = 15 := r.property
      rw [d, Array.set_val_eq]
      exact ⟨by rw [wd_set _ _ _ _ (by omega), if_neg (by omega)],
        fun j => by rw [upTo_set τ _ _ _ _ _ t.val (by omega) (by rw [UScalar.val_xor, hu]), if_pos hi, ht]⟩
    obtain ⟨k1, s1⟩ := one d1 (by omega) (by rw [c1, wd_get]) (by rw [a1, wd_get])
    obtain ⟨k2, s2⟩ := one d2 (by omega) (by rw [c2, wd_get]) (by rw [a2, wd_get])
    obtain ⟨k3, s3⟩ := one d3 (by omega) (by rw [c3, wd_get]) (by rw [a3, wd_get])
    obtain ⟨-, s4⟩ := one d4 (by omega) (by rw [c4, wd_get]) (by rw [a4, wd_get])
    rw [hk]
    refine ⟨by rw [c', h1], by omega, by omega, fun j => ?_, by omega⟩
    obtain ⟨m, hm⟩ : ∃ m, k.val = m + 8 := ⟨k.val - 8, by omega⟩
    rw [s4, s3, s2, s1, k3, k2, k1, ← h j, ← c, upTo, upTo, Finset.sum_range_succ _ k.val, b1, b2, b3, b4, hm, show m + 8 - 8 = m by omega,
      show m + 8 - 7 = m + 1 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 4 = m + 4 by omega]
    linear_combination (-bitE τ (wd q.val (m + 8)) j * τ.z ^ m) * τ.small
  · subst c
    exact (spec_ok _).2 fun j => by rw [← h j, show it.iter.end.val = 8 by omega]

theorem outer_loop (x y : small.Wire) (w i : Usize) (hx : x.val.length = 8 * W) (hy : y.val.length = 8 * W) (hw : w.val = W) (hi : i.val < W) :
    small.Wire.add_product_loop0_loop0 ⟨0#usize, 8#usize⟩ x y w i (Array.repeat 15#usize 0#u64) ⦃ x' y' q => x' = x ∧ y' = y ∧ ∀ j, upTo τ q.val 15 j =
      (∑ a ∈ range 8, bitE τ (wd x.val (a * W + i.val)) j * τ.z ^ a) * ∑ b ∈ range 8, bitE τ (wd y.val (b * W + i.val)) j * τ.z ^ b ⦄ := by
  unfold small.Wire.add_product_loop0_loop0
  refine index_loop _ (fun k (t : small.Wire × small.Wire × Std.Array U64 15#usize) => x = t.1 ∧ y = t.2.1 ∧ ∀ j, upTo τ t.2.2.val 15 j =
    (∑ a ∈ range k, bitE τ (wd x.val (a * W + i.val)) j * τ.z ^ a) * ∑ b ∈ range 8, bitE τ (wd y.val (b * W + i.val)) j * τ.z ^ b) _ _ _ _ (by simp)
    ⟨rfl, rfl, fun j => by simp only [upTo, Array.repeat_val, wd_replicate, bitE_zero]; simp⟩ ?_ ?_
  · rintro a it it' ⟨_, _, q⟩ ha e ⟨rfl, rfl, h⟩
    simp only [small.Wire.add_product_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step with inner_loop τ x y w i a hx hy hw hi (by simpa using ha) q as ⟨x', y', r, e1, e2, e3⟩
    exact ⟨_, rfl, e1.symm, e2.symm, fun j => by dsimp only at h ⊢; rw [e3, h, Finset.sum_range_succ _ a.val, add_mul]⟩
  · rintro it it' ⟨_, _, q⟩ e ⟨rfl, rfl, h⟩
    simp only [small.Wire.add_product_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, h⟩
theorem add_column (a : small.Wire) (w i : Usize) (ha : a.val.length = 8 * W) (hw : w.val = W) (hi : i.val < W) (p : Std.Array U64 15#usize) :
    small.Wire.add_product_loop0_loop2 ⟨0#usize, 8#usize⟩ a w i p ⦃ r => r.val.length = 8 * W ∧ ∀ c < 8, ∀ m < W,
      wd r.val (c * W + m) = if m = i.val then wd a.val (c * W + m) ^^^ wd p.val c else wd a.val (c * W + m) ⦄ := by
  have big : 8 * W ≤ Usize.max := by rw [← ha]; exact a.property
  have lp : p.val.length = 15 := p.property
  unfold small.Wire.add_product_loop0_loop2
  refine index_loop _ (fun k (r : small.Wire) => r.val.length = 8 * W ∧ ∀ c < 8, ∀ m < W,
    wd r.val (c * W + m) = if m = i.val ∧ c < k then wd a.val (c * W + m) ^^^ wd p.val c else wd a.val (c * W + m)) _ _ _ _ (by simp) ⟨ha, by simp⟩ ?_ ?_
  · rintro d it it' v hd e ⟨h1, h2⟩
    have hd : d.val < 8 := by simpa using hd
    have := place_lt hd hi
    simp only [small.Wire.add_product_loop0_loop2.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨u, hu⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨o, back, ho, hback⟩
    have z : i2.val = d.val * W + i.val := by rw [e2, e1, hw]
    refine ⟨_, rfl, by simp [hback, h1], fun c hc m hm => ?_⟩
    simp only [hback, alloc.vec.Vec.set_val_eq]
    rw [wd_set _ _ _ _ (by omega), UScalar.val_xor, ho, hu, wd_get, wd_get, z, h2 _ hd _ hi, h2 _ hc _ hm, if_neg (by omega : ¬ (i.val = i.val ∧ d.val < d.val))]
    simp only [place_eq hm hi]
    by_cases q : c = d.val ∧ m = i.val
    · rw [if_pos q, if_pos ⟨q.2, by omega⟩, q.1, q.2]
    · rw [if_neg q]; split_ifs <;> first | rfl | omega
  · rintro it it' v e ⟨h1, h2⟩
    simp only [small.Wire.add_product_loop0_loop2.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun c hc m hm => by rw [h2 c hc m hm]; simp [hc]⟩
variable (hn : n ≤ 64 * W) {a b c : small.Wire} {x y u : ℕ → τ.E}
include hn
theorem add_product_spec (ha : IsWire τ W n a u) (hb : IsWire τ W n b x) (hc : IsWire τ W n c y) :
    small.Wire.add_product a b c ⦃ r => IsWire τ W n r (u + x * y) ⦄ := by
  unfold small.Wire.add_product
  step with words_spec a ha.1 as ⟨w, hw⟩
  unfold small.Wire.add_product_loop0
  refine index_loop _ (fun i (t : small.Wire × small.Wire × small.Wire) => b = t.2.1 ∧ c = t.2.2 ∧ t.1.val.length = 8 * W ∧ ∀ k < 64 * W,
    wireAt τ t.1.val W k = wireAt τ a.val W k + if k / 64 < i then wireAt τ b.val W k * wireAt τ c.val W k else 0) _ _ _ _ (by simp)
    ⟨rfl, rfl, ha.1, by simp⟩ ?_ ?_
  · rintro i it it' ⟨v, _, _⟩ hi e ⟨rfl, rfl, h1, h2⟩
    have hi : i.val < W := by omega
    dsimp only at h1 h2
    simp only [small.Wire.add_product_loop0.body, e, bind_tc_ok, uncurry_apply_pair, core.iter.traits.iterator.Iterator.rev.trait_default,
      core.iter.traits.iterator.Iterator.rev.default]
    step with outer_loop τ b c w i hb.1 hc.1 hw hi as ⟨b', c', p, e1, e2, e3⟩
    step with lower_loop τ p as ⟨q, e4⟩
    step with add_column v w i h1 hw hi q as ⟨r, e5, e6⟩
    refine ⟨_, rfl, e1.symm, e2.symm, e5, fun k hk => ?_⟩
    have hk' : k / 64 < W := by omega
    dsimp only
    by_cases d : k / 64 = i.val
    · have : wireAt τ r.val W k = wireAt τ v.val W k + upTo τ q.val 8 (k % 64) := by
        rw [wireAt_eq, wireAt_eq, upTo, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s hs => by rw [e6 _ (Finset.mem_range.1 hs) _ hk', if_pos d, bitE_xor, add_mul]
      rw [this, h2 k hk, if_neg (by omega), if_pos (by omega), add_zero, e4, e3, wireAt_eq τ b.val, wireAt_eq τ c.val, d]
    · have : wireAt τ r.val W k = wireAt τ v.val W k :=
        Finset.sum_congr rfl fun s hs => by have := e6 _ (Finset.mem_range.1 hs) _ hk'; rw [if_neg d] at this; unfold wd at this; rw [this]
      rw [this, h2 k hk]; congr 1; split_ifs <;> first | rfl | omega
  · rintro it it' ⟨v, _, _⟩ e ⟨rfl, rfl, h1, h2⟩
    simp only [small.Wire.add_product_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, h1, fun k hk => ?_⟩
    rw [h2 k (by omega), if_pos (by omega), ha.2 k hk, hb.2 k hk, hc.2 k hk]; rfl
theorem bit_times_spec (ha : IsWire τ W n a x) (l : U8) :
    small.Wire.bit_times a l ⦃ r => IsBits W n r.val fun k => τ.bit (τ.byte l.val * x k) ⦄ := by
  have la := ha.1
  have big : 8 * W ≤ Usize.max := by rw [← la]; exact a.property
  unfold small.Wire.bit_times
  step with words_spec a ha.1 as ⟨w, hw⟩
  step as ⟨o, ho⟩
  let B (v j : ℕ) : Bit := (v.testBit j).toNat
  have Bx (v t j : ℕ) : B (v ^^^ t) j = B v j + B t j := by
    simp only [B, Nat.testBit_xor]; cases v.testBit j <;> cases t.testBit j <;> rfl
  unfold small.Wire.bit_times_loop0
  refine index_loop _ (fun k (t : small.Wire × alloc.vec.Vec U64 × U8) => a = t.1 ∧ t.2.1.val.length = W ∧ τ.byte t.2.2.val = τ.z ^ k * τ.byte l.val ∧
    ∀ m < W, ∀ j, B (wd t.2.1.val m) j = τ.bit (τ.byte l.val * ∑ c ∈ range k, bitE τ (wd a.val (c * W + m)) j * τ.z ^ c)) _ _ _ _ (by simp)
    ⟨rfl, by simp [ho, hw], by simp, fun m _ j => by simp [ho, wd_replicate, B]⟩ ?_ ?_
  · rintro c it it' ⟨_, v, col⟩ hc e ⟨rfl, h1, h2, h3⟩
    have hc : c.val < 8 := by simpa using hc
    dsimp only at h1 h2 h3
    have last (m j : ℕ) : τ.bit (τ.byte l.val * (bitE τ (wd a.val (c.val * W + m)) j * τ.z ^ c.val)) =
        if col.val.testBit 0 then B (wd a.val (c.val * W + m)) j else 0 := by
      have q : τ.bit (τ.byte col.val) = (col.val.testBit 0).toNat := by
        rw [bit_byte, ZMod.natCast_eq_natCast_iff', Nat.testBit_zero]
        rcases Nat.mod_two_eq_zero_or_one col.val with h | h <;> simp [h]
      rw [show τ.byte l.val * (bitE τ (wd a.val (c.val * W + m)) j * τ.z ^ c.val) = bitE τ (wd a.val (c.val * W + m)) j * τ.byte col.val by rw [h2]; ring]
      simp only [bitE, B]
      cases (wd a.val (c.val * W + m)).testBit j <;> cases hq : col.val.testBit 0 <;> simp [q, hq]
    simp only [small.Wire.bit_times_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    split_ifs with d <;> rw [and_one] at d
    · have inner : small.Wire.bit_times_loop0_loop0 ⟨0#usize, w⟩ a w v c ⦃ a' r => a' = a ∧ r.val.length = W ∧
          ∀ m < W, wd r.val m = wd v.val m ^^^ wd a.val (c.val * W + m) ⦄ := by
        unfold small.Wire.bit_times_loop0_loop0
        refine index_loop _ (fun k (t : small.Wire × alloc.vec.Vec U64) => a = t.1 ∧ t.2.val.length = W ∧
          ∀ m, wd t.2.val m = if m < k then wd v.val m ^^^ wd a.val (c.val * W + m) else wd v.val m) _ _ _ _ (by simp) ⟨rfl, h1, by simp⟩ ?_ ?_
        · rintro i it it' ⟨_, r⟩ hi e ⟨rfl, g1, g2⟩
          have hi : i.val < W := by omega
          have := place_lt hc hi
          dsimp only at g1 g2
          simp only [small.Wire.bit_times_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
          step as ⟨i1, e1⟩
          step as ⟨i2, e2⟩
          step as ⟨p, hp⟩
          step as ⟨q, back, hq, hback⟩
          refine ⟨_, rfl, rfl, by simp [hback, g1], fun m => ?_⟩
          simp only [hback, alloc.vec.Vec.set_val_eq]
          rw [wd_set _ _ _ _ (by omega), UScalar.val_xor, hq, hp, wd_get, wd_get, g2, g2, if_neg (lt_irrefl _), e2, e1, hw]
          split_ifs <;> first | omega | simp_all
        · rintro it it' ⟨_, r⟩ e ⟨rfl, g1, g2⟩
          simp only [small.Wire.bit_times_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
          exact (spec_ok _).2 ⟨_, rfl, rfl, g1, fun m hm => by rw [g2, if_pos (by omega)]⟩
      step with inner as ⟨a', r, g0, g1, g2⟩
      step with double_spec τ as ⟨col', g3⟩
      refine ⟨_, rfl, g0.symm, g1, by rw [g3, h2]; ring, fun m hm j => ?_⟩
      rw [g2 m hm, Bx, h3 m hm, Finset.sum_range_succ, mul_add, map_add, last, if_pos d]
    · step with double_spec τ as ⟨col', g3⟩
      refine ⟨_, rfl, rfl, h1, by rw [g3, h2]; ring, fun m hm j => ?_⟩
      rw [h3 m hm, Finset.sum_range_succ, mul_add, map_add, last, if_neg d, add_zero]
  · rintro it it' ⟨_, v, col⟩ e ⟨rfl, h1, -, h3⟩
    simp only [small.Wire.bit_times_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, h1, fun k hk => ?_⟩
    beta_reduce
    rw [← ha.2 k hk]; exact h3 (k / 64) (by omega) (k % 64)

end Refine.Pingo.Eng
