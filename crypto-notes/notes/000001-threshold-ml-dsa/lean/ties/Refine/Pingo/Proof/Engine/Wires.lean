import Refine.Pingo.Proof.Engine.Bytes
/-! # Wires -/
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

/-- Word i of a list, as a number. -/
def wd (l : List U64) (i : ℕ) : ℕ := (l[i]!).val
theorem wd_set (l : List U64) (i : ℕ) (v : U64) (j : ℕ) (h : i < l.length) : wd (l.set i v) j = if j = i then v.val else wd l j := by
  unfold wd
  split_ifs with c
  · rw [c, getElem!_pos _ _ (by simpa using h), List.getElem_set_self]
  · by_cases d : j < l.length
    · rw [getElem!_pos (l.set i v) j (by simpa using d), getElem!_pos l j d, List.getElem_set_ne (Ne.symm c)]
    · rw [getElem!_neg (l.set i v) j (by simpa using d), getElem!_neg l j d]
theorem wd_get (l : List U64) (i : ℕ) (h : i < l.length) : (l[i]).val = wd l i := by rw [wd, getElem!_pos l i h]
theorem wd_replicate (m i : ℕ) : wd (.replicate m 0#u64) i = 0 := by
  unfold wd
  by_cases d : i < m
  · rw [getElem!_pos _ _ (by simpa using d)]; simp
  · rw [getElem!_neg _ _ (by simpa using d)]; rfl
theorem wireAt_eq (w : List U64) (W k : ℕ) : wireAt τ w W k = ∑ c ∈ range 8, bitE τ (wd w (c * W + k / 64)) (k % 64) * τ.z ^ c := rfl
theorem place_lt {c i : ℕ} (hc : c < 8) (hi : i < W) : c * W + i < 8 * W := by nlinarith
theorem place_eq {c d i j : ℕ} (hi : i < W) (hj : j < W) : c * W + i = d * W + j ↔ c = d ∧ i = j := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  have a := congrArg (· / W) h
  simp only [Nat.mul_comm _ W, Nat.mul_add_div (by omega : W > 0), Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj, Nat.add_zero] at a
  subst a; exact ⟨rfl, by omega⟩

theorem zero_spec (w : Usize) (h : 8 * w.val ≤ Usize.max) : small.Wire.zero w ⦃ r => IsWire τ w.val n r 0 ⦄ := by
  unfold small.Wire.zero
  step as ⟨i, hi⟩
  step as ⟨v, hv⟩
  refine ⟨by rw [hv]; simp [hi], fun k _ => ?_⟩
  rw [wireAt_eq, hv]; simp [wd_replicate, bitE_zero]
theorem words_spec (a : small.Wire) (h : a.val.length = 8 * W) : small.Wire.words a ⦃ r => r.val = W ⦄ := by
  unfold small.Wire.words
  step as ⟨i, hi⟩
  simp [hi, h]
theorem one_spec (w : Usize) (h : 8 * w.val ≤ Usize.max) (hn : n ≤ 64 * w.val) : small.Wire.one w ⦃ r => IsWire τ w.val n r 1 ⦄ := by
  unfold small.Wire.one small.Wire.zero
  step as ⟨i, hi⟩
  step as ⟨v, hv⟩
  have lv : v.val.length = 8 * w.val := by rw [hv]; simp [hi]
  step as ⟨s, back, h1, h2, h3⟩
  step as ⟨t, ht, ht'⟩
  have e : (back t).val = .replicate w.val core.num.U64.MAX ++ .replicate (7 * w.val) 0#u64 := by
    rw [h3, ht', h2, hv, hi, List.setSlice!]
    simp [show min w.val (8 * w.val) = w.val by omega, show 8 * w.val - w.val = 7 * w.val by omega]
  refine ⟨by rw [e]; simp; omega, fun k hk => ?_⟩
  have f (j : ℕ) : wd (back t).val j = if j < w.val then 2 ^ 64 - 1 else 0 := by
    rw [e, wd]
    split_ifs with c
    · rw [getElem!_pos _ j (by simp; omega), List.getElem_append_left (by simpa using c)]; simp; rfl
    · by_cases d : j < 8 * w.val
      · rw [getElem!_pos _ j (by simp; omega), List.getElem_append_right (by simpa using c)]; simp
      · rw [getElem!_neg _ j (by simp; omega)]; rfl
  rw [wireAt_eq, Finset.sum_range_succ', Finset.sum_eq_zero fun c _ => by rw [f, if_neg (by rw [Nat.succ_mul]; omega), bitE_zero, zero_mul], f, if_pos (by omega),
    bitE, Nat.testBit_two_pow_sub_one, decide_eq_true (by omega : k % 64 < 64)]
  simp
theorem copy_spec (x : small.Wire) : small.Wire.copy x ⦃ r => r = x ⦄ := by
  unfold small.Wire.copy
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU64.clone) (s := alloc.vec.Vec.slice x) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]
variable (hn : n ≤ 64 * W) {a b c : small.Wire} {x y u : ℕ → τ.E}
include hn
theorem add_spec (ha : IsWire τ W n a x) (hb : IsWire τ W n b y) : small.Wire.add a b ⦃ r => IsWire τ W n r (x + y) ⦄ := by
  unfold small.Wire.add
  have key : small.Wire.add_loop ⟨0#usize, alloc.vec.Vec.len a⟩ a b ⦃ r => r.val.length = 8 * W ∧ ∀ j < 8 * W, wd r.val j = wd a.val j ^^^ wd b.val j ⦄ := by
    unfold small.Wire.add_loop
    refine index_loop _ (fun k (s : alloc.vec.Vec U64 × small.Wire) => s.2 = b ∧ s.1.val.length = 8 * W ∧
      ∀ j, wd s.1.val j = if j < k then wd a.val j ^^^ wd b.val j else wd a.val j) _ _ _ _ (by simp) ⟨rfl, ha.1, by simp⟩ ?_ ?_
    · rintro i it it' ⟨v, b'⟩ hi e ⟨h0, h1, h2⟩
      obtain rfl : b = b' := h0.symm
      have hi : i.val < 8 * W := by simpa [ha.1] using hi
      have := hb.1
      dsimp only at h1 h2
      simp only [small.Wire.add_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
      step as ⟨p, hp⟩
      step as ⟨q, back, hq, hback⟩
      refine ⟨_, rfl, rfl, by simp [hback, h1], fun j => ?_⟩
      simp only [hback, alloc.vec.Vec.set_val_eq]
      rw [wd_set _ _ _ _ (by omega), UScalar.val_xor, hq, hp, wd_get, wd_get, h2, h2, if_neg (lt_irrefl _)]
      split_ifs <;> first | omega | simp_all
    · rintro it it' ⟨v, b'⟩ e ⟨h0, h1, h2⟩
      obtain rfl : b = b' := h0.symm
      dsimp only at h1 h2
      simp only [small.Wire.add_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, h1, fun j hj => by rw [h2, if_pos (by simpa [ha.1] using hj)]⟩
  step with key as ⟨r, h1, h2⟩
  refine ⟨h1, fun k hk => ?_⟩
  rw [Pi.add_apply, ← ha.2 k hk, ← hb.2 k hk, wireAt_eq, wireAt_eq, wireAt_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c hc => by rw [h2 _ (place_lt (Finset.mem_range.1 hc) (by omega)), bitE_xor, add_mul]
theorem plus_spec (ha : IsWire τ W n a x) (hb : IsWire τ W n b y) : small.Wire.plus a b ⦃ r => IsWire τ W n r (x + y) ⦄ := by
  unfold small.Wire.plus
  step with copy_spec as ⟨o, ho⟩
  rw [ho]; exact add_spec τ hn ha hb
theorem add_bits_spec (ha : IsWire τ W n a x) (s : Slice U64) {e} (hs : IsBits W n s.val e) :
    small.Wire.add_bits a s ⦃ r => IsWire τ W n r fun k => x k + up τ.E (e k) ⦄ := by
  unfold small.Wire.add_bits small.Wire.add_bits_loop
  have ls := hs.1
  refine index_loop _ (fun k (v : small.Wire) => v.val.length = 8 * W ∧
    ∀ j, wd v.val j = if j < k then wd a.val j ^^^ wd s.val j else wd a.val j) _ _ _ _ (by simp) ⟨ha.1, by simp⟩ ?_ ?_
  · rintro i it it' v hi q ⟨h1, h2⟩
    have hi : i.val < W := by simpa [ls] using hi
    simp only [small.Wire.add_bits_loop.body, q, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨p, hp⟩
    step as ⟨q, back, hq, hback⟩
    refine ⟨_, rfl, by simp [hback, h1], fun j => ?_⟩
    simp only [hback, alloc.vec.Vec.set_val_eq]
    rw [wd_set _ _ _ _ (by omega), UScalar.val_xor, hq, hp, wd_get, wd_get, h2, h2, if_neg (lt_irrefl _)]
    split_ifs <;> first | omega | simp_all
  · rintro it it' v q ⟨h1, h2⟩
    simp only [small.Wire.add_bits_loop.body, q, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, h1, fun k hk => ?_⟩
    beta_reduce
    rw [← ha.2 k hk, ← hs.2 k hk, bitE_up, wireAt_eq, wireAt_eq, Finset.sum_range_succ' _ 7, Finset.sum_range_succ' _ 7, h2 (0 * W + _),
      if_pos (by simp [ls]; omega), bitE_xor, Finset.sum_congr rfl fun c _ => by rw [h2, if_neg (by simp only [Slice.len_val, Slice.length, ls, Nat.succ_mul]; omega)]]
    simp only [wd, Nat.zero_mul, Nat.zero_add]; ring
theorem add_unless_spec (ha : IsWire τ W n a x) (hb : IsWire τ W n b y) (s : Slice U64) {e} (hs : IsBits W n s.val e) :
    small.Wire.add_unless a b s ⦃ r => IsWire τ W n r fun k => x k + y k + up τ.E (e k) * y k ⦄ := by
  unfold small.Wire.add_unless
  step with words_spec a ha.1 as ⟨w, hw⟩
  have ls := hs.1
  have lb := hb.1
  have big : 8 * W ≤ Usize.max := by rw [← lb]; exact b.property
  let g (j : ℕ) : ℕ := wd a.val j ^^^ (wd b.val j &&& (2 ^ 64 - 1 - wd s.val (j % W)))
  unfold small.Wire.add_unless_loop0
  refine index_loop _ (fun k (t : small.Wire × small.Wire) => t.2 = b ∧ t.1.val.length = 8 * W ∧
    ∀ j, wd t.1.val j = if j < k * W then g j else wd a.val j) _ _ _ _ (by simp) ⟨rfl, ha.1, by simp⟩ ?_ ?_
  · rintro c it it' ⟨v, b'⟩ hc q ⟨h0, h1, h2⟩
    obtain rfl : b = b' := h0.symm
    have hc : c.val < 8 := by simpa using hc
    simp only [small.Wire.add_unless_loop0.body, q, bind_tc_ok, uncurry_apply_pair]
    have inner : small.Wire.add_unless_loop0_loop0 ⟨0#usize, w⟩ v b s w c ⦃ t t' => t' = b ∧ t.val.length = 8 * W ∧
        ∀ j, wd t.val j = if j < (c.val + 1) * W then g j else wd a.val j ⦄ := by
      unfold small.Wire.add_unless_loop0_loop0
      refine index_loop _ (fun k (t : small.Wire × small.Wire) => t.2 = b ∧ t.1.val.length = 8 * W ∧
        ∀ j, wd t.1.val j = if j < c.val * W + k then g j else wd a.val j) _ _ _ _ (by simp) ⟨rfl, h1, h2⟩ ?_ ?_
      · rintro i it it' ⟨v, b'⟩ hi q ⟨h0, h1, h2⟩
        obtain rfl : b = b' := h0.symm
        have hi : i.val < W := by omega
        have := place_lt hc hi
        dsimp only at h1 h2
        simp only [small.Wire.add_unless_loop0_loop0.body, q, bind_tc_ok, uncurry_apply_pair, lift]
        step as ⟨i1, e1⟩
        step as ⟨i2, e2⟩
        step as ⟨p, hp⟩
        step as ⟨m, hm⟩
        step as ⟨i3, e3⟩
        step as ⟨i4, e4⟩
        step as ⟨o, back, ho, hback⟩
        have z : i4.val = c.val * W + i.val := by rw [e4, e3, hw]
        have z2 : i2.val = c.val * W + i.val := by rw [e2, e1, hw]
        refine ⟨_, rfl, rfl, by simp [hback, h1], fun j => ?_⟩
        simp only [hback, alloc.vec.Vec.set_val_eq]
        have nt : (~~~ m).val = 2 ^ 64 - 1 - m.val := BitVec.toNat_not
        rw [wd_set _ _ _ _ (by omega), UScalar.val_xor, UScalar.val_and, nt, ho, hp, hm, wd_get, wd_get, wd_get, h2, h2, z, z2, if_neg (lt_irrefl _)]
        split_ifs with c1 <;> first | omega | rfl | skip
        subst c1; simp only [g, Nat.mul_comm c.val W, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
      · rintro it it' ⟨v, b'⟩ q ⟨h0, h1, h2⟩
        obtain rfl : b = b' := h0.symm
        dsimp only at h1 h2
        simp only [small.Wire.add_unless_loop0_loop0.body, q, bind_tc_ok, uncurry_apply_pair]
        exact (spec_ok _).2 ⟨_, rfl, rfl, h1, by simpa only [hw, Nat.succ_mul] using h2⟩
    step with inner as ⟨t, t', i1, i2, i3⟩
    exact ⟨_, rfl, i1, i2, i3⟩
  · rintro it it' ⟨v, b'⟩ q ⟨h0, h1, h2⟩
    obtain rfl : b = b' := h0.symm
    dsimp only at h1 h2
    simp only [small.Wire.add_unless_loop0.body, q, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, h1, fun k hk => ?_⟩
    beta_reduce
    have hk' : k / 64 < W := by omega
    rw [← ha.2 k hk, ← hb.2 k hk, ← hs.2 k hk, bitE_up, wireAt_eq, wireAt_eq, wireAt_eq, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c hc => ?_
    have nb : bitE τ (2 ^ 64 - 1 - wd s.val (k / 64)) (k % 64) = 1 + bitE τ (wd s.val (k / 64)) (k % 64) := by
      rw [bitE, bitE, Nat.sub_sub, Nat.add_comm 1, Nat.testBit_two_pow_sub_succ (show wd s.val (k / 64) < 2 ^ 64 from (s.val[k / 64]!).hBounds), decide_eq_true (by omega : k % 64 < 64)]
      cases (wd s.val (k / 64)).testBit (k % 64) <;> simp [CharTwo.add_self_eq_zero]
    rw [h2, if_pos (by simpa using place_lt (Finset.mem_range.1 hc) hk')]
    simp only [g, bitE_xor, bitE_and, Nat.mul_comm c W, Nat.mul_add_mod, Nat.mod_eq_of_lt hk', nb]
    simp only [wd]; ring

end Refine.Pingo.Eng
