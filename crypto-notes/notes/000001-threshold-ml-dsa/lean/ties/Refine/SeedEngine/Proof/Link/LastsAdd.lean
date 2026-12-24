import Refine.SeedEngine.Proof.Link.LastsDefs
/-! # The leaves of one word join a sum -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Link
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof hiding cell
open _root_.SeedEngine (slack leaf claimed gammaWeight Stage parts indexOf)
open Common (Bytes)
open Groups (get_set get_at)
open Rust.Scalar (Mask)
variable {m slots : ℕ} {u : List K}

theorem mask_rows (W : Words64) {M : Usize} (planes : Slice U64) (w words : Usize) (mask : Array (Array U64 64#usize) M)
    (hl : planes.val.length = M.val * words.val) (hw : w.val < words.val) :
    link.weighed_loop0 ⟨0#usize, M⟩ planes w words mask ⦃ r => ∀ c < M.val, ∀ a < 64,
      Mask ((r.val[c]!).val[a]!) ((planes.val[c * words.val + w.val]!).val.testBit a = true) ⦄ := by
  unfold link.weighed_loop0
  refine spec_mono (fill_loop _ (fun c (y : Array U64 64#usize) => ∀ a < 64,
    Mask (y.val[a]!) ((planes.val[c * words.val + w.val]!).val.testBit a = true)) _ _ mask (by simp) le_rfl ?_ ?_) fun r h c hc => h.1 c (by simp) hc
  · intro c it it' x _ hc e _ _
    have hm := planes.property
    have : (c.val + 1) * words.val ≤ M.val * words.val := Nat.mul_le_mul_right _ hc
    have : (c.val + 1) * words.val = c.val * words.val + words.val := by ring
    simp only [link.weighed_loop0.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨y, hy⟩
    step as ⟨a, back, ha, hb⟩
    step with masks_spec W as ⟨z, hz⟩
    refine ⟨z, ?_, by rw [hb]⟩
    rw [← get_at hy (by omega)]
    exact hz
  · intro it it' x e
    simp [link.weighed_loop0.body, e]

theorem xor_words {M : Usize} (mask : Array (Array U64 64#usize) M) (low : Slice link.Low) (a c : Usize) (sum : Array U64 4#usize)
    (hc : c.val < M.val) (hl : c.val < low.val.length) (ha : a.val < 64) :
    link.weighed_loop1_loop0_loop0 ⟨0#usize, 4#usize⟩ mask low a sum c ⦃ r => ∀ i < 4,
      r.val[i]! = sum.val[i]! ^^^ ((((low.val[c.val]!).val[i]!).val[a.val]!) &&& (mask.val[c.val]!).val[a.val]!) ⦄ := by
  unfold link.weighed_loop1_loop0_loop0
  refine spec_mono (fill_loop _ (fun i (y : U64) => y = sum.val[i]! ^^^ ((((low.val[c.val]!).val[i]!).val[a.val]!) &&& (mask.val[c.val]!).val[a.val]!))
    _ _ sum (by simp) le_rfl ?_ ?_) fun r h i hi => h.1 i (by simp) hi
  · intro i it it' x _ hi e _ rest
    have hx := rest i.val (.inr le_rfl)
    have hi : i.val < 4 := hi
    simp only [link.weighed_loop1_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨l, hl0⟩
    step as ⟨_, _⟩
    step as ⟨l1, hl1⟩
    step as ⟨a1, ha1⟩
    step as ⟨i1, hi1⟩
    step as ⟨a2, ha2⟩
    step as ⟨i2, hi2⟩
    simp only [lift, bind_tc_ok]
    step as ⟨i4, hi4⟩
    step as ⟨z, hz⟩
    rw [hz, ← hx, ← get_at hi4 rfl, ← get_at hl1 rfl, ← get_at ha1 rfl, ← get_at hi1 rfl, ← get_at ha2 rfl, ← get_at hi2 rfl]
  · intro it it' x e
    simp [link.weighed_loop1_loop0_loop0.body, e]

theorem four_get (a : Array U64 4#usize) : a.val = [a.val[0]!, a.val[1]!, a.val[2]!, a.val[3]!] := by
  obtain ⟨x, y, z, w, e⟩ := four a
  rw [e]; rfl
theorem masked_add (r s : Array U64 4#usize) (l : link.Low) (a : ℕ) (k : U64) (b : Bool) (hk : Mask k (b = true))
    (h : ∀ i < 4, r.val[i]! = s.val[i]! ^^^ ((l.val[i]!).val[a]! &&& k)) : elK r = elK s + bitK b * lowAt l a := by
  have z : ∀ x : U64, x &&& k = if b = true then x else 0#u64 := fun x => by
    apply UScalar.eq_of_val_eq; rw [hk.and_right]; split <;> rfl
  rw [elK, elK, four_get r, four_get s, h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)]
  simp only [z]
  cases b
  · have : ∀ x : U64, x ^^^ 0#u64 = x := fun x => by apply UScalar.eq_of_val_eq; simp
    simp only [Bool.false_eq_true, if_false, this, bitK_false, zero_mul, add_zero]
  · simp only [if_true, bitK_true, one_mul, lowAt]
    rw [← digits_xor, ← wide_xor (by simp)]
    simp only [List.zipWith_cons_cons, List.zipWith_nil_left]

theorem xor_rows {M : Usize} (mask : Array (Array U64 64#usize) M) (low : Slice link.Low) (a : Usize) (b : ℕ → Bool)
    (hl : low.val.length = M.val) (ha : a.val < 64) (hm : ∀ c < M.val, Mask ((mask.val[c]!).val[a.val]!) (b c = true)) :
    link.weighed_loop1_loop0 ⟨0#usize, M⟩ mask low a (Array.repeat 4#usize 0#u64) ⦃ r =>
      elK r = ∑ c ∈ range M.val, bitK (b c) * lowAt low.val[c]! a.val ⦄ := by
  unfold link.weighed_loop1_loop0
  refine index_loop _ (fun i (r : Array U64 4#usize) => elK r = ∑ c ∈ range i, bitK (b c) * lowAt low.val[c]! a.val) _ _ _ _ (by simp)
    (by simpa [k.K.ZERO] using elK_zero) ?_ ?_
  · intro c it it' r hc e I
    simp only [link.weighed_loop1_loop0.body, e, bind_tc_ok]
    step with xor_words mask low a c r hc (by omega) ha as ⟨z, hz⟩
    refine ⟨_, rfl, ?_⟩
    rw [sum_range_succ, ← I]
    exact masked_add z r _ _ _ _ (hm _ hc) hz
  · intro it it' r e I
    simp only [link.weighed_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩

theorem point_rows {M : Usize} (mask : Array (Array U64 64#usize) M) (low : Slice link.Low) (points : Array k.K 64#usize) (b : ℕ → ℕ → Bool)
    (hl : low.val.length = M.val) (hm : ∀ c < M.val, ∀ a < 64, Mask ((mask.val[c]!).val[a]!) (b c a = true)) :
    link.weighed_loop1 ⟨0#usize, 64#usize⟩ mask points low ⦃ r => ∀ a < 64,
      elK r.val[a]! = ∑ c ∈ range M.val, bitK (b c a) * lowAt low.val[c]! a ⦄ := by
  unfold link.weighed_loop1
  refine spec_mono (fill_loop _ (fun a (y : k.K) => elK y = ∑ c ∈ range M.val, bitK (b c a) * lowAt low.val[c]! a)
    _ _ points (by simp) le_rfl ?_ ?_) fun r h i hi => h.1 i (by simp) hi
  · intro a it it' x _ ha e _ _
    have ha : a.val < 64 := ha
    simp only [link.weighed_loop1.body, e, bind_tc_ok]
    step with xor_rows mask low a (fun c => b c a.val) hl ha (fun c hc => hm c hc _ ha) as ⟨z, hz⟩
    step as ⟨y, hy⟩
    exact ⟨z, hz, by rw [hy]⟩
  · intro it it' x e
    simp [link.weighed_loop1.body, e]

theorem weighed_spec (W : Words64) (M : Usize) (low : Slice link.Low) (factors : Array k.K 64#usize) (planes : Slice U64) (w : Usize)
    {words : ℕ} (h0 : 0 < M.val) (hlow : low.val.length = M.val) (hl : planes.val.length = M.val * words) (hw : w.val < words) :
    link.weighed M low factors planes w ⦃ r => elK r = ∑ a ∈ range 64,
      (∑ c ∈ range M.val, bitK (bit planes.val (64 * (c * words) + (64 * w.val + a))) * lowAt low.val[c]! a) * elK factors.val[a]! ⦄ := by
  unfold link.weighed
  step as ⟨n, hn⟩
  have en : n.val = words := by simp only [Slice.len_val, Slice.length, hl] at hn; rw [hn, Nat.mul_div_cancel_left _ h0]
  step as ⟨low1, hlow1, hlen⟩
  have e1 : low1.val = low.val := by rw [hlow1]; simp [List.slice, ← hlow]
  step with mask_rows W (M := M) planes w n _ (by rw [hl, en]) (by omega) as ⟨mask, hmask⟩
  rw [lanes_eq]
  step with point_rows mask low1 _ (fun c a => (planes.val[c * n.val + w.val]!).val.testBit a) (by rw [e1, hlow]) hmask as ⟨p, hp⟩
  simp only [lift, bind_tc_ok]
  step as ⟨r, hr⟩
  have lp : p.val.length = 64 := p.property
  rw [hr, Gaps.dot_sum (by simp), Array.val_to_slice, Array.val_to_slice, lp]
  refine sum_congr rfl fun a ha => ?_
  have ha := mem_range.1 ha
  rw [hp a ha, e1, en]
  refine congrArg (· * elK factors.val[a]!) (sum_congr rfl fun c _ => ?_)
  rw [bit_eq, show (64 * (c * words) + (64 * w.val + a)) / 64 = c * words + w.val by omega,
    show (64 * (c * words) + (64 * w.val + a)) % 64 = a by omega]

theorem root_mul' (k : ℕ) (a b : K) : root k (a * b) = root k a * root k b := mul_pow _ _ _
theorem root_lane (k m words : ℕ) (l : List U64) (i : ℕ) (x : K) : root k (x * lane m words l i) =
    ∑ c ∈ range m, bitK (bit l (64 * (c * words) + i)) * root k (x * zeta m ^ c) := by
  rw [lane, mul_sum, root, frob_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_left_comm, mul_pow, frob_bit]; rfl
theorem table_get {l : List k.K} {v : List K} {r : ℕ} (h : elsK l = (eqs v).map (root r)) :
    l.length = 2 ^ v.length ∧ ∀ i < 2 ^ v.length, elK l[i]! = root r (eqAt v i) := by
  rw [eqs, List.map_map] at h
  exact elK_of_elsK h

/-- add puts the 2^k-th root of eq times the point, times the factor, into the sum of a slot. -/
theorem add_spec (W : Words64) {L k S} (h : IsLast L m slots u k S) (hm : Degree m) (_ : k ≤ 256) (a slot place : Usize)
    (factors : Array seed_engine.k.K 64#usize) (planes : Slice U64) (w : Usize) {words : ℕ} (ha : a.val = m) (hs : slot.val < slots)
    (h6 : 6 ≤ u.length) (hp : place.val < 2 ^ (u.length - 6)) (hl : planes.val.length = m * words) (hw : w.val < words) :
    link.Last.add L (a, slot) place factors planes w ⦃ r => IsLast r m slots u k fun j => S j + if j = slot.val then
      ∑ i ∈ range 64, root k (eqAt u (64 * place.val + i) * lane m words planes.val (64 * w.val + i)) * elK factors.val[i]! else 0 ⦄ := by
  have main : ∀ M : Usize, M.val = m → link.weighed M L.low.deref factors planes w ⦃ r => elK r = ∑ i ∈ range 64,
      root k (eqAt (u.take 6) i * lane m words planes.val (64 * w.val + i)) * elK factors.val[i]! ⦄ := fun M hM => by
    refine spec_mono (weighed_spec W M _ factors planes w (words := words) (by rcases hm with c | c | c <;> omega)
      (by simp [h.low.1, hM]) (by rw [hM, hl]) hw) fun r hr => ?_
    rw [hr, hM]
    refine sum_congr rfl fun i hi => ?_
    rw [root_lane]
    refine congrArg (· * elK factors.val[i]!) (sum_congr rfl fun c hc => ?_)
    have hc : c < L.low.val.length := h.low.1 ▸ mem_range.1 hc
    rw [deref_val, getElem!_pos _ c hc, h.low.2 c hc i (mem_range.1 hi)]
  obtain ⟨l1, g1⟩ := table_get h.middle
  obtain ⟨l2, g2⟩ := table_get h.high
  obtain ⟨-, b1, b2⟩ := Groups.three_bounds (L := u.length) (m := 6) (run := place.val) (count := 64) (by norm_num) (by norm_num) (by
    rw [show u.length = 6 + (u.length - 6) by omega, pow_add]; omega)
  simp only [List.length_take, List.length_drop] at l1 g1 l2 g2
  have hsum := h.sum
  unfold link.Last.add
  dsimp only
  refine spec_bind (Pₘ := fun r => elK r = ∑ i ∈ range 64,
      root k (eqAt (u.take 6) i * lane m words planes.val (64 * w.val + i)) * elK factors.val[i]!) ?_ fun x hx => ?_
  · rcases hm with c | c | c <;> rw [ha.trans c] <;> exact main _ c.symm
  · step as ⟨w1, back, hw1, hb⟩
    step as ⟨i, hi⟩
    step as ⟨k1, hk1⟩
    step as ⟨i1, hi1⟩
    step as ⟨k2, hk2⟩
    step as ⟨k3, hk3⟩
    step as ⟨w2, hw2⟩
    subst hb
    refine ⟨h.low, h.middle, h.high, by simpa using hsum.1, fun j hj => ?_⟩
    simp only [alloc.vec.Vec.set_val_eq, get_set (hsum.1 ▸ hs)]
    split
    · rename_i c
      rw [hw2, get_at hw1 rfl, hsum.2 _ hs, c, hk3, get_at hk1 hi, get_at hk2 hi1, g1 _ b1, g2 _ b2, hx, sum_mul]
      refine congrArg (S slot.val + ·) (sum_congr rfl fun x hx => ?_)
      rw [show 64 * place.val + x = 2 ^ 6 * place.val + x by norm_num, Groups.eqAt_three u 6 x _ (mem_range.1 hx)]
      simp only [root_mul']
      ring
    · rw [hsum.2 _ hj, add_zero]

end Refine.SeedEngine.Batch.Proof.Link
