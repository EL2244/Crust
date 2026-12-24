import Refine.SeedEngineFirm.Proof.Tally.Entries
import Refine.SeedEngine.Proof.Keys
import Refine.SeedEngine.Proof.Wide
import Refine.SeedEngine.Proof.Terms.Products
/-! # Whole values -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Common (Bytes)
open Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit members
namespace Whole

theorem add_masked_spec (s : Array U64 4#usize) (x : k.K) (mask : U64) (c : Bool) (h : Scalar.Mask mask (c = true)) :
    firm.tally.add_masked s x mask ⦃ r => elK r = elK s + bitK c * elK x ⦄ := by
  unfold firm.tally.add_masked firm.tally.add_masked_loop
  refine index_loop _ (fun n (q : Array U64 4#usize × k.K) => q.2 = x ∧ ∀ j < 4, (q.1.val[j]!).val =
    if j < n ∧ c then (s.val[j]!).val ^^^ (x.val[j]!).val else (s.val[j]!).val) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨b, y⟩ hi e ⟨rfl, h2⟩
    have hi' : i.val < 4 := by simpa using hi
    dsimp only at h2
    simp only [firm.tally.add_masked_loop.body, e, bind_tc_ok]
    step*
    refine ⟨_, rfl, rfl, fun j hj => ?_⟩
    rw [a_post, set_get _ _ _ _ (by simpa)]
    split
    · rename_i k; subst k
      have := h2 _ hi'
      rw [if_neg (by omega)] at this
      rw [i4_post, UScalar.val_xor, i3_post, ← getElem!_pos b.val, this, i2_post, h.and_right, i1_post, ← getElem!_pos y.val]
      cases c <;> simp
    · rename_i k; rw [h2 j hj]; exact if_congr (and_congr_left fun _ => by omega) rfl rfl
  · rintro it it' ⟨a, y⟩ e ⟨-, h2⟩
    simp only [firm.tally.add_masked_loop.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [elK_bits, elK_bits, elK_bits, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.1 hj
    have two : ∀ p q : Bool, (((p ^^ q).toNat : ℕ) : K) = p.toNat + q.toNat := by rintro (_ | _) (_ | _) <;> simp [CharTwo.add_self_eq_zero]
    rw [h2 _ (by omega)]
    cases c
    · simp [bitK]
    · rw [if_pos ⟨show j / 64 < 4 by omega, rfl⟩, Nat.testBit_xor, two]; simp [bitK, add_mul]
theorem lift_spec (W : Words64) {m} (z) (n : Usize) (x : Slice U64) (w) (l : Usize) (hm : Degree m) (hz : ArePowers m z) (hn : n.val = m)
    (hx : x.val.length = m * w) (hl : l.val < 64 * w) : firm.tally.lift z n x l ⦃ r => elK r = lane m w x.val l.val ⦄ := by
  unfold firm.tally.lift firm.tally.lift_loop
  have h8 : 2 ≤ m ∧ m ≤ 8 := by rcases hm with h | h | h <;> omega
  have := x.property
  step as ⟨v, hv⟩
  have ev : v.val = w := by rw [hv, Slice.len_val, Slice.length, hx, hn, Nat.mul_div_cancel_left _ (by omega)]
  refine spec_bind (index_loop _ (fun k (o : Array U64 4#usize) => elK o = ∑ c ∈ Finset.range k, bitK (bit x.val (64 * (c * w) + l.val)) * zeta m ^ c)
    (fun o => elK o = lane m w x.val l.val) _ _ _ (by simp) (by simpa [k.K.ZERO] using elK_zero) ?_ ?_) fun _ h => (spec_ok _).2 h
  · intro c it it' o hc e h
    have : (c.val + 1) * w ≤ m * w := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul] at this
    simp only [firm.tally.lift_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    rw [ev] at hi
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5, _⟩
    step as ⟨i6, hi6, _⟩
    step as ⟨i7, hi7⟩
    step as ⟨mask, hmask⟩
    step as ⟨y, hy⟩
    have e6 : i6.val = (bit x.val (64 * (c.val * w) + l.val)).toNat := by
      rw [hi6, UScalar.val_and, hi5, hi3, bit_eq, getElem!_pos _ _ (by omega), hi4, show (64 * (c.val * w) + l.val) % 64 = l.val % 64 by omega]
      simp only [show (64 * (c.val * w) + l.val) / 64 = i2.val by omega]
      exact Nat.and_one_is_mod _ ▸ (by rw [Nat.shiftRight_eq_div_pow, Nat.toNat_testBit])
    step with add_masked_spec o y mask (bit x.val (64 * (c.val * w) + l.val)) (Scalar.Mask.of_val (by
      rw [hmask, hi7, e6]; cases bit _ _ <;> simp)) as ⟨r, hr⟩
    refine ⟨_, rfl, ?_⟩
    rw [hr, h, Finset.sum_range_succ, hy, ← getElem!_pos z.val, power_at hz (by omega), if_pos (by omega)]
  · intro it it' o e h
    simp only [firm.tally.lift_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by rw [h, hn]; rfl⟩
theorem cleared_spec (W : Words64) (m planes) (x : alloc.vec.Vec U64) (count : Usize) (hx : x.val.length = planes * ((count.val + 63) / 64)) :
    firm.cleared x count ⦃ d => IsVec m planes .Bit count.val d (.k ((List.range count.val).map fun i =>
      ∑ c ∈ Finset.range planes, bitK (bit x.val (64 * (c * ((count.val + 63) / 64)) + i)) * zeta m ^ c)) ⦄ := by
  unfold firm.cleared firm.cleared_loop
  have := x.property
  step as ⟨w, hw⟩
  have ew : (count.val + 63) / 64 = w.val := by simp at hw; omega
  rw [ew] at hx ⊢
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ count.val % 64 = 0) (by simp [core.num.Usize.is_multiple_of, UScalar.is_multiple_of]) fun b hb => ?_
  refine spec_bind (Pₘ := fun i : Usize => i.val = if count.val % 64 = 0 then 0 else planes) ?_ fun n hn => ?_
  · split
    · rename_i c; exact (spec_ok _).2 (by rw [if_pos (hb.1 c)]; rfl)
    · rename_i c
      have : ¬ count.val % 64 = 0 := fun k => c (hb.2 k)
      step as ⟨i, hi⟩
      rw [hi, if_neg this, vec_len_val, hx, Nat.mul_div_cancel _ (by omega)]
  refine spec_bind (index_loop _ (fun k (y : alloc.vec.Vec U64) => y.val.length = x.val.length ∧ ∀ c < planes, ∀ i < 64 * w.val,
    bit y.val (64 * (c * w.val) + i) = (bit x.val (64 * (c * w.val) + i) && (decide (i < count.val) || decide (k ≤ c))))
    (fun y => y.val.length = x.val.length ∧ ∀ c < planes, ∀ i < 64 * w.val, bit y.val (64 * (c * w.val) + i) =
      (bit x.val (64 * (c * w.val) + i) && decide (i < count.val))) _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_) fun y ⟨h1, h2⟩ => (spec_ok _).2 ?_
  · rintro c it it' y hc e ⟨h1, h2⟩
    have c0 : ¬ count.val % 64 = 0 := fun k => by simp [hn, k] at hc
    rw [hn, if_neg c0] at hc
    have : (c.val + 1) * w.val ≤ planes * w.val := Nat.mul_le_mul_right _ hc
    simp only [firm.cleared_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1, _⟩
    have e1 : i1.val = 2 ^ (count.val % 64) := by
      have := Nat.pow_lt_pow_right (a := 2) (by norm_num) (Nat.mod_lt count.val (show 0 < 64 by norm_num))
      rw [hi1, hi, Nat.shiftLeft_eq]; simp [U64.size, U64.numBits]; omega
    have := Nat.two_pow_pos (count.val % 64)
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    rw [hi3, Nat.add_mul] at hi4
    rw [Nat.add_mul] at *
    step as ⟨i5, hi5⟩
    step as ⟨i6, back, hi6, hback⟩
    step as ⟨i7, hi7, _⟩
    refine ⟨_, rfl, by simp [hback, h1], fun d hd j hj => ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq, Copy.bit_set _ _ _ (by omega)]
    have lt : ∀ {a b : ℕ}, a < b → a * w.val + w.val ≤ b * w.val := fun h => by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
    split
    · rename_i k
      obtain rfl : d = c.val := by
        rcases lt_trichotomy d c.val with h | h | h
        · have := lt h; omega
        · exact h
        · have := lt h; omega
      rw [hi7, UScalar.val_and, Nat.testBit_and, hi6, Copy.bit_at _ _ _ _ (Nat.mod_lt _ (by norm_num)),
        show 64 * i5.val + (64 * (c.val * w.val) + j) % 64 = 64 * (c.val * w.val) + j by omega, h2 _ hd j hj, show i2.val = 2 ^ (count.val % 64) - 1 by omega,
        Nat.testBit_two_pow_sub_one]
      cases bit _ _ <;> simp; omega
    · rename_i k
      rw [h2 d hd j hj]
      congr 1
      by_cases h : d = c.val
      · subst h; simp; omega
      · rw [decide_eq_decide.2 (show c.val ≤ d ↔ c.val + 1 ≤ d by omega)]
  · rintro it it' y e ⟨h1, h2⟩
    simp only [firm.cleared_loop.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, h1, fun c hc i hi => ?_⟩
    rw [h2 c hc i hi]
    congr 1
    split at hn <;> simp <;> omega
  · refine ⟨rfl, by rw [ew, h1, hx], fun c hc i k1 k2 => by rw [ew] at k2 ⊢; rw [h2 c hc i k2]; simp; omega, ?_⟩
    rw [ew]
    exact List.map_congr_left fun i hi => Finset.sum_congr rfl fun c hc => by
      have := List.mem_range.1 hi
      rw [h2 c (Finset.mem_range.1 hc) i (by omega)]; simp [this]
theorem gather_spec (W : Words64) (p : Array U64 32#usize) (x : Slice U64) (m w i : Usize) (hm : Degree m.val) (hx : x.val.length = m.val * w.val)
    (hs : x.val.length < 2 ^ 56) (hi : 256 / m.val * (i.val + 1) ≤ 64 * w.val) : firm.tally.gather p x m w i ⦃ r => ∀ c < m.val, ∀ a < 256,
      bit r.val (64 * (c * 4) + a) = (decide (a < 256 / m.val) && bit x.val (64 * (c * w.val) + (256 / m.val * i.val + a))) ⦄ := by
  unfold firm.tally.gather firm.tally.gather_loop
  have h8 : 2 ≤ m.val ∧ m.val ≤ 8 ∧ 256 / m.val ≤ 128 := by rcases hm with h | h | h <;> simp [h]
  have M := Reader.usize_max W
  step as ⟨n, hn⟩
  simp only [Std.lift, bind_tc_ok, Array.to_slice_mut]
  refine spec_bind (core.slice.Slice.fill.spec core.clone.CloneU64 _ 0#u64 ((spec_ok _).2 rfl)) fun s ⟨_, hs⟩ => ?_
  rw [← hn] at h8 hi ⊢
  rw [Nat.mul_add, Nat.mul_one] at hi
  refine index_loop _ (fun k (y : Array U64 32#usize) => ∀ c < 8, ∀ a < 256, bit y.val (64 * (c * 4) + a) =
    (decide (c < k) && decide (a < n.val) && bit x.val (64 * (c * w.val) + (n.val * i.val + a)))) _ _ _ _ (by simp) (fun c _ a _ => ?_) ?_ ?_
  · rw [Array.from_slice_val _ _ (by simp [hs]), hs, bit_eq, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]; split <;> simp
  · intro c it it' y hc e h
    have : (c.val + 1) * w.val ≤ m.val * w.val := Nat.mul_le_mul_right _ hc
    simp only [firm.tally.gather_loop.body, e, bind_tc_ok]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨u, back, hu, lu, hback⟩
    rw [Nat.add_mul] at this
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    · rw [h5, Nat.add_mul]; omega
    rw [h5, Nat.add_mul] at h6
    step as ⟨v, hv, lv⟩
    have : n.val * i.val ≤ Usize.max := by have : w.val ≤ m.val * w.val := Nat.le_mul_of_pos_left _ (by omega); omega
    step as ⟨i7, h7⟩
    have lu : u.val.length = 4 := by simp at lu; omega
    have lv : v.val.length = w.val := by simp at lv; omega
    have part : ∀ (l : List U64) (a b j : ℕ), j < 64 * (b - a) → bit (List.slice a b l) j = bit l (64 * a + j) := fun l a b j hj => by
      rw [bit_eq, bit_eq, show (64 * a + j) / 64 = a + j / 64 by omega, show (64 * a + j) % 64 = j % 64 by omega]
      simp [List.slice, List.getElem!_eq_getElem?_getD, List.getElem?_take, show j / 64 < b - a by omega]
    step with copy_bits_spec W u v 0#usize i7 n (by omega) (by omega) (by simp; omega) (by omega) (fun a ha => by
      rw [hu, part _ _ _ _ (by simp; omega), show 64 * i1.val + ((0#usize : Usize).val + a) = 64 * (c.val * 4) + a by simp; omega, h _ (by omega) _ (by omega)]
      simp) as ⟨r, r1, r2⟩
    refine ⟨_, rfl, fun d hd a ha => ?_⟩
    rw [hback, Terms.bit_setSlice (by simp; omega), r1, lu]
    split
    · obtain rfl : d = c.val := by omega
      rw [r2, show 64 * (c.val * 4) + a - 64 * i1.val = a by omega]
      by_cases k : a < n.val
      · rw [if_pos (by simpa), hv, part _ _ _ _ (by simp; omega), h4, h7]; simp [k]
      · rw [if_neg (by simpa using k), hu, part _ _ _ _ (by omega), show 64 * i1.val + a = 64 * (c.val * 4) + a by omega, h _ hd a ha]; simp [k]
    · rw [h d hd a ha]; congr 2; simp; omega
  · intro it it' y e h
    simp only [firm.tally.gather_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, fun c hc a ha => by rw [h c (by omega) a ha]; simp [hc]⟩
theorem whole_k_spec (W : Words64) {e m} (he : IsSmall e m) (count : Usize) (x : Slice U64) {v} (hc : count.val < cap)
    (h : Planes m m (256 / m * count.val) x.val v) : firm.tally.whole_k e count x ⦃ r =>
      elsK r.val = (List.range count.val).map fun i => ∑ a ∈ Finset.range (256 / m), gen ^ a * v.getD (256 / m * i + a) 0 ⦄ := by
  unfold firm.tally.whole_k firm.tally.whole_k_loop
  obtain ⟨hm, rfl, -⟩ := id he
  have h8 : 2 ≤ e.m.val ∧ e.m.val ≤ 8 ∧ 256 / e.m.val ≤ 128 := by rcases hm with h | h | h <;> simp [h]
  have hx := h.words
  have big : 256 / e.m.val * count.val ≤ 128 * count.val := Nat.mul_le_mul_right _ h8.2.2
  simp only [cap] at hc
  step as ⟨z, hz⟩
  step as ⟨w, hw⟩
  have ew : w.val = (256 / e.m.val * count.val + 63) / 64 := by rw [hw, Slice.len_val, Slice.length, hx, Nat.mul_div_cancel_left _ (by omega)]
  refine spec_bind (push_loop (fun q : alloc.vec.Vec k.K × Array U64 32#usize => q.1.val) _ (fun i y => elK y =
    ∑ a ∈ Finset.range (256 / e.m.val), gen ^ a * v.getD (256 / e.m.val * i + a) 0) (fun _ _ => True) _ count _ (by simp) trivial ?_ ?_) ?_
  · rintro i it it' ⟨o, p⟩ - hi e' hl -
    have : 256 / e.m.val * (i.val + 1) ≤ 256 / e.m.val * count.val := Nat.mul_le_mul_left _ hi
    simp only [firm.tally.whole_k_loop.body, e', bind_tc_ok, Std.lift]
    step with gather_spec W p x e.m w i hm (ew ▸ hx) (by have := Nat.mul_le_mul h8.2.1 (show (256 / e.m.val * count.val + 63) / 64 ≤ 2 ^ 40 by omega); omega) (by omega) as ⟨q, hq⟩
    step with pack_within z e.m q.to_slice 4#usize 0#usize hm hz (by omega) le_rfl (by simp; omega) (by scalar_tac) as ⟨y, hy⟩
    have : o.val.length < Usize.max := by have := Reader.usize_max W; simp at hl; omega
    step as ⟨o1, ho⟩
    refine ⟨_, y, rfl, ho, ?_⟩
    rw [hy, Finset.sum_filter, ← Finset.sum_subset (Finset.range_subset_range.2 (show 256 / e.m.val ≤ 256 by omega))]
    · refine Finset.sum_congr rfl fun a ha => ?_
      have := Finset.mem_range.1 ha
      rw [if_pos (by simp; omega), ← h.lane_getD (by rw [Nat.mul_add] at *; omega), lane, ← ew]
      exact congrArg _ (Finset.sum_congr rfl fun c hc => by simp [hq c (Finset.mem_range.1 hc) a (by omega), this])
    · intro a ha k
      rw [if_pos (by simpa using ha), Finset.sum_eq_zero fun c hc => by
        simp [hq c (Finset.mem_range.1 hc) a (Finset.mem_range.1 ha), show ¬ a < 256 / e.m.val by simpa using k], mul_zero]
  · rintro it it' ⟨o, p⟩ e'
    simp [firm.tally.whole_k_loop.body, e']
  · rintro ⟨o, p⟩ ⟨-, l, h1, h2⟩
    refine spec_bind (clear_array _ (fun _ => (spec_ok _).2 trivial) p) fun _ _ => (spec_ok _).2 ?_
    simpa [h1, elsK, List.range_eq_range'] using map_of_rel h2
theorem whole_f_spec (W : Words64) (count : Usize) (x : Slice U32) (h : x.val.length = 11 * count.val) (hr : Red x.val) : firm.tally.whole_f count x ⦃ r =>
    r.val.length = count.val ∧ RedF r.val ∧ Vec.f (elsF r.val) = wholeF count.val (nats x.val) ⦄ := by
  unfold firm.tally.whole_f firm.tally.whole_f_loop
  have := x.property
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun o ⟨_, ho⟩ => ?_
  refine spec_mono (set_loop (fun v : alloc.vec.Vec fq.F => v.val) _ (fun i y => y.val = (x.val.drop (11 * i)).take 11) (fun _ => True) _ count o (by simp)
    ho.ge trivial ?_ ?_) fun r k => ?_
  rotate_left 2
  obtain ⟨k1, -, k2, -⟩ := k
  refine ⟨k1.trans ho, fun y hy z hz => ?_, congrArg Vec.f (map_of_get (k1.trans ho) fun j hj => ?_)⟩
  rotate_left 2
  · intro i it it' v _ hi e hl _ _
    have hl : v.val.length = count.val := hl.trans ho
    simp only [firm.tally.whole_f_loop.body, e, bind_tc_ok]
    step as ⟨f, back, _, hback⟩
    simp only [Std.lift, bind_tc_ok, Array.to_slice_mut]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨s1, e1, l1⟩
    have l1 : s1.val.length = 11 := by simp at l1; omega
    refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by simp [l1])) fun s2 e2 => (spec_ok _).2 ?_
    exact ⟨_, Array.from_slice f s2, rfl, by rw [hback, alloc.vec.Vec.set_val_eq], by
      rw [Array.from_slice_val _ _ (by simp [e2, l1]), e2, e1, List.slice, h1]; congr 1; omega⟩
  · intro it it' v e
    simp [firm.tally.whole_f_loop.body, e]
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    rw [← getElem!_pos r.val j hj, k2 j (by simp) (k1.trans ho ▸ hj)] at hz
    exact hr _ (List.mem_of_mem_drop (List.mem_of_mem_take hz))
  · rw [elF, k2 j (by simp) hj, nats, nats, List.map_take, List.map_drop]
end Whole
end Refine.SeedEngineFirm.Proof
